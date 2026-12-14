#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
study_dir=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

verifier=python/verify_order1_schmitt.py
mutator=python/test_mutations.py
source_c=src/order1_schmitt_cert.c

echo '[1/6] Source hygiene'
python3 -I -B - <<'PY'
import ast
import re
from pathlib import Path

home = re.compile(r"/(?:home|Users)/")
credential = re.compile(
    r"-----BEGIN [A-Z ]*PRIVATE KEY-----|(?:gh[pousr]_|github_pat_|sk\x2d)[\w-]{20,}|AKIA[A-Z0-9]{16}"
)
lean_forbidden = re.compile(r"\b(?:sor" r"ry|admit|axi" r"om|native_" r"decide)\b")
c_forbidden = re.compile(r"\b(?:float|double|__int128|__uint128_t)\b")

files = list(Path(".").rglob("*"))
workflow = Path("../../.github/workflows/order1-schmitt-ci.yml")
if workflow.exists():
    files.append(workflow)

for path in files:
    if not path.is_file() or ".lake" in path.parts or "__pycache__" in path.parts:
        continue
    data = path.read_bytes()
    if b"\r" in data or b"\0" in data:
        raise ValueError(f"non-text or carriage return in {path}")
    text = data.decode("utf-8")
    if any(rx.search(text) for rx in (home, credential)):
        raise ValueError(f"private path or credential in {path}")
    if path.suffix == ".py":
        for node in ast.walk(ast.parse(text)):
            if isinstance(node, (ast.Assert, ast.Div, ast.Pow)):
                raise ValueError(f"forbidden AST node {type(node).__name__} in {path} at line {node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise ValueError(f"inexact constant in {path} at line {node.lineno}")
    if path.suffix == ".lean" and lean_forbidden.search(text):
        raise ValueError(f"unverified declaration in {path}")
    if path.suffix == ".c" and c_forbidden.search(text):
        raise ValueError(f"forbidden floating-point or 128-bit type in {path}")
PY

compare() {
    cmp -s certificate.json "$1" || { echo "Certificate mismatch in $1" >&2; exit 1; }
}

echo '[2/6] Python exact arithmetic and single-site source mutations'
python3 -I -B "$verifier" --out "$tmp/base.json"
python3 -I -O -B "$verifier" --out "$tmp/optimized.json"
python3 -I -B -W error "$verifier" --out "$tmp/warnings.json"
for run in base optimized warnings; do
    compare "$tmp/$run.json"
done
python3 -I -B - <<'PY'
import json
from pathlib import Path

cert = json.loads(Path("certificate.json").read_bytes())
if cert.get("all_pass") is not True or cert.get("schema") != "order1-periodic-trace-schmitt-v1":
    raise RuntimeError("certificate header check failed")
PY
python3 -I -B "$mutator" > "$tmp/mutants.json"
cat "$tmp/mutants.json"
python3 -I -B - "$tmp/mutants.json" <<'PY'
import json
import sys
from pathlib import Path

res = json.loads(Path(sys.argv[1]).read_bytes())
total = res.get("mutants_total", 0)
killed = res.get("killed_by_mode", {})
if res.get("all_killed") is not True or total < 35:
    raise RuntimeError("mutation suite failed")
for mode in ("base", "optimized", "warnings"):
    if killed.get(mode) != total:
        raise RuntimeError(f"mutation kill mismatch in mode {mode}")
PY

echo '[3/6] Optimized ISO C11'
strict=(-std=c11 -Wall -Wextra -Werror -pedantic)
gcc -O3 "${strict[@]}" "$source_c" -o "$tmp/order1_schmitt_cert"
"$tmp/order1_schmitt_cert" --out "$tmp/c_o3.json"
compare "$tmp/c_o3.json"

echo '[4/6] Address and undefined behavior sanitizers'
gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie \
    "${strict[@]}" "$source_c" -o "$tmp/order1_schmitt_cert_asan"
"$tmp/order1_schmitt_cert_asan" --out "$tmp/c_asan.json"
compare "$tmp/c_asan.json"

echo '[5/6] Lean build, axiom coverage, and fresh kernel replay'
mkdir "$tmp/lean"
cp lean/{lean-toolchain,lakefile.toml,lake-manifest.json,Order1Schmitt.lean,VerifyAxioms.lean} "$tmp/lean/"
(
    cd "$tmp/lean"
    flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake build Order1Schmitt
    flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env lean VerifyAxioms.lean > "$tmp/dependencies"
    python3 -I -B - "$tmp/dependencies" "$study_dir/README.md" <<'PY'
import re
import sys
from pathlib import Path

source = Path("Order1Schmitt.lean").read_text(encoding="utf-8")
names = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", source, re.M)
decls = set(re.findall(r"^(?:theorem|def|structure|inductive)\s+([A-Za-z0-9_']+)", source, re.M))
commands = Path("VerifyAxioms.lean").read_text(encoding="utf-8").splitlines()
observed = [line for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines() if line.strip()]
expected = ["Order1Schmitt." + name for name in names]

if len(set(names)) != len(names) or len(names) < 83:
    raise RuntimeError(f"incomplete theorem inventory: {len(names)}")
if sorted(s.strip() for s in commands if s.strip().startswith("#print")) != sorted(
    "#print axioms " + name for name in expected
):
    raise RuntimeError("theorem audit coverage mismatch")
if sorted(observed) != sorted(f"'{name}' does not depend on any axioms" for name in expected):
    raise RuntimeError("unexpected axiom dependency report:\n" + "\n".join(observed))

readme = Path(sys.argv[2]).read_text(encoding="utf-8")
cited = re.findall(r"`([A-Za-z0-9_]+)`", readme)
prefixes = (
    "schmitt_", "order1View_", "binom_", "sum_binom_", "fwdDiff", "lagrange_",
    "rankMoment_", "polyTraceSum_", "presburger", "natGcd_", "natLcm_",
    "central_binom_", "factorial_sieve_", "nair_", "lcmRange_", "unipotent_",
    "newton_gregory_", "Order1View", "findSeparator", "canonicalWitnesses",
)
missing = [sym for sym in cited if sym.startswith(prefixes) and sym not in decls]
if missing:
    raise RuntimeError(f"README cites undefined Lean symbols: {missing}")

print(f"THEOREMS={len(names)} AXIOMS=[]")
PY
    flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env leanchecker --fresh Order1Schmitt
)

echo '[6/6] SHA256SUMS verification'
if [[ -f SHA256SUMS ]]; then
    sha256sum --check SHA256SUMS
else
    echo "SHA256SUMS missing" >&2
    exit 1
fi

echo 'PASS all six stages'
