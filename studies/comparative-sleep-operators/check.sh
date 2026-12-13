#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
verifier=python/verify_comparative_sleep.py
source_c=src/comparative_sleep_cert.c

echo '[1/5] Source hygiene'
python3 -I -B - <<'PY'
import ast
import re
from pathlib import Path

home = re.compile(r"/(?:home|Users)/")
credential = re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----|(?:gh[pousr]_|github_pat_|sk\x2d)[\w-]{20,}|AKIA[A-Z0-9]{16}")
files = list(Path(".").rglob("*"))
workflow = Path("../../.github/workflows/comparative-sleep-ci.yml")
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
            if isinstance(node, ast.Assert) or (
                isinstance(node, ast.Constant)
                and isinstance(node.value, (float, complex))
            ):
                raise ValueError(f"unsafe check or inexact constant in {path} at {node.lineno}")
    if path.suffix == ".c" and re.search(r"\b__int128\b", text):
        raise ValueError(f"non-standard __int128 in {path}")
    if path.suffix == ".lean" and re.search(r"\b(?:sor" r"ry|admit|axi" r"om|native_" r"decide|unsafe|macro|macro_rules|elab)\b", text):
        raise ValueError(f"unverified declaration in {path}")
PY

compare() {
    cmp -s certificate.json "$1" || { echo "Certificate mismatch in $1" >&2; exit 1; }
}

echo '[2/5] Python exact arithmetic and mutations'
python3 -I -B "$verifier" --out "$tmp/base.json"
python3 -I -O -B "$verifier" --out "$tmp/optimized.json"
python3 -I -B -W error "$verifier" --out "$tmp/warnings.json"
for run in base optimized warnings; do compare "$tmp/$run.json"; done
python3 -I -B - <<'PY'
import json
from pathlib import Path
result = json.loads(Path("certificate.json").read_bytes())
if result["all_pass"] is not True or not result["mutants_killed"] == result["mutants_total"] >= 100:
    raise RuntimeError("incomplete certificate")
PY

echo '[3/5] Optimized ISO C11 and kernel rates'
strict=(-std=c11 -Wall -Wextra -Werror -pedantic)
gcc -O3 "${strict[@]}" "$source_c" -o "$tmp/comparative_sleep_cert"
"$tmp/comparative_sleep_cert" --out "$tmp/c.json"
compare "$tmp/c.json"
"$tmp/comparative_sleep_cert" --bench

echo '[4/5] Address and undefined behavior sanitizers'
gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie \
    "${strict[@]}" "$source_c" -o "$tmp/comparative_sleep_cert_asan"
"$tmp/comparative_sleep_cert_asan" --out "$tmp/sanitized.json"
compare "$tmp/sanitized.json"

echo '[5/5] Lean build, dependency coverage and fresh kernel replay'
mkdir "$tmp/lean"
cp lean/{lean-toolchain,lakefile.toml,lake-manifest.json,ComparativeSleep.lean,VerifyAxioms.lean} "$tmp/lean/"
cd "$tmp/lean"
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake build
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env lean VerifyAxioms.lean > "$tmp/dependencies"
python3 -I -B - "$tmp/dependencies" <<'PY'
import re
import sys
from pathlib import Path

source = Path("ComparativeSleep.lean").read_text(encoding="utf-8")
names = re.findall(r"^\s*(?:@\[[^\]]+\]\s*)?(?:public\s+)?theorem\s+(\w+)", source, re.M)
commands = Path("VerifyAxioms.lean").read_text(encoding="utf-8").splitlines()
observed = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
expected = ["ComparativeSleep." + name for name in names]
if len(set(names)) != len(names) or len(names) < 140:
    raise RuntimeError("incomplete theorem inventory")
if sorted(s.strip() for s in commands if s.strip().startswith("#print")) != sorted(
    "#print axioms " + name for name in expected
):
    raise RuntimeError("theorem audit coverage mismatch")
if sorted(observed) != sorted(f"'{name}' does not depend on any axioms" for name in expected):
    raise RuntimeError("unexpected dependency report\n" + "\n".join(observed))
print(f"THEOREMS={len(names)} AXIOMS=[]")
PY
flock "${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}" lake env leanchecker --fresh ComparativeSleep
echo 'PASS all five stages'
