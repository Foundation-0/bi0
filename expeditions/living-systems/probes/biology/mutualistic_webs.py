#!/usr/bin/env python3
"""PREREG-002: is nestedness in mutualistic networks more than their degrees?

Implements preregistrations/PREREG-002-mutualistic-webs.md. NODF and every
p-value are exact rationals; random draws are seeded.

    python3 -I -B probes/biology/mutualistic_webs.py --stage calibrate
    python3 -I -B probes/biology/mutualistic_webs.py --stage list
    python3 -I -B probes/biology/mutualistic_webs.py --stage verdict --write <receipt> --date <d>
    python3 -I -B probes/biology/mutualistic_webs.py --check <receipt>

Stages:
  calibrate  K1-K4 on synthetic matrices only (reads no network)
  list       names in the index that match the plan's prefixes (reads the index only)
  verdict    calibration, then the one run over the networks; appends to the run ledger
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data"
MANIFEST_PATH = ROOT / "manifests" / "fetch_manifest.json"
LEDGER_PATH = ROOT / "verification" / "RUN_LEDGER.jsonl"

SEED_PREFIX = "bi0-prereg-002|"
DRAWS = 999
CAL_DRAWS = 199
PREFIXES = ("M_PL_", "M_SD_")
MIN_SIDE, MAX_SIDE = 5, 60
LEVEL = Fraction(1, 20)
EMPTY_MARKER = "sql query result in an Empty set"


class CheckFailed(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def fq(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# --------------------------------------------------------------- statistic

def columns_of(rows: list[int], ncols: int) -> list[int]:
    cols = [0] * ncols
    for r, bits in enumerate(rows):
        c = 0
        while bits:
            if bits & 1:
                cols[c] |= 1 << r
            bits >>= 1
            c += 1
    return cols


def _paired(vectors: list[int]) -> Fraction:
    deg = [v.bit_count() for v in vectors]
    tot = Fraction(0)
    n = len(vectors)
    for i in range(n):
        for j in range(i + 1, n):
            if deg[i] == deg[j]:
                continue
            small = min(deg[i], deg[j])
            if small == 0:
                continue
            tot += Fraction((vectors[i] & vectors[j]).bit_count(), small)
    return tot


def nodf(rows: list[int], ncols: int) -> Fraction:
    """NODF of Almeida-Neto et al. (2008) without the factor 100. Rows are bitsets."""
    nrows = len(rows)
    pairs = nrows * (nrows - 1) // 2 + ncols * (ncols - 1) // 2
    require(pairs > 0, "matrix too small for NODF")
    return (_paired(rows) + _paired(columns_of(rows, ncols))) / pairs


def fill_count(rows: list[int]) -> int:
    return sum(r.bit_count() for r in rows)


# ------------------------------------------------------------------- nulls

def draw_fixed_fill(nrows: int, ncols: int, links: int, rng: random.Random) -> list[int]:
    cells = [1] * links + [0] * (nrows * ncols - links)
    rng.shuffle(cells)
    rows = []
    for r in range(nrows):
        bits = 0
        for c in range(ncols):
            if cells[r * ncols + c]:
                bits |= 1 << c
        rows.append(bits)
    return rows


def bits_to_list(bits: int) -> list[int]:
    out = []
    c = 0
    while bits:
        if bits & 1:
            out.append(c)
        bits >>= 1
        c += 1
    return out


def curveball_trade(rows: list[int], rng: random.Random) -> None:
    """One trade (Strona et al. 2014): two rows re-deal the links they do not share."""
    i, j = rng.sample(range(len(rows)), 2)
    a, b = rows[i], rows[j]
    only_a = a & ~b
    only_b = b & ~a
    if only_a == 0 or only_b == 0:
        return
    pool = bits_to_list(only_a) + bits_to_list(only_b)
    rng.shuffle(pool)
    take = only_a.bit_count()
    new_a = a & b
    new_b = a & b
    for c in pool[:take]:
        new_a |= 1 << c
    for c in pool[take:]:
        new_b |= 1 << c
    rows[i], rows[j] = new_a, new_b


def fixed_degree_draws(rows: list[int], draws: int, rng: random.Random):
    chain = list(rows)
    step = max(100, 5 * len(rows))
    for _ in range(10 * step):
        curveball_trade(chain, rng)
    for _ in range(draws):
        for _ in range(step):
            curveball_trade(chain, rng)
        yield list(chain)


def p_values(rows: list[int], ncols: int, null_id: str, name: str, draws: int,
             statistic=nodf) -> dict:
    obs = statistic(rows, ncols)
    rng = random.Random(SEED_PREFIX + name + "|" + null_id)
    ge = le = moved = 0
    if null_id == "N1":
        links = fill_count(rows)
        gen = (draw_fixed_fill(len(rows), ncols, links, rng) for _ in range(draws))
    else:
        gen = fixed_degree_draws(rows, draws, rng)
    for sample in gen:
        v = statistic(sample, ncols)
        ge += v >= obs
        le += v <= obs
        moved += sample != rows
    return {"observed": fq(Fraction(obs)), "draws": draws, "draws_differing_from_data": moved,
            "p_high": fq(Fraction(1 + ge, 1 + draws)), "p_low": fq(Fraction(1 + le, 1 + draws))}


# -------------------------------------------------------------- calibration

def staircase(rng: random.Random, nrows: int = 12, ncols: int = 15) -> list[int]:
    while True:
        deg = sorted((rng.randint(1, ncols) for _ in range(nrows)), reverse=True)
        if 5 * sum(deg) >= nrows * ncols and 2 * sum(deg) <= nrows * ncols:
            return [(1 << d) - 1 for d in deg]


def fill_statistic(rows: list[int], ncols: int) -> Fraction:
    return Fraction(fill_count(rows), len(rows) * ncols)


def calibrate() -> dict:
    out = {}
    # K1: false alarms under N2 on matrices that are themselves fixed-degree draws
    rng = random.Random(SEED_PREFIX + "calibration|K1")
    alarms = 0
    for k in range(200):
        links = rng.randint(36, 90)
        start = draw_fixed_fill(12, 15, links, rng)
        for _ in range(2000):
            curveball_trade(start, rng)
        res = p_values(start, 15, "N2", "calibration|K1|%d" % k, CAL_DRAWS)
        alarms += Fraction(res["p_high"]) <= LEVEL
    out["K1"] = {"false_alarms_of_200": alarms, "limit": 18, "passed": alarms <= 18}
    # K2, K3, K4 share 50 staircase matrices
    rng = random.Random(SEED_PREFIX + "calibration|K2")
    mats = [staircase(rng) for _ in range(50)]
    hits = sum(Fraction(p_values(m, 15, "N1", "calibration|K2|%d" % k, CAL_DRAWS)["p_high"]) <= LEVEL
               for k, m in enumerate(mats))
    out["K2"] = {"detected_of_50": hits, "needed": 45, "passed": hits >= 45}
    frozen = 0
    for k, m in enumerate(mats):
        res = p_values(m, 15, "N2", "calibration|K3|%d" % k, CAL_DRAWS)
        frozen += (res["draws_differing_from_data"] == 0 and res["p_high"] == "1")
    out["K3"] = {"chains_that_never_moved_of_50": frozen, "passed": frozen == 50}
    wrong = sum(Fraction(p_values(m, 15, "N1", "calibration|K4|%d" % k, CAL_DRAWS,
                                  statistic=fill_statistic)["p_high"]) <= LEVEL
                for k, m in enumerate(mats))
    out["K4"] = {"wrong_detector_detected_of_50": wrong, "passed": wrong < 45}
    out["passed"] = all(out[k]["passed"] for k in ("K1", "K2", "K3", "K4"))
    return out


# ----------------------------------------------------------------- networks

def index_names() -> list[str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))["entries"]
    raw = (DATA / "wol_network_info.csv").read_bytes()
    require(sha256_bytes(raw) == manifest["WOL_INDEX"]["sha256"], "index differs from the manifest")
    reader = csv.DictReader(io.StringIO(raw.decode("utf-8", errors="replace")))
    names = sorted({row["network_name"].strip() for row in reader
                    if row["network_name"].strip().startswith(PREFIXES)})
    require(len(names) > 0, "no network matches the prefixes")
    return names


def load_network(name: str, manifest: dict) -> tuple[list[int], int] | None:
    """Return (row bitsets, ncols) after binarising and dropping empty rows/columns."""
    entry = manifest.get("WOL_" + name)
    require(entry is not None, "network not in the fetch manifest: " + name)
    raw = (DATA / entry["file"]).read_bytes()
    require(sha256_bytes(raw) == entry["sha256"], "network differs from the manifest: " + name)
    text = raw.decode("utf-8")
    if text.startswith(EMPTY_MARKER):
        return None  # PREREG-002 amendment 1: an umbrella name with no data of its own
    records = json.loads(text)
    require(isinstance(records, list), "unexpected network format: " + name)
    links = set()
    for rec in records:
        strength = Fraction(str(rec["connection_strength"]))
        if strength > 0:
            links.add((rec["species1"], rec["species2"]))
    row_names = sorted({a for a, _b in links})
    col_names = sorted({b for _a, b in links})
    rpos = {n: k for k, n in enumerate(row_names)}
    cpos = {n: k for k, n in enumerate(col_names)}
    rows = [0] * len(row_names)
    for a, b in links:
        rows[rpos[a]] |= 1 << cpos[b]
    return rows, len(col_names)


def kept(rows: list[int], ncols: int) -> bool:
    n = len(rows)
    links = fill_count(rows)
    return (MIN_SIDE <= n <= MAX_SIDE and MIN_SIDE <= ncols <= MAX_SIDE
            and 0 < links < n * ncols)


def binomial_tail(n: int, k: int, p: Fraction) -> Fraction:
    """P(X >= k) for X ~ Binomial(n, p), exact."""
    tot = Fraction(0)
    coef = 1
    for i in range(n + 1):
        if i >= k:
            tot += coef * p ** i * (1 - p) ** (n - i)
        coef = coef * (n - i) // (i + 1)
    return tot


def run_networks() -> dict:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))["entries"]
    names = index_names()
    per = {}
    skipped = {}
    no_data = []
    for name in names:
        loaded = load_network(name, manifest)
        if loaded is None:
            no_data.append(name)
            continue
        rows, ncols = loaded
        if not kept(rows, ncols):
            skipped[name] = [len(rows), ncols]
            continue
        n1 = p_values(rows, ncols, "N1", name, DRAWS)
        n2 = p_values(rows, ncols, "N2", name, DRAWS)
        per[name] = {"rows": len(rows), "cols": ncols, "links": fill_count(rows),
                     "nodf": n1["observed"],
                     "N1": {"p_high": n1["p_high"], "p_low": n1["p_low"]},
                     "N2": {"p_high": n2["p_high"], "p_low": n2["p_low"],
                            "draws_differing_from_data": n2["draws_differing_from_data"]}}
    n = len(per)
    require(n > 0, "no network kept")
    c_w1 = sum(Fraction(v["N1"]["p_high"]) <= LEVEL for v in per.values())
    c_w2 = sum(Fraction(v["N2"]["p_high"]) <= LEVEL for v in per.values())
    c_w3 = sum(Fraction(v["N2"]["p_low"]) <= LEVEL for v in per.values())

    def pred(count: int, at_least: Fraction | None, at_most: Fraction | None, text: str) -> dict:
        share = Fraction(count, n)
        ok = (at_least is None or share >= at_least) and (at_most is None or share <= at_most)
        return {"statement": text, "count": count, "networks": n, "share": fq(share),
                "chance_of_at_least_this_count_at_rate_1_in_20": fq(binomial_tail(n, count, LEVEL)),
                "score": "hit" if ok else "miss"}

    by_type = {}
    for prefix in PREFIXES:
        sub = [v for k, v in per.items() if k.startswith(prefix)]
        by_type[prefix] = {
            "networks": len(sub),
            "N1_p_high_le_1_20": sum(Fraction(v["N1"]["p_high"]) <= LEVEL for v in sub),
            "N2_p_high_le_1_20": sum(Fraction(v["N2"]["p_high"]) <= LEVEL for v in sub),
            "N2_p_low_le_1_20": sum(Fraction(v["N2"]["p_low"]) <= LEVEL for v in sub)}
    studies = sorted({k[:8] for k in per})
    first = [per[min(k for k in per if k[:8] == st)] for st in studies]
    one_per_study = {
        "note": "unplanned sensitivity check: the first kept network of each study prefix",
        "studies": len(studies),
        "N1_p_high_le_1_20": sum(Fraction(v["N1"]["p_high"]) <= LEVEL for v in first),
        "N2_p_high_le_1_20": sum(Fraction(v["N2"]["p_high"]) <= LEVEL for v in first),
        "N2_p_low_le_1_20": sum(Fraction(v["N2"]["p_low"]) <= LEVEL for v in first)}
    return {"index_names": len(names), "kept": n, "skipped_by_size": len(skipped),
            "names_with_no_data_upstream": no_data, "one_per_study_descriptive": one_per_study,
            "networks": per, "by_type_descriptive": by_type,
            "predictions": {
                "W1": pred(c_w1, Fraction(60, 100), None, "N1: at least 60% with p_high <= 1/20"),
                "W2": pred(c_w2, None, Fraction(15, 100), "N2: at most 15% with p_high <= 1/20"),
                "W3": pred(c_w3, None, Fraction(15, 100), "N2: at most 15% with p_low <= 1/20")}}


# -------------------------------------------------------------------- ledger

def ledger_entries() -> list[dict]:
    if not LEDGER_PATH.exists():
        return []
    return [json.loads(ln) for ln in LEDGER_PATH.read_text(encoding="ascii").splitlines() if ln]


def ledger_append(plan_sha: str, data_sha: str, output_sha: str, date: str) -> None:
    entries = ledger_entries()
    prev = entries[-1]["entry_sha256"] if entries else "0" * 64
    body = {"n": len(entries) + 1, "date": date, "script": "probes/biology/mutualistic_webs.py",
            "stage": "verdict", "plan_sha256": plan_sha, "data_sha256": data_sha,
            "output_sha256": output_sha, "previous": prev}
    blob = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("ascii")
    body["entry_sha256"] = sha256_bytes(blob)
    with LEDGER_PATH.open("a", encoding="ascii") as fh:
        fh.write(json.dumps(body, sort_keys=True, separators=(",", ":")) + "\n")


# ---------------------------------------------------------------------- main

def plan_sha() -> str:
    return sha256_bytes((ROOT / "preregistrations" / "PREREG-002-mutualistic-webs.md").read_bytes())


def run_verdict() -> dict:
    cal = calibrate()
    require(cal["passed"], "calibration failed; no network is opened")
    manifest_sha = sha256_bytes(MANIFEST_PATH.read_bytes())
    return {"stage": "verdict", "plan_sha256": plan_sha(), "fetch_manifest_sha256": manifest_sha,
            "calibration": cal, "draws": DRAWS, "result": run_networks()}


def main(argv: list[str]) -> int:
    try:
        if "--check" in argv:
            path = Path(argv[argv.index("--check") + 1])
            stored = json.loads(path.read_text(encoding="ascii"))
            fresh = run_verdict()
            blob = json.dumps(fresh, sort_keys=True, separators=(",", ":")).encode("ascii")
            require(stored["payload"] == fresh, "recomputed payload differs from " + path.name)
            require(stored["payload_sha256"] == sha256_bytes(blob), "payload hash differs")
            print("PASS mutualistic_webs payload_sha256=" + stored["payload_sha256"])
            return 0
        stage = argv[argv.index("--stage") + 1] if "--stage" in argv else ""
        if stage == "calibrate":
            out = calibrate()
            sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")
            return 0 if out["passed"] else 2
        if stage == "list":
            print(",".join(index_names()))
            return 0
        if stage == "verdict":
            require("--write" in argv and "--date" in argv, "verdict needs --write <file> --date <YYYY-MM-DD>")
            path = Path(argv[argv.index("--write") + 1])
            date = argv[argv.index("--date") + 1]
            prior = [e for e in ledger_entries()
                     if e["script"].endswith("mutualistic_webs.py") and e["stage"] == "verdict"]
            require(not prior, "a verdict run is already in the ledger")
            payload = run_verdict()
            blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")
            digest = sha256_bytes(blob)
            path.write_text(json.dumps({"payload": payload, "payload_sha256": digest},
                                       sort_keys=True, indent=1) + "\n", encoding="ascii")
            ledger_append(payload["plan_sha256"], payload["fetch_manifest_sha256"], digest, date)
            print("wrote", path.name, digest)
            return 0
        require(False, "use --stage calibrate|list|verdict or --check <receipt>")
        return 2
    except (CheckFailed, OSError, KeyError, ValueError, IndexError) as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
