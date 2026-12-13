#!/usr/bin/env python3
"""PREREG-001: two public life-history tables, and scaling on a sealed half.

Implements preregistrations/PREREG-001-trait-tables.md. Every decision is made
in integer or rational arithmetic; no logarithm and no float is used.

    python3 -I -B probes/biology/trait_tables.py --stage selftest
    python3 -I -B probes/biology/trait_tables.py --stage dev
    python3 -I -B probes/biology/trait_tables.py --stage verdict --write <receipt>
    python3 -I -B probes/biology/trait_tables.py --check <receipt>

Stages:
  selftest  known-answer tests on synthetic species (no data file is read)
  dev       Part A census and the DEV half of Part B (reads no SEALED row)
  verdict   the one run that reads the SEALED half; appends to the run ledger
"""
from __future__ import annotations

import hashlib
import io
import json
import random
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data"
MANIFEST_PATH = ROOT / "manifests" / "fetch_manifest.json"
LEDGER_PATH = ROOT / "verification" / "RUN_LEDGER.jsonl"

SALT = "bi0-living-systems-2026-12|"
SEED_PREFIX = "bi0-prereg-001|"
PERMUTATIONS = 1999
LEVEL = Fraction(1, 80)

UNIT_FACTORS = [Fraction(s) for s in (
    "1000", "12", "365.25", "30.4375", "7", "28.349523125", "453.59237", "2.20462262")]

TRAIT_PAIRS = [
    ("mass", "Adult weight (g)", "5-1_AdultBodyMass_g", Fraction(1)),
    ("longevity", "Maximum longevity (yrs)", "17-1_MaxLongevity_m", Fraction(12)),
    ("gestation", "Gestation/Incubation (days)", "9-1_GestationLen_d", Fraction(1)),
    ("litter", "Litter/Clutch size", "15-1_LitterSize", Fraction(1)),
    ("neonate", "Birth weight (g)", "5-3_NeonateBodyMass_g", Fraction(1)),
    ("weaning", "Weaning (days)", "25-1_WeaningAge_d", Fraction(1)),
]


class CheckFailed(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def fq(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# ------------------------------------------------------------------ loading

def parse_positive(cell: str) -> Fraction | None:
    cell = cell.strip()
    if cell == "" or cell == "-999" or cell == "-999.00":
        return None
    try:
        v = Fraction(cell)
    except (ValueError, ZeroDivisionError):
        return None
    return v if v > 0 else None


def read_table(raw: bytes) -> list[dict[str, str]]:
    text = raw.decode("latin-1")
    lines = [ln.rstrip("\r") for ln in text.split("\n") if ln.strip() != ""]
    header = lines[0].split("\t")
    rows = []
    for ln in lines[1:]:
        cells = ln.split("\t")
        require(len(cells) == len(header), "row width differs from header")
        rows.append(dict(zip(header, cells)))
    return rows


def load_sources() -> tuple[list[dict], list[dict], dict]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))["entries"]
    zraw = (DATA / "anage_dataset.zip").read_bytes()
    praw = (DATA / "PanTHERIA_1-0_WR05_Aug2008.txt").read_bytes()
    require(sha256_bytes(zraw) == manifest["ANAGE"]["sha256"], "AnAge differs from the manifest")
    require(sha256_bytes(praw) == manifest["PANTH"]["sha256"], "PanTHERIA differs from the manifest")
    with zipfile.ZipFile(io.BytesIO(zraw)) as z:
        anage = read_table(z.read("anage_data.txt"))
    panth = read_table(praw)
    for _key, a_col, p_col, _f in TRAIT_PAIRS:
        require(a_col in anage[0], "AnAge column missing: " + a_col)
        require(p_col in panth[0], "PanTHERIA column missing: " + p_col)
    for col in ("Class", "Order", "Genus", "Species", "Metabolic rate (W)", "Body mass (g)"):
        require(col in anage[0], "AnAge column missing: " + col)
    require("MSW05_Binomial" in panth[0], "PanTHERIA column missing: MSW05_Binomial")
    return anage, panth, {"ANAGE": manifest["ANAGE"]["sha256"], "PANTH": manifest["PANTH"]["sha256"]}


def binomial(row: dict) -> str:
    return (row["Genus"].strip() + " " + row["Species"].strip()).strip()


def is_sealed(name: str) -> bool:
    return int(hashlib.sha256((SALT + name).encode("utf-8")).hexdigest(), 16) % 2 == 1


# ------------------------------------------------------------------- Part A

def unit_shaped(r: Fraction) -> bool:
    lo, hi = Fraction(95, 100), Fraction(105, 100)
    for f in UNIT_FACTORS:
        if lo * f <= r <= hi * f or lo * f <= 1 / r <= hi * f:
            return True
    return False


def part_a(anage: list[dict], panth: list[dict]) -> dict:
    a_by = {}
    for row in anage:
        name = binomial(row)
        require(name not in a_by, "duplicate AnAge binomial: " + name)
        a_by[name] = row
    p_by = {}
    for row in panth:
        name = row["MSW05_Binomial"].strip()
        require(name not in p_by, "duplicate PanTHERIA binomial: " + name)
        p_by[name] = row
    shared = sorted(set(a_by) & set(p_by))
    out = {"anage_rows": len(anage), "pantheria_rows": len(panth), "shared_species": len(shared),
           "traits": {}}
    flagged_rows = []
    any_unit = 0
    for key, a_col, p_col, factor in TRAIT_PAIRS:
        n = n2 = n10 = nunit = p_le_a = exact_equal = 0
        for name in shared:
            a = parse_positive(a_by[name][a_col])
            p = parse_positive(p_by[name][p_col])
            if a is None or p is None:
                continue
            a = a * factor
            n += 1
            r = a / p
            if a == p:
                exact_equal += 1
            if p <= a:
                p_le_a += 1
            two = r >= 2 or r <= Fraction(1, 2)
            ten = r >= 10 or r <= Fraction(1, 10)
            unit = two and unit_shaped(r)
            n2 += two
            n10 += ten
            nunit += unit
            if ten or unit:
                flagged_rows.append({"species": name, "trait": key, "anage": fq(a),
                                     "pantheria": fq(p), "ratio": fq(r),
                                     "flag": "10x" if ten else "unit-shaped",
                                     "unit_shaped": bool(unit)})
        any_unit += nunit
        out["traits"][key] = {"pairs": n, "flag_2x": n2, "flag_10x": n10, "unit_shaped": nunit,
                              "identical": exact_equal, "pantheria_at_most_anage": p_le_a}
    mass = out["traits"]["mass"]
    lon = out["traits"]["longevity"]
    share2 = Fraction(mass["flag_2x"], mass["pairs"])
    out["flagged_rows"] = flagged_rows
    out["predictions"] = {
        "A1": {"statement": "share of mass pairs flagged 2x lies in [1/200, 8/100]",
               "value": fq(share2),
               "score": "hit" if Fraction(1, 200) <= share2 <= Fraction(8, 100) else "miss"},
        "A2": {"statement": "at least 3 mass pairs flagged 10x", "value": mass["flag_10x"],
               "score": "hit" if mass["flag_10x"] >= 3 else "miss"},
        "A3": {"statement": "at least one unit-shaped pair in any trait", "value": any_unit,
               "score": "hit" if any_unit >= 1 else "miss"},
        "A4": {"statement": "PanTHERIA longevity <= AnAge longevity in at least 70% of pairs",
               "value": fq(Fraction(lon["pantheria_at_most_anage"], lon["pairs"])),
               "score": "hit" if 10 * lon["pantheria_at_most_anage"] >= 7 * lon["pairs"] else "miss"},
    }
    return out


# ------------------------------------------------------ exact rank statistics

def kendall_s(x: list[int], y: list[int]) -> int:
    """Kendall S = concordant - discordant pairs; ties in x or y count 0.
    x and y are integer ranks. O(n log n) with a Fenwick tree."""
    n = len(x)
    order = sorted(range(n), key=lambda i: x[i])
    size = max(y) + 2
    tree = [0] * (size + 1)

    def add(pos: int) -> None:
        pos += 1
        while pos <= size:
            tree[pos] += 1
            pos += pos & (-pos)

    def prefix(pos: int) -> int:  # count of inserted values <= pos
        pos += 1
        tot = 0
        while pos > 0:
            tot += tree[pos]
            pos -= pos & (-pos)
        return tot

    s = 0
    inserted = 0
    k = 0
    while k < n:
        j = k
        while j < n and x[order[j]] == x[order[k]]:
            j += 1
        for t in range(k, j):
            v = y[order[t]]
            below = prefix(v - 1)
            above = inserted - prefix(v)
            s += below - above
        for t in range(k, j):
            add(y[order[t]])
            inserted += 1
        k = j
    return s


def kendall_s_slow(x: list[int], y: list[int]) -> int:
    s = 0
    n = len(x)
    for i in range(n):
        for j in range(i + 1, n):
            a = (x[i] > x[j]) - (x[i] < x[j])
            b = (y[i] > y[j]) - (y[i] < y[j])
            s += a * b
    return s


def dense_ranks(values: list) -> list[int]:
    """Equal values get equal ranks; ranks start at 0."""
    uniq = sorted(set(values))
    pos = {v: k for k, v in enumerate(uniq)}
    return [pos[v] for v in values]


def permutation_p(x: list[int], y: list[int], test_id: str) -> tuple[int, Fraction]:
    obs = kendall_s(x, y)
    rng = random.Random(SEED_PREFIX + test_id)
    yy = list(y)
    count = 0
    for _ in range(PERMUTATIONS):
        rng.shuffle(yy)
        if abs(kendall_s(x, yy)) >= abs(obs):
            count += 1
    return obs, Fraction(1 + count, 1 + PERMUTATIONS)


def residual_keys(b_vals: list[Fraction], m_vals: list[Fraction], p: int, q: int) -> list[Fraction]:
    """residual = B / M^(p/q); its order equals the order of B^q / M^p."""
    return [bv ** q / mv ** p for bv, mv in zip(b_vals, m_vals)]


def s_at_exponent(b_vals: list[Fraction], m_vals: list[Fraction], expo: Fraction) -> int:
    res = residual_keys(b_vals, m_vals, expo.numerator, expo.denominator)
    return kendall_s(dense_ranks(m_vals), dense_ranks(res))


def exponent_bracket(b_vals: list[Fraction], m_vals: list[Fraction]) -> dict:
    """Neighbouring hundredths between which S changes sign. S is non-increasing."""
    lo, hi = 0, 200
    s_lo = s_at_exponent(b_vals, m_vals, Fraction(lo, 100))
    s_hi = s_at_exponent(b_vals, m_vals, Fraction(hi, 100))
    if not (s_lo > 0 and s_hi < 0):
        return {"found": False, "S_at_0": s_lo, "S_at_2": s_hi}
    while hi - lo > 1:
        mid = (lo + hi) // 2
        s_mid = s_at_exponent(b_vals, m_vals, Fraction(mid, 100))
        if s_mid > 0:
            lo = mid
        else:
            hi = mid
    return {"found": True, "lower": fq(Fraction(lo, 100)), "upper": fq(Fraction(hi, 100)),
            "S_at_lower": s_at_exponent(b_vals, m_vals, Fraction(lo, 100)),
            "S_at_upper": s_at_exponent(b_vals, m_vals, Fraction(hi, 100)),
            "midpoint": fq(Fraction(2 * lo + 1, 200))}


# ------------------------------------------------------------------- Part B

def mammal_population(anage: list[dict]) -> list[dict]:
    pop = []
    for row in anage:
        if row["Class"].strip() != "Mammalia":
            continue
        b = parse_positive(row["Metabolic rate (W)"])
        m = parse_positive(row["Body mass (g)"])
        if b is None or m is None:
            continue
        pop.append({"name": binomial(row), "order": row["Order"].strip(), "B": b, "M": m,
                    "adult": parse_positive(row["Adult weight (g)"]),
                    "longevity": parse_positive(row["Maximum longevity (yrs)"])})
    return pop


def half_summary(rows: list[dict]) -> dict:
    b_vals = [r["B"] for r in rows]
    m_vals = [r["M"] for r in rows]
    return {"species": len(rows), "bracket": exponent_bracket(b_vals, m_vals)}


def confirmatory(rows: list[dict], b_star: Fraction) -> dict:
    b_vals = [r["B"] for r in rows]
    m_vals = [r["M"] for r in rows]
    m_rank = dense_ranks(m_vals)
    out = {}
    for tid, expo in (("B1", Fraction(2, 3)), ("B2", Fraction(3, 4))):
        res = dense_ranks(residual_keys(b_vals, m_vals, expo.numerator, expo.denominator))
        s, p = permutation_p(m_rank, res, tid)
        out[tid] = {"exponent": fq(expo), "S": s, "p_value": fq(p), "n": len(rows),
                    "rejects": p <= LEVEL}
    with_l = [r for r in rows if r["longevity"] is not None and r["adult"] is not None]
    energy = [r["B"] / r["M"] * r["longevity"] for r in with_l]
    s, p = permutation_p(dense_ranks([r["adult"] for r in with_l]), dense_ranks(energy), "B3")
    out["B3"] = {"S": s, "p_value": fq(p), "n": len(with_l), "rejects": p <= LEVEL}
    res = dense_ranks(residual_keys(b_vals, m_vals, b_star.numerator, b_star.denominator))
    # ordinal mass ranks 1..n (ties broken by name order, fixed) for the distance from the middle
    order = sorted(range(len(rows)), key=lambda i: (m_vals[i], rows[i]["name"]))
    ordinal = [0] * len(rows)
    for k, i in enumerate(order):
        ordinal[i] = k + 1
    dist = [abs(2 * ordinal[i] - (len(rows) + 1)) for i in range(len(rows))]
    s, p = permutation_p(dense_ranks(dist), res, "B4")
    out["B4"] = {"b_star": fq(b_star), "S": s, "p_value": fq(p), "n": len(rows),
                 "rejects": p <= LEVEL}
    return out


def score(tests: dict, bracket: dict) -> dict:
    def one(t: dict, want_positive: bool) -> str:
        right_sign = (t["S"] > 0) if want_positive else (t["S"] < 0)
        if right_sign and t["rejects"]:
            return "hit"
        return "partial" if right_sign else "miss"

    inside = (bracket["found"] and Fraction(bracket["lower"]) >= Fraction(68, 100)
              and Fraction(bracket["upper"]) <= Fraction(74, 100))
    return {
        "P-B1": {"statement": "exponent above 2/3, rejected at 1/80", "score": one(tests["B1"], True)},
        "P-B2": {"statement": "exponent below 3/4, rejected at 1/80", "score": one(tests["B2"], False)},
        "P-B3": {"statement": "sealed bracket inside [0.68, 0.74]", "score": "hit" if inside else "miss"},
        "P-B4": {"statement": "lifetime energy per gram falls with mass, at 1/80",
                 "score": one(tests["B3"], False)},
        "P-B5": {"statement": "residuals higher at both ends of the mass range, at 1/80",
                 "score": one(tests["B4"], True)},
    }


def order_brackets(pop: list[dict]) -> dict:
    by: dict[str, list[dict]] = {}
    for r in pop:
        by.setdefault(r["order"], []).append(r)
    out = {}
    for name, rows in sorted(by.items()):
        if len(rows) >= 30:
            out[name] = half_summary(rows)
    return out


# ------------------------------------------------------------------ selftest

def selftest() -> dict:
    """Known-answer tests on synthetic species. Reads no data file."""
    rng = random.Random(SEED_PREFIX + "selftest")
    checks = {}
    # 1. fast and slow Kendall agree, with ties
    ok = True
    for _ in range(200):
        n = rng.randint(2, 40)
        x = [rng.randint(0, 8) for _ in range(n)]
        y = [rng.randint(0, 8) for _ in range(n)]
        ok = ok and kendall_s(x, y) == kendall_s_slow(x, y)
    checks["kendall_fast_equals_slow_200_cases"] = ok
    # 2. an exact power law B = c * M^(3/4) built from perfect fourth powers
    m_vals = [Fraction(k ** 4) for k in range(2, 60)]
    b_vals = [Fraction(7 * k ** 3, 5) for k in range(2, 60)]
    checks["exact_three_quarters_gives_S_zero"] = s_at_exponent(b_vals, m_vals, Fraction(3, 4)) == 0
    checks["exact_three_quarters_S_positive_below"] = s_at_exponent(b_vals, m_vals, Fraction(2, 3)) > 0
    checks["exact_three_quarters_S_negative_above"] = s_at_exponent(b_vals, m_vals, Fraction(4, 5)) < 0
    # 3. unit invariance: rescale B and M by arbitrary rationals
    m2 = [v / Fraction(4535924, 10000) for v in m_vals]
    noisy_b = [v * Fraction(rng.randint(80, 125), 100) for v in b_vals]
    noisy_b2 = [v * Fraction(1000, 7) for v in noisy_b]
    checks["S_unchanged_by_units"] = all(
        s_at_exponent(noisy_b, m_vals, e) == s_at_exponent(noisy_b2, m2, e)
        for e in (Fraction(2, 3), Fraction(71, 100), Fraction(3, 4)))
    # 4. bracket recovers a planted exponent of 0.71 under multiplicative noise
    # 300 draws that are not used; kept so the random stream, and with it the receipt, do not change
    _unused = [rng.randint(5, 10 ** 6) for _ in range(300)]
    # M^(0.71) is irrational; plant it through q-th powers: M = t^100, B = t^71 * noise
    t_vals = [Fraction(rng.randint(2, 40)) for _ in range(300)]
    m3 = [t ** 100 for t in t_vals]
    b3 = [t ** 71 * Fraction(rng.randint(90, 111), 100) for t in t_vals]
    br = exponent_bracket(b3, m3)
    checks["bracket_recovers_planted_0.71"] = br["found"] and br["lower"] in ("7/10", "71/100") \
        and br["upper"] in ("71/100", "18/25")
    # 5. false-alarm calibration of the permutation test at the true exponent
    alarms = 0
    trials = 200
    global PERMUTATIONS
    saved = PERMUTATIONS
    PERMUTATIONS = 199
    try:
        for trial in range(trials):
            t_vals = [Fraction(rng.randint(2, 60)) for _ in range(40)]
            mm = [t ** 4 for t in t_vals]
            bb = [t ** 3 * Fraction(rng.randint(70, 143), 100) for t in t_vals]
            res = dense_ranks(residual_keys(bb, mm, 3, 4))
            _s, p = permutation_p(dense_ranks(mm), res, "selftest-null-%d" % trial)
            alarms += p <= Fraction(1, 20)
        checks["false_alarms_at_true_exponent_at_most_18_of_200"] = alarms <= 18
        # 6. power: the same data tested at 2/3 must usually reject
        hits = 0
        for trial in range(50):
            t_vals = [Fraction(rng.randint(2, 60)) for _ in range(40)]
            mm = [t ** 12 for t in t_vals]
            bb = [t ** 9 * Fraction(rng.randint(90, 111), 100) for t in t_vals]
            res = dense_ranks(residual_keys(bb, mm, 2, 3))
            s, p = permutation_p(dense_ranks(mm), res, "selftest-power-%d" % trial)
            hits += (p <= Fraction(1, 20) and s > 0)
        checks["power_against_two_thirds_at_least_45_of_50"] = hits >= 45
    finally:
        PERMUTATIONS = saved
    # 7. must-fail: a detector that ignores the exponent cannot pass check 2
    checks["wrong_detector_is_caught"] = kendall_s(dense_ranks(m_vals), dense_ranks(b_vals)) != 0
    # 8. unit-shaped flag
    checks["unit_flag_examples"] = (unit_shaped(Fraction(1000)) and unit_shaped(Fraction(1, 12))
                                    and not unit_shaped(Fraction(3)))
    return {"checks": checks, "false_alarms": alarms, "passed": all(checks.values())}


# -------------------------------------------------------------------- ledger

def ledger_entries() -> list[dict]:
    if not LEDGER_PATH.exists():
        return []
    return [json.loads(ln) for ln in LEDGER_PATH.read_text(encoding="ascii").splitlines() if ln]


def ledger_append(stage: str, plan_sha: str, data: dict, output_sha: str, date: str) -> None:
    entries = ledger_entries()
    prev = entries[-1]["entry_sha256"] if entries else "0" * 64
    body = {"n": len(entries) + 1, "date": date, "script": "probes/biology/trait_tables.py",
            "stage": stage, "plan_sha256": plan_sha, "data_sha256": data,
            "output_sha256": output_sha, "previous": prev}
    blob = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("ascii")
    body["entry_sha256"] = sha256_bytes(blob)
    with LEDGER_PATH.open("a", encoding="ascii") as fh:
        fh.write(json.dumps(body, sort_keys=True, separators=(",", ":")) + "\n")


# ---------------------------------------------------------------------- main

def plan_sha() -> str:
    return sha256_bytes((ROOT / "preregistrations" / "PREREG-001-trait-tables.md").read_bytes())


def run_dev() -> dict:
    anage, panth, data = load_sources()
    pop = mammal_population(anage)
    dev = [r for r in pop if not is_sealed(r["name"])]
    return {"stage": "dev", "plan_sha256": plan_sha(), "data_sha256": data,
            "part_a": part_a(anage, panth),
            "part_b_dev": {"population": len(pop), "dev": half_summary(dev),
                           "sealed_species_not_read": len(pop) - len(dev)}}


def run_verdict() -> dict:
    anage, panth, data = load_sources()
    pop = mammal_population(anage)
    dev = [r for r in pop if not is_sealed(r["name"])]
    sealed = [r for r in pop if is_sealed(r["name"])]
    dev_sum = half_summary(dev)
    require(dev_sum["bracket"]["found"], "no exponent bracket on the DEV half")
    b_star = Fraction(dev_sum["bracket"]["midpoint"])
    sealed_sum = half_summary(sealed)
    tests = confirmatory(sealed, b_star)
    return {"stage": "verdict", "plan_sha256": plan_sha(), "data_sha256": data,
            "selftest": selftest(),
            "part_a": part_a(anage, panth),
            "part_b": {"population": len(pop), "dev": dev_sum, "sealed": sealed_sum,
                       "level_per_test": fq(LEVEL), "permutations": PERMUTATIONS,
                       "tests": tests, "predictions": score(tests, sealed_sum["bracket"]),
                       "by_order_descriptive": order_brackets(pop)}}


def main(argv: list[str]) -> int:
    try:
        if "--check" in argv:
            path = Path(argv[argv.index("--check") + 1])
            stored = json.loads(path.read_text(encoding="ascii"))
            fresh = run_verdict()
            blob = json.dumps(fresh, sort_keys=True, separators=(",", ":")).encode("ascii")
            require(stored["payload"] == fresh, "recomputed payload differs from " + path.name)
            require(stored["payload_sha256"] == sha256_bytes(blob), "payload hash differs")
            print("PASS trait_tables payload_sha256=" + stored["payload_sha256"])
            return 0
        stage = argv[argv.index("--stage") + 1] if "--stage" in argv else ""
        if stage == "selftest":
            out = selftest()
            sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")
            return 0 if out["passed"] else 2
        if stage == "dev":
            sys.stdout.write(json.dumps(run_dev(), sort_keys=True, indent=1) + "\n")
            return 0
        if stage == "verdict":
            require("--write" in argv and "--date" in argv, "verdict needs --write <file> --date <YYYY-MM-DD>")
            path = Path(argv[argv.index("--write") + 1])
            date = argv[argv.index("--date") + 1]
            prior = [e for e in ledger_entries()
                     if e["script"].endswith("trait_tables.py") and e["stage"] == "verdict"]
            require(not prior, "a verdict run is already in the ledger; the sealed half opens once")
            payload = run_verdict()
            require(payload["selftest"]["passed"], "selftest failed; no verdict")
            blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")
            digest = sha256_bytes(blob)
            path.write_text(json.dumps({"payload": payload, "payload_sha256": digest},
                                       sort_keys=True, indent=1) + "\n", encoding="ascii")
            ledger_append("verdict", payload["plan_sha256"], payload["data_sha256"], digest, date)
            print("wrote", path.name, digest)
            return 0
        require(False, "use --stage selftest|dev|verdict or --check <receipt>")
        return 2
    except (CheckFailed, OSError, KeyError, ValueError, IndexError) as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
