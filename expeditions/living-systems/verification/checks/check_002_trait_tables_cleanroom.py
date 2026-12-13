#!/usr/bin/env python3
"""check_002: clean-room verifier for PREREG-001 (two public mammal trait tables).

Written by an AI agent. Not reviewed by a person.

Independence: this file was written from the plan text
(preregistrations/PREREG-001-trait-tables.md) and the two data files only.
It does not import, open or read any file under probes/ except the JSON
receipt, which is read as data, after this script's own numbers exist, for
comparison only.

House rules followed here:
  * Python 3 standard library only.
  * Every quantity that decides a result is an int or a fractions.Fraction.
    No float and no logarithm is used anywhere (timing uses integer ns).
  * No bare assert: require(cond, msg) raises in every interpreter mode.
  * Data files are parsed as untrusted bytes. Nothing in data/ is executed
    or extracted to disk. Run as:  python3 -I -B <this file>
  * One line per check, PASS or FAIL. Exit status 2 on any FAIL.

Readings of the plan used where its text leaves a choice (each is reported
by the script on a line that starts with READING):
  R1  decimal strings: [+-]digits[.digits][e[+-]digits]; scientific notation
      (three PanTHERIA neonate cells) is parsed exactly, not dropped.
  R2  "within 5% of c": |x - c| <= c/20, bounds included, x = r or x = 1/r.
  R3  A1 share = (mass pairs flagged 2x) / (mass pairs compared).
  R4  the split hash is taken over the UTF-8 bytes of the salted string;
      "odd" is the low bit of the digest read as a big-endian integer.
  R5  M in Part B is `Body mass (g)` (the mass that goes with the metabolic
      rate); `Adult weight (g)` is used only as the B3 mass variable.
  R6  exponent bracket: (k, k+1) with S(k/100) > 0 > S((k+1)/100).
  R7  b* for B4 = (2k+1)/200, the midpoint of the DEV bracket (k, k+1).
  R8  rank(M) in B4 is the mid-rank, so 2*rank(M) is an integer and
      abs(2*rank(M) - (n+1)) = abs(2*#less + #equal - n).
  R9  per-order brackets use all species of the order in the full
      population (DEV and SEALED together).
  R10 permutations: species are held in AnAge file order; a list of
      indices 0..n-1 is shuffled IN PLACE, cumulatively, once per
      permutation, by random.Random("bi0-prereg-001|" + id).shuffle, with
      id in "B1".."B4"; the shuffled list re-assigns the residual-side
      variable (B1, B2, B4: the residual; B3: the energy product) to the
      species, the mass-side variable stays fixed.  The plan states only
      the seed string, the count m = 1999 and the p-value formula; it does
      not state the species order, the shuffled object, or whether shuffles
      are cumulative.  R10 is therefore this script's own documented
      procedure, not a quotation of the plan.
  R11 a test "rejects at 1/80" when p <= 1/80 (the plan does not say
      whether the bound is included).

Output lines: PASS / FAIL (checks), MUSTFAIL ... PASS / FAIL (controls),
DISAGREE (this script's value differs from the receipt on a point the plan
leaves open), MINE / READING / FINDING / INFO / ELAPSED (no verdict).
Exit status is 2 on any FAIL and 0 otherwise; DISAGREE lines are counted
in the RESULT line but do not, alone, change the exit status.

State on 2026-12-13: every Part A number, every deterministic Part B
number except one, and all four permutation p-values equal the receipt.
The exception is B4's S: 5273 under R8 (mid-rank, fixed before the receipt
was opened and not changed since), 5272 in the receipt.  After this
verifier's first report (which left that comparison as a FAIL) the probe's
author disclosed, in words, that the probe ranks masses 1..n with ties
broken by binomial name order.  The plan states no tie rule, and the
receipt is a one-time verdict that is not re-run.  The comparison is
therefore reported as a DISAGREE line, and B4 is checked three ways: (a)
the receipt's S equals S under the disclosed rule, (b) it lies inside the
range of S over all tie-breakings of the tied masses, (c) the decision at
1/80 is the same at the smallest |S| in that range.  B1's decision at
m = 1999 depends on the permutation procedure the plan does not pin down
(INFO line); a 100000-permutation run in this script shows the receipt's
non-rejection is the right side of 1/80.
"""

import hashlib
import io
import itertools
import json
import os
import random
import re
import sys
import time
import zipfile
from fractions import Fraction
from functools import cmp_to_key
from math import gcd

# --------------------------------------------------------------------------
# plumbing
# --------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PLAN_REL = "preregistrations/PREREG-001-trait-tables.md"
MANIFEST = os.path.join(ROOT, "manifests", "fetch_manifest.json")
DATA_DIR = os.path.join(ROOT, "data")
RECEIPT = os.path.join(ROOT, "probes", "biology", "trait_tables_receipt.json")

MAX_BYTES = 64 * 1024 * 1024  # refuse absurd inputs (zip-bomb guard)

FAILS = []
DISAGREES = []
NCHECK = [0]


class CheckError(Exception):
    pass


def require(cond, msg):
    """Internal invariant. Unlike assert, this is active under -O."""
    if not cond:
        raise CheckError(msg)


def check(name, cond, detail=""):
    NCHECK[0] += 1
    ok = bool(cond)
    line = ("PASS " if ok else "FAIL ") + name
    if detail:
        line += " :: " + detail
    print(line)
    if not ok:
        FAILS.append(name)
    return ok


def mustfail(name, cond, detail=""):
    """A control that must trip the instrument. cond = it tripped."""
    NCHECK[0] += 1
    ok = bool(cond)
    line = "MUSTFAIL " + name + (" PASS" if ok else " FAIL")
    if detail:
        line += " :: " + detail
    print(line)
    if not ok:
        FAILS.append("MUSTFAIL " + name)
    return ok


def note(tag, text):
    print(tag + " " + text)


def disagree(text):
    """This script's value differs from the receipt because the plan leaves a
    choice open. Counted and reported; not a FAIL, does not set exit 2."""
    DISAGREES.append(text)
    print("DISAGREE " + text)


def fr(x):
    """Fraction or int -> 'p/q' text (no float formatting anywhere)."""
    if isinstance(x, Fraction):
        if x.denominator == 1:
            return str(x.numerator)
        return "%d/%d" % (x.numerator, x.denominator)
    return str(x)


def sign(v):
    return (v > 0) - (v < 0)


def popcount(v):
    return v.bit_count()


if not hasattr(int, "bit_count"):  # Python < 3.10

    def popcount(v):  # noqa: F811
        return bin(v).count("1")


# --------------------------------------------------------------------------
# loading (untrusted input: bytes in, strings and Fractions out)
# --------------------------------------------------------------------------

DEC_RE = re.compile(r"^[+-]?[0-9]+(\.[0-9]*)?([eE][+-]?[0-9]+)?$")
PLAIN_RE = re.compile(r"^[+-]?[0-9]+(\.[0-9]*)?$")


def parse_decimal(s):
    """Exact rational from a decimal string (reading R1). None if empty."""
    t = s.strip()
    if t == "":
        return None
    require(DEC_RE.match(t) is not None, "unparseable number: %r" % (s,))
    return Fraction(t)


def read_bytes(path):
    size = os.path.getsize(path)
    require(size <= MAX_BYTES, "file too large: %s" % path)
    with open(path, "rb") as fh:
        return fh.read()


def parse_table(raw, label):
    text = raw.decode("utf-8", "strict")
    lines = [ln for ln in re.split(r"\r\n|\n|\r", text) if ln != ""]
    require(len(lines) >= 2, label + ": no data rows")
    header = lines[0].split("\t")
    require(len(set(header)) == len(header), label + ": duplicate column name")
    rows = []
    for ln in lines[1:]:
        cells = ln.split("\t")
        require(len(cells) == len(header), label + ": ragged row")
        rows.append(cells)
    return header, rows


ANAGE_NUM = [
    "Adult weight (g)",
    "Maximum longevity (yrs)",
    "Gestation/Incubation (days)",
    "Litter/Clutch size",
    "Birth weight (g)",
    "Weaning (days)",
    "Metabolic rate (W)",
    "Body mass (g)",
]
ANAGE_TXT = ["Class", "Order", "Genus", "Species"]

# key, AnAge column, PanTHERIA column, factor applied to AnAge
TRAITS = [
    ("mass", "Adult weight (g)", "5-1_AdultBodyMass_g", Fraction(1)),
    ("longevity", "Maximum longevity (yrs)", "17-1_MaxLongevity_m", Fraction(12)),
    ("gestation", "Gestation/Incubation (days)", "9-1_GestationLen_d", Fraction(1)),
    ("litter", "Litter/Clutch size", "15-1_LitterSize", Fraction(1)),
    ("neonate", "Birth weight (g)", "5-3_NeonateBodyMass_g", Fraction(1)),
    ("weaning", "Weaning (days)", "25-1_WeaningAge_d", Fraction(1)),
]

UNIT_CONSTANTS = [
    Fraction("1000"),
    Fraction("12"),
    Fraction("365.25"),
    Fraction("30.4375"),
    Fraction("7"),
    Fraction("28.349523125"),
    Fraction("453.59237"),
    Fraction("2.20462262"),
]


def load_anage(zip_bytes):
    zf = zipfile.ZipFile(io.BytesIO(zip_bytes))
    members = [zi for zi in zf.infolist() if zi.filename == "anage_data.txt"]
    require(len(members) == 1, "AnAge zip: expected one anage_data.txt")
    require(members[0].file_size <= MAX_BYTES, "AnAge member too large")
    with zf.open(members[0]) as fh:
        raw = fh.read(MAX_BYTES + 1)
    require(len(raw) == members[0].file_size, "AnAge member size mismatch")
    header, rows = parse_table(raw, "AnAge")
    ix = {}
    for col in ANAGE_NUM + ANAGE_TXT:
        require(col in header, "AnAge: column missing: " + col)
        ix[col] = header.index(col)
    out = []
    seen = set()
    for cells in rows:
        rec = {}
        for col in ANAGE_TXT:
            rec[col] = cells[ix[col]]
        for col in ANAGE_NUM:
            rec[col] = parse_decimal(cells[ix[col]])
            rec["raw:" + col] = cells[ix[col]]
        rec["name"] = (rec["Genus"] + " " + rec["Species"]).strip()
        rec["hash_name"] = rec["Genus"] + " " + rec["Species"]
        require(rec["name"] not in seen, "AnAge: duplicate binomial " + rec["name"])
        seen.add(rec["name"])
        out.append(rec)
    return out


def load_pantheria(raw):
    header, rows = parse_table(raw, "PanTHERIA")
    cols = [t[2] for t in TRAITS]
    ix = {}
    for col in cols + ["MSW05_Binomial"]:
        require(col in header, "PanTHERIA: column missing: " + col)
        ix[col] = header.index(col)
    out = {}
    for cells in rows:
        name = cells[ix["MSW05_Binomial"]].strip()
        require(name not in out, "PanTHERIA: duplicate binomial " + name)
        rec = {}
        for col in cols:
            rec[col] = parse_decimal(cells[ix[col]])
            rec["raw:" + col] = cells[ix[col]]
        out[name] = rec
    return out


# --------------------------------------------------------------------------
# Part A
# --------------------------------------------------------------------------


def near_unit(x, strict=False, multiplicative=False):
    for c in UNIT_CONSTANTS:
        if multiplicative:
            lo, hi = c * 20 / 21, c * 21 / 20
        else:
            lo, hi = c * 19 / 20, c * 21 / 20
        if strict:
            if lo < x < hi:
                return True
        elif lo <= x <= hi:
            return True
    return False


def flags_for(r, strict=False, multiplicative=False):
    f2 = (r >= 2) or (r <= Fraction(1, 2))
    f10 = (r >= 10) or (r <= Fraction(1, 10))
    fu = f2 and (
        near_unit(r, strict, multiplicative) or near_unit(1 / r, strict, multiplicative)
    )
    return f2, f10, fu


def part_a(anage, panth, plain_only=False, strict=False, multiplicative=False):
    """Returns per-trait counts and the A1..A4 outcomes."""
    shared = [rec for rec in anage if rec["name"] in panth]
    res = {"n_shared": len(shared), "traits": {}, "flagged": {}}
    for key, acol, pcol, factor in TRAITS:
        n = n2 = n10 = nu = 0
        p_le_a = 0
        ident = 0
        flagged = []
        for rec in shared:
            a = rec[acol]
            prec = panth[rec["name"]]
            p = prec[pcol]
            if a is None or p is None:
                continue
            if plain_only and not (
                PLAIN_RE.match(rec["raw:" + acol].strip())
                and PLAIN_RE.match(prec["raw:" + pcol].strip())
            ):
                continue
            a = a * factor
            if not (a > 0 and p > 0):
                continue
            n += 1
            r = a / p
            f2, f10, fu = flags_for(r, strict, multiplicative)
            n2 += f2
            n10 += f10
            nu += fu
            if p <= a:
                p_le_a += 1
            if p == a:
                ident += 1
            if f2:
                flagged.append((rec["name"], r, f10, fu, a, p))
        res["traits"][key] = {
            "n": n,
            "n2x": n2,
            "n10x": n10,
            "n_unit": nu,
            "p_le_a": p_le_a,
            "identical": ident,
        }
        res["flagged"][key] = flagged
    m = res["traits"]["mass"]
    lg = res["traits"]["longevity"]
    require(m["n"] > 0 and lg["n"] > 0, "Part A: empty mass or longevity set")
    res["a1_share"] = Fraction(m["n2x"], m["n"])
    res["A1"] = Fraction(1, 200) <= res["a1_share"] <= Fraction(8, 100)
    res["A2"] = m["n10x"] >= 3
    res["unit_total"] = sum(t["n_unit"] for t in res["traits"].values())
    res["A3"] = res["unit_total"] >= 1
    res["a4_share"] = Fraction(lg["p_le_a"], lg["n"])
    res["A4"] = res["a4_share"] >= Fraction(7, 10)
    return res


# --------------------------------------------------------------------------
# Part B instrument
# --------------------------------------------------------------------------


def lcm(a, b):
    return a // gcd(a, b) * b


def to_int_scale(values):
    """Common-denominator scaling: positive Fractions -> positive ints.
    S is unchanged by a change of units, so this scaling is free."""
    d = 1
    for v in values:
        d = lcm(d, v.denominator)
    out = []
    for v in values:
        w = v * d
        require(w.denominator == 1 and w > 0, "scaling failed")
        out.append(w.numerator)
    return out


def dense_ranks_cmp(items, cmp):
    n = len(items)
    order = sorted(range(n), key=cmp_to_key(lambda a, b: cmp(items[a], items[b])))
    ranks = [0] * n
    r = 0
    for pos in range(n):
        if pos > 0 and cmp(items[order[pos - 1]], items[order[pos]]) != 0:
            r += 1
        ranks[order[pos]] = r
    return ranks


def dense_ranks(values):
    distinct = sorted(set(values))
    where = {v: i for i, v in enumerate(distinct)}
    return [where[v] for v in values]


def ratio_cmp(a, b):
    """Compare a[0]/a[1] with b[0]/b[1], positive ints, by cross-multiplying."""
    return sign(a[0] * b[1] - b[0] * a[1])


def residual_ranks(bs, ms, p, q):
    """Dense ranks of B / M^(p/q), q > 0, p any integer.
    residual_i > residual_j  <=>  B_i^q * M_j^p > B_j^q * M_i^p  (the plan's
    inequality); for p < 0 both sides are multiplied by (M_i*M_j)^|p|."""
    require(q > 0, "q must be positive")
    bi = to_int_scale(bs)
    mi = to_int_scale(ms)
    if p >= 0:
        keys = [(b ** q, m ** p) for b, m in zip(bi, mi)]
    else:
        keys = [(b ** q * m ** (-p), 1) for b, m in zip(bi, mi)]
    return dense_ranks_cmp(keys, ratio_cmp)


class KendallStruct(object):
    """O(n * n/wordsize) Kendall S with ties, reusable across permutations.

    Elements are visited in increasing x. Earlier elements sit in an integer
    bit mask, one bit per element, at a slot ordered by y. For the current
    element: (#earlier with smaller y) - (#earlier with larger y) is added.
    Elements with equal x are inserted together after they were all scored,
    so a pair tied in x contributes 0; elements with equal y occupy a
    contiguous slot range that is skipped, so a pair tied in y contributes 0.
    """

    def __init__(self, xr, yr):
        n = len(xr)
        require(len(yr) == n, "length mismatch")
        self.n = n
        order_y = sorted(range(n), key=lambda i: yr[i])
        self.lowmask = [0] * n
        self.hi = [0] * n
        self.bit = [0] * n
        pos = 0
        while pos < n:
            end = pos
            while end < n and yr[order_y[end]] == yr[order_y[pos]]:
                end += 1
            for s in range(pos, end):
                i = order_y[s]
                self.lowmask[i] = (1 << pos) - 1
                self.hi[i] = end
                self.bit[i] = 1 << s
            pos = end
        order_x = sorted(range(n), key=lambda i: xr[i])
        self.groups = []
        pos = 0
        while pos < n:
            end = pos
            while end < n and xr[order_x[end]] == xr[order_x[pos]]:
                end += 1
            self.groups.append(order_x[pos:end])
            pos = end

    def s(self, perm=None):
        """S when the species at position i carries the y of species perm[i]."""
        lowmask, hi, bit = self.lowmask, self.hi, self.bit
        mask = 0
        total = 0
        for g in self.groups:
            add = 0
            for i in g:
                j = i if perm is None else perm[i]
                total += popcount(mask & lowmask[j]) - popcount(mask >> hi[j])
                add |= bit[j]
            mask |= add
        return total


def kendall_fast(xr, yr):
    return KendallStruct(xr, yr).s()


def kendall_slow(xs, ys):
    """Literal O(n^2) definition on comparable values."""
    n = len(xs)
    total = 0
    for i in range(n):
        for j in range(i + 1, n):
            total += sign(xs[i] - xs[j]) * sign(ys[i] - ys[j])
    return total


def s_exponent_slow(bs, ms, p, q):
    """The plan's formula, literally, on unscaled Fractions (p >= 0, q > 0)."""
    require(p >= 0 and q > 0, "slow path: p >= 0, q > 0")
    n = len(bs)
    bq = [b ** q for b in bs]
    mp = [m ** p for m in ms]
    total = 0
    for i in range(n):
        for j in range(i + 1, n):
            lhs = bq[i] * mp[j]
            rhs = bq[j] * mp[i]
            total += sign(ms[i] - ms[j]) * sign(lhs - rhs)
    return total


def s_exponent(bs, ms, p, q):
    return kendall_fast(dense_ranks(ms), residual_ranks(bs, ms, p, q))


def s_hundredth(bs, ms, k, cache):
    if k not in cache:
        g = gcd(abs(k), 100)
        cache[k] = s_exponent(bs, ms, k // g, 100 // g)
    return cache[k]


def bracket(bs, ms, kmin=-100, kmax=200):
    """(k_pos, k_neg, S(k_pos/100), S(k_neg/100), monotone):
    k_pos = largest hundredth with S > 0, k_neg = smallest with S < 0.
    The plan's bracket exists when k_neg == k_pos + 1."""
    cache = {}
    require(s_hundredth(bs, ms, kmin, cache) > 0, "bracket: S(kmin) not > 0")
    require(s_hundredth(bs, ms, kmax, cache) < 0, "bracket: S(kmax) not < 0")
    lo, hi = kmin, kmax
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if s_hundredth(bs, ms, mid, cache) > 0:
            lo = mid
        else:
            hi = mid
    kneg = hi
    while s_hundredth(bs, ms, kneg, cache) == 0:
        kneg += 1
    ks = sorted(cache)
    mono = all(cache[ks[i]] >= cache[ks[i + 1]] for i in range(len(ks) - 1))
    return lo, kneg, cache[lo], cache[kneg], mono


def perm_test(xr, yr, seed, m=1999):
    """Reading R10. Returns (S_obs, count, p)."""
    ks = KendallStruct(xr, yr)
    s_obs = ks.s()
    a_obs = abs(s_obs)
    rng = random.Random(seed)
    perm = list(range(ks.n))
    count = 0
    for _ in range(m):
        rng.shuffle(perm)
        if abs(ks.s(perm)) >= a_obs:
            count += 1
    return s_obs, count, Fraction(1 + count, 1 + m)


def is_sealed(hash_name):
    digest = hashlib.sha256(
        ("bi0-living-systems-2026-12|" + hash_name).encode("utf-8")
    ).digest()
    return int.from_bytes(digest, "big") % 2 == 1


SEED_PREFIX = "bi0-prereg-001|"
LEVEL = Fraction(1, 80)


def part_b(anage, do_perms=True):
    pop = [
        rec
        for rec in anage
        if rec["Class"] == "Mammalia"
        and rec["Metabolic rate (W)"] is not None
        and rec["Body mass (g)"] is not None
        and rec["Metabolic rate (W)"] > 0
        and rec["Body mass (g)"] > 0
    ]
    dev = [rec for rec in pop if not is_sealed(rec["hash_name"])]
    sealed = [rec for rec in pop if is_sealed(rec["hash_name"])]
    res = {"pop": pop, "dev": dev, "sealed": sealed}

    def bm(recs):
        return (
            [rec["Metabolic rate (W)"] for rec in recs],
            [rec["Body mass (g)"] for rec in recs],
        )

    db, dm = bm(dev)
    sb, sm = bm(sealed)
    res["dev_bracket"] = bracket(db, dm)
    res["sealed_bracket"] = bracket(sb, sm)
    res["full_bracket"] = bracket(*bm(pop))

    kdev = res["dev_bracket"][0]
    require(res["dev_bracket"][1] == kdev + 1, "DEV bracket is degenerate")
    bstar = Fraction(2 * kdev + 1, 200)
    res["bstar"] = bstar

    sm_ranks = dense_ranks(sm)
    tests = {}
    # B1, B2
    for tid, (p, q) in (("B1", (2, 3)), ("B2", (3, 4))):
        tests[tid] = {"x": sm_ranks, "y": residual_ranks(sb, sm, p, q), "n": len(sealed)}
    # B3
    s3 = [
        rec
        for rec in sealed
        if rec["Maximum longevity (yrs)"] is not None
        and rec["Maximum longevity (yrs)"] > 0
    ]
    res["b3_missing_adult_weight"] = sum(
        1 for rec in s3 if rec["Adult weight (g)"] is None or rec["Adult weight (g)"] <= 0
    )
    s3 = [
        rec for rec in s3 if rec["Adult weight (g)"] is not None and rec["Adult weight (g)"] > 0
    ]
    res["b3_recs"] = s3
    energy = [
        rec["Metabolic rate (W)"] / rec["Body mass (g)"] * rec["Maximum longevity (yrs)"]
        for rec in s3
    ]
    tests["B3"] = {
        "x": dense_ranks([rec["Adult weight (g)"] for rec in s3]),
        "y": dense_ranks(energy),
        "n": len(s3),
    }
    # B4
    n = len(sealed)
    less = [sum(1 for v in sm if v < u) for u in sm]
    equal = [sum(1 for v in sm if v == u) for u in sm]  # includes itself
    # mid-rank = less + (equal + 1)/2  ->  2*rank - (n+1) = 2*less + equal - n
    dist = [abs(2 * less[i] + equal[i] - n) for i in range(n)]
    res["b4_dist"] = dist
    res["b4_mass_ties"] = sum(1 for e in equal if e > 1)
    tests["B4"] = {
        "x": dist,
        "y": residual_ranks(sb, sm, bstar.numerator, bstar.denominator),
        "n": n,
    }
    for tid in ("B1", "B2", "B3", "B4"):
        t = tests[tid]
        if do_perms:
            s_obs, count, pval = perm_test(t["x"], t["y"], SEED_PREFIX + tid)
            t.update({"S": s_obs, "count": count, "p": pval, "reject": pval <= LEVEL})
        else:
            t["S"] = kendall_fast(t["x"], t["y"])
    res["tests"] = tests

    # per-order descriptive brackets (reading R9)
    counts = {}
    for rec in pop:
        counts[rec["Order"]] = counts.get(rec["Order"], 0) + 1
    res["order_counts"] = counts
    res["order_brackets"] = {}
    for order in sorted(counts):
        if counts[order] >= 30:
            recs = [rec for rec in pop if rec["Order"] == order]
            res["order_brackets"][order] = bracket(*bm(recs))
    return res


def score_directional(test, want_sign):
    """hit / partial / miss for P-B1, P-B2, P-B4, P-B5."""
    if sign(test["S"]) != want_sign:
        return "miss"
    return "hit" if test["reject"] else "partial"


# --------------------------------------------------------------------------
# receipt comparison
# --------------------------------------------------------------------------


def rq(v):
    """Receipt number -> Fraction. Floats never get this far (see load_json)."""
    require(not isinstance(v, bool), "receipt: boolean where a number was expected")
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, Fraction):
        return v
    if isinstance(v, str):
        require(re.match(r"^-?[0-9]+(/[0-9]+)?$", v) is not None,
                "receipt: not a rational: %r" % (v,))
        return Fraction(v)
    raise CheckError("receipt: unexpected value %r" % (v,))


def dig(obj, *path):
    cur = obj
    for key in path:
        require(isinstance(cur, dict) and key in cur,
                "receipt: missing key " + "/".join(str(p) for p in path))
        cur = cur[key]
    return cur


def load_json(path):
    with open(path, "rb") as fh:
        text = fh.read().decode("utf-8")
    # any JSON float is turned into an exact Fraction, never a Python float
    return json.loads(text, parse_float=Fraction), text


def score_bool(hit):
    return "hit" if hit else "miss"


def receipt_checks(mine, payload):
    """Deterministic comparisons. Returns a list of (name, ok, detail)."""
    out = []

    def eq(name, a, b):
        ok = (a == b)
        out.append((name, ok, "mine=%s receipt=%s" % (fr(a), fr(b))))

    A = mine["A"]
    B = mine["B"]
    pa = dig(payload, "part_a")
    pb = dig(payload, "part_b")

    eq("data sha256 ANAGE", mine["sha"]["ANAGE"], dig(payload, "data_sha256", "ANAGE"))
    eq("data sha256 PANTH", mine["sha"]["PANTH"], dig(payload, "data_sha256", "PANTH"))
    eq("plan sha256", mine["plan_sha"], dig(payload, "plan_sha256"))

    eq("A rows AnAge", mine["anage_rows"], dig(pa, "anage_rows"))
    eq("A rows PanTHERIA", mine["panth_rows"], dig(pa, "pantheria_rows"))
    eq("A shared species", A["n_shared"], dig(pa, "shared_species"))
    for key, _a, _p, _f in TRAITS:
        t = A["traits"][key]
        r = dig(pa, "traits", key)
        eq("A %s compared pairs" % key, t["n"], dig(r, "pairs"))
        eq("A %s 2x count" % key, t["n2x"], dig(r, "flag_2x"))
        eq("A %s 10x count" % key, t["n10x"], dig(r, "flag_10x"))
        eq("A %s unit-shaped count" % key, t["n_unit"], dig(r, "unit_shaped"))
        eq("A %s PanTHERIA<=AnAge count" % key, t["p_le_a"], dig(r, "pantheria_at_most_anage"))
        eq("A %s identical count" % key, t["identical"], dig(r, "identical"))
    pr = dig(pa, "predictions")
    eq("A1 value", A["a1_share"], rq(dig(pr, "A1", "value")))
    eq("A1 outcome", score_bool(A["A1"]), dig(pr, "A1", "score"))
    eq("A2 value", Fraction(A["traits"]["mass"]["n10x"]), rq(dig(pr, "A2", "value")))
    eq("A2 outcome", score_bool(A["A2"]), dig(pr, "A2", "score"))
    eq("A3 value", Fraction(A["unit_total"]), rq(dig(pr, "A3", "value")))
    eq("A3 outcome", score_bool(A["A3"]), dig(pr, "A3", "score"))
    eq("A4 value", A["a4_share"], rq(dig(pr, "A4", "value")))
    eq("A4 outcome", score_bool(A["A4"]), dig(pr, "A4", "score"))

    my_rows = set()
    for key, _a, _p, _f in TRAITS:
        for name, r, f10, fu, a, p in A["flagged"][key]:
            if f10 or fu:
                my_rows.add((key, name, r, a, p, bool(fu)))
    their_rows = set()
    for row in dig(pa, "flagged_rows"):
        their_rows.add((dig(row, "trait"), dig(row, "species"), rq(dig(row, "ratio")),
                        rq(dig(row, "anage")), rq(dig(row, "pantheria")),
                        bool(dig(row, "unit_shaped"))))
    out.append(("A flagged rows (10x or unit-shaped): species, trait, values, ratio",
                my_rows == their_rows,
                "mine=%d receipt=%d only_mine=%d only_receipt=%d"
                % (len(my_rows), len(their_rows), len(my_rows - their_rows),
                   len(their_rows - my_rows))))

    eq("B population", len(B["pop"]), dig(pb, "population"))
    eq("B DEV species", len(B["dev"]), dig(pb, "dev", "species"))
    eq("B SEALED species", len(B["sealed"]), dig(pb, "sealed", "species"))
    eq("B permutations", Fraction(1999), rq(dig(pb, "permutations")))
    eq("B level per test", LEVEL, rq(dig(pb, "level_per_test")))

    def bracket_eq(label, br, rb):
        k, kneg, s_lo, s_hi, _mono = br
        eq(label + " bracket found", kneg == k + 1, dig(rb, "found"))
        eq(label + " bracket lower", Fraction(k, 100), rq(dig(rb, "lower")))
        eq(label + " bracket upper", Fraction(kneg, 100), rq(dig(rb, "upper")))
        eq(label + " bracket midpoint", Fraction(k + kneg, 200), rq(dig(rb, "midpoint")))
        eq(label + " S at lower", s_lo, dig(rb, "S_at_lower"))
        eq(label + " S at upper", s_hi, dig(rb, "S_at_upper"))

    bracket_eq("B DEV", B["dev_bracket"], dig(pb, "dev", "bracket"))
    bracket_eq("B SEALED", B["sealed_bracket"], dig(pb, "sealed", "bracket"))

    ro = dig(pb, "by_order_descriptive")
    eq("B orders with >= 30 species", sorted(B["order_brackets"]), sorted(ro))
    for order in sorted(B["order_brackets"]):
        if order in ro:
            eq("B order %s species" % order, B["order_counts"][order], dig(ro, order, "species"))
            bracket_eq("B order %s" % order, B["order_brackets"][order],
                       dig(ro, order, "bracket"))

    rt = dig(pb, "tests")
    eq("B1 exponent", Fraction(2, 3), rq(dig(rt, "B1", "exponent")))
    eq("B2 exponent", Fraction(3, 4), rq(dig(rt, "B2", "exponent")))
    eq("B4 b_star", B["bstar"], rq(dig(rt, "B4", "b_star")))
    for tid in ("B1", "B2", "B3", "B4"):
        eq("%s n (SEALED)" % tid, B["tests"][tid]["n"], dig(rt, tid, "n"))
        if tid != "B4":
            # B4's S depends on a tie rule the plan does not state; it is
            # handled in main() (DISAGREE line and three checks).
            eq("%s S (SEALED)" % tid, B["tests"][tid]["S"], dig(rt, tid, "S"))

    rp = dig(pb, "predictions")
    for pid in ("P-B1", "P-B2", "P-B3", "P-B4", "P-B5"):
        eq(pid + " outcome", mine["scores"][pid], dig(rp, pid, "score"))
    return out


def noise_ok(c1, c2):
    """Two independent Binomial(m, p) counts: |c1-c2| within 4 standard
    deviations, using var(c1-c2) <= c1+c2 (+1 as a floor). Integers only."""
    return (c1 - c2) * (c1 - c2) <= 16 * (c1 + c2 + 1)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------


def main():
    t0 = time.monotonic_ns()
    print("check_002 clean-room verifier for PREREG-001 (" + PLAN_REL + ")")
    print("python " + sys.version.split()[0] + " optimize=" + str(sys.flags.optimize)
          + " isolated=" + str(sys.flags.isolated))

    # ---- 1. hashes -------------------------------------------------------
    manifest = load_json(MANIFEST)[0]["entries"]
    raws = {}
    sha = {}
    for eid in ("ANAGE", "PANTH"):
        entry = manifest[eid]
        fname = entry["file"]
        require(os.path.basename(fname) == fname, "manifest file name has a path")
        raw = read_bytes(os.path.join(DATA_DIR, fname))
        raws[eid] = raw
        sha[eid] = hashlib.sha256(raw).hexdigest()
        check("sha256 " + eid + " equals fetch manifest",
              sha[eid] == entry["sha256"] and len(raw) == entry["bytes"],
              "%s bytes=%d sha256=%s" % (fname, len(raw), sha[eid]))
    tampered = bytearray(raws["PANTH"])
    tampered[len(tampered) // 2] ^= 1
    mustfail("hash check trips on one flipped bit",
             hashlib.sha256(bytes(tampered)).hexdigest() != manifest["PANTH"]["sha256"],
             "PanTHERIA copy in memory, bit 0 of the middle byte flipped")
    plan_sha = hashlib.sha256(read_bytes(os.path.join(ROOT, PLAN_REL))).hexdigest()

    anage = load_anage(raws["ANAGE"])
    panth = load_pantheria(raws["PANTH"])
    note("INFO", "AnAge rows=%d PanTHERIA rows=%d" % (len(anage), len(panth)))

    # ---- 2. Part A -------------------------------------------------------
    A = part_a(anage, panth)
    for key, _a, _p, _f in TRAITS:
        t = A["traits"][key]
        note("MINE", "A %-9s pairs=%d 2x=%d 10x=%d unit-shaped=%d PanTHERIA<=AnAge=%d identical=%d"
             % (key, t["n"], t["n2x"], t["n10x"], t["n_unit"], t["p_le_a"], t["identical"]))
    note("MINE", "A1 %s share=%s | A2 %s mass10x=%d | A3 %s unit-shaped=%d | A4 %s share=%s"
         % (score_bool(A["A1"]), fr(A["a1_share"]), score_bool(A["A2"]),
            A["traits"]["mass"]["n10x"], score_bool(A["A3"]), A["unit_total"],
            score_bool(A["A4"]), fr(A["a4_share"])))

    def a_counts(res):
        return [(k, res["traits"][k]["n"], res["traits"][k]["n2x"], res["traits"][k]["n10x"],
                 res["traits"][k]["n_unit"]) for k in sorted(res["traits"])]

    alt = part_a(anage, panth, plain_only=True)
    note("READING", "R1 scientific-notation cells parsed exactly. If they were treated as "
         "unparseable instead: neonate pairs %d -> %d; other counts %s"
         % (A["traits"]["neonate"]["n"], alt["traits"]["neonate"]["n"],
            "unchanged" if [c for c in a_counts(alt) if c[0] != "neonate"]
            == [c for c in a_counts(A) if c[0] != "neonate"] else "CHANGED"))
    alt_s = part_a(anage, panth, strict=True)
    alt_m = part_a(anage, panth, multiplicative=True)
    note("READING", "R2 'within 5%%' = |x-c| <= c/20. Strict bounds: counts %s. "
         "Multiplicative band [c/1.05, 1.05c]: counts %s"
         % ("unchanged" if a_counts(alt_s) == a_counts(A) else "CHANGED",
            "unchanged" if a_counts(alt_m) == a_counts(A) else "CHANGED"))

    # ---- 3. Part B, deterministic part and permutations ------------------
    tb = time.monotonic_ns()
    B = part_b(anage)
    print("ELAPSED part-B ms=%d" % ((time.monotonic_ns() - tb) // 1000000))
    sealed = B["sealed"]
    sb = [rec["Metabolic rate (W)"] for rec in sealed]
    sm = [rec["Body mass (g)"] for rec in sealed]
    note("MINE", "B population=%d DEV=%d SEALED=%d B3-subset=%d"
         % (len(B["pop"]), len(B["dev"]), len(sealed), B["tests"]["B3"]["n"]))
    for label, key in (("DEV", "dev_bracket"), ("SEALED", "sealed_bracket"),
                       ("FULL (not in plan)", "full_bracket")):
        k, kneg, s_lo, s_hi, mono = B[key]
        note("MINE", "B bracket %s: %d/100 .. %d/100, S=%d .. %d" % (label, k, kneg, s_lo, s_hi))
    for order in sorted(B["order_brackets"]):
        k, kneg, s_lo, s_hi, mono = B["order_brackets"][order]
        note("MINE", "B order %s n=%d bracket %d/100 .. %d/100, S=%d .. %d"
             % (order, B["order_counts"][order], k, kneg, s_lo, s_hi))
    for tid in ("B1", "B2", "B3", "B4"):
        t = B["tests"][tid]
        note("MINE", "%s n=%d S=%d perm-count=%d p=%s %s at 1/80"
             % (tid, t["n"], t["S"], t["count"], fr(t["p"]),
                "rejects" if t["reject"] else "does not reject"))
    check("S(b) non-increasing in b on every exponent evaluated",
          all(B[key][4] for key in ("dev_bracket", "sealed_bracket", "full_bracket"))
          and all(v[4] for v in B["order_brackets"].values()),
          "plan claim 'S(b) does not increase as b increases'")
    check("every bracket is a pair of neighbouring hundredths",
          all(B[key][1] == B[key][0] + 1 for key in ("dev_bracket", "sealed_bracket"))
          and all(v[1] == v[0] + 1 for v in B["order_brackets"].values()),
          "no S(k/100) is exactly 0 at a bracket end")
    check("B3 subset: every row has a positive Adult weight (g)",
          B["b3_missing_adult_weight"] == 0,
          "plan requires positive longevity only; adult weight is the B3 mass variable")

    b3r = B["b3_recs"]
    b3_alt = kendall_fast(
        dense_ranks([rec["Body mass (g)"] for rec in b3r]), B["tests"]["B3"]["y"])
    note("READING", "R5 B3 mass variable is `Adult weight (g)` as the plan's table says "
         "(S=%d); with `Body mass (g)` instead S would be %d"
         % (B["tests"]["B3"]["S"], b3_alt))
    ks, ksn = B["sealed_bracket"][0], B["sealed_bracket"][1]
    scores = {
        "P-B1": score_directional(B["tests"]["B1"], 1),
        "P-B2": score_directional(B["tests"]["B2"], -1),
        "P-B3": score_bool(ksn == ks + 1 and Fraction(68, 100) <= Fraction(ks, 100)
                           and Fraction(ksn, 100) <= Fraction(74, 100)),
        "P-B4": score_directional(B["tests"]["B3"], -1),
        "P-B5": score_directional(B["tests"]["B4"], 1),
    }
    note("MINE", "predictions " + " ".join("%s=%s" % (k, scores[k]) for k in sorted(scores)))

    # ---- fast Kendall against the slow literal definitions ---------------
    rng = random.Random("check_002|fast-vs-slow")
    bad = 0
    for _case in range(200):
        n = rng.randrange(2, 40)
        xs = [rng.randrange(0, 8) for _ in range(n)]
        ys = [rng.randrange(0, 8) for _ in range(n)]
        perm = list(range(n))
        rng.shuffle(perm)
        kst = KendallStruct(dense_ranks(xs), dense_ranks(ys))
        if kst.s() != kendall_slow(xs, ys):
            bad += 1
        if kst.s(perm) != kendall_slow(xs, [ys[perm[i]] for i in range(n)]):
            bad += 1
    check("fast Kendall S equals O(n^2) S on 200 tied random cases (plain and permuted)",
          bad == 0, "mismatches=%d" % bad)
    s1 = s_exponent_slow(sb, sm, 2, 3)
    s2 = s_exponent_slow(sb, sm, 3, 4)
    check("B1, B2: plan's literal pairwise formula on unscaled rationals, full SEALED half",
          s1 == B["tests"]["B1"]["S"] and s2 == B["tests"]["B2"]["S"],
          "slow S(2/3)=%d S(3/4)=%d" % (s1, s2))
    b3 = B["b3_recs"]
    s3 = kendall_slow(
        [rec["Adult weight (g)"] for rec in b3],
        [rec["Metabolic rate (W)"] / rec["Body mass (g)"] * rec["Maximum longevity (yrs)"]
         for rec in b3])
    check("B3: O(n^2) S on raw rationals, full SEALED subset", s3 == B["tests"]["B3"]["S"],
          "slow S=%d" % s3)
    sub = list(range(0, len(sealed), 3))
    sub_b = [sb[i] for i in sub]
    sub_m = [sm[i] for i in sub]
    kb = B["sealed_bracket"][0]
    slow_lo = s_exponent_slow(sub_b, sub_m, kb, 100)
    slow_hi = s_exponent_slow(sub_b, sub_m, kb + 1, 100)
    cache = {}
    check("bracket exponents: literal formula with q=100 on every third SEALED species",
          slow_lo == s_hundredth(sub_b, sub_m, kb, cache)
          and slow_hi == s_hundredth(sub_b, sub_m, kb + 1, cache),
          "n=%d slow S(%d/100)=%d S(%d/100)=%d" % (len(sub), kb, slow_lo, kb + 1, slow_hi))
    bstar = B["bstar"]
    sub_bq = [b ** bstar.denominator for b in sub_b]
    sub_mp = [m ** bstar.numerator for m in sub_m]
    sub_d = [B["b4_dist"][i] for i in sub]
    slow4 = 0
    for i in range(len(sub)):
        for j in range(i + 1, len(sub)):
            slow4 += sign(sub_d[i] - sub_d[j]) * sign(sub_bq[i] * sub_mp[j] - sub_bq[j] * sub_mp[i])
    fast4 = kendall_fast(dense_ranks(sub_d),
                         [B["tests"]["B4"]["y"][i] for i in sub])
    check("B4: literal residual comparison at b* on every third SEALED species",
          slow4 == fast4, "n=%d slow S=%d fast S=%d" % (len(sub), slow4, fast4))
    scaled = s_exponent([b * Fraction(7, 3) for b in sb], [m * 1000 for m in sm], 3, 4)
    check("S unchanged by a change of units (B x 7/3, M x 1000)",
          scaled == B["tests"]["B2"]["S"], "S(3/4)=%d" % scaled)

    # ---- receipt: deterministic comparisons ------------------------------
    receipt, _text = load_json(RECEIPT)
    payload = dig(receipt, "payload")
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    check("receipt payload_sha256 equals sha256 of its sorted compact JSON payload",
          hashlib.sha256(canon).hexdigest() == dig(receipt, "payload_sha256"),
          "the canonical form is this script's guess; it reproduces the stored hash")
    mine = {"A": A, "B": B, "sha": sha, "plan_sha": plan_sha, "scores": scores,
            "anage_rows": len(anage), "panth_rows": len(panth)}
    results = receipt_checks(mine, payload)
    for name, ok, detail in results:
        check("receipt: " + name, ok, detail)

    # ---- B4 tie rule (reading R8) ----------------------------------------
    n = len(sealed)
    groups = {}
    for i in range(n):
        groups.setdefault(sm[i], []).append(i)
    tied = [g for g in groups.values() if len(g) > 1]
    combos = 1
    for g in tied:
        for f in range(2, len(g) + 1):
            combos *= f
    receipt_b4 = dig(payload, "part_b", "tests", "B4", "S")
    y4 = B["tests"]["B4"]["y"]
    less = [sum(1 for v in sm if v < u) for u in sm]
    names = [rec["name"] for rec in sealed]

    def ordinal_s(keyfunc):
        order = sorted(range(n), key=keyfunc)
        rank = [0] * n
        for pos, i in enumerate(order):
            rank[i] = pos + 1
        return kendall_fast([abs(2 * rank[i] - (n + 1)) for i in range(n)], y4), \
            [abs(2 * rank[i] - (n + 1)) for i in range(n)]

    s_min_rank = kendall_fast([abs(2 * (less[i] + 1) - (n + 1)) for i in range(n)], y4)
    s_by_name, _d = ordinal_s(lambda i: (sm[i], names[i]))
    s_by_file, _d = ordinal_s(lambda i: (sm[i], i))
    note("READING", "R8 rank(M) with tied masses (%d SEALED species share a mass with another): "
         "mid-rank S=%d; lowest-rank S=%d; ordinal, ties in file order S=%d; "
         "ordinal, ties in binomial order S=%d; receipt S=%s"
         % (B["b4_mass_ties"], B["tests"]["B4"]["S"], s_min_rank, s_by_file, s_by_name,
            fr(receipt_b4)))
    my_b4 = B["tests"]["B4"]["S"]
    if my_b4 != receipt_b4:
        disagree("B4 S: plan does not fix the tie rule; mid-rank gives %d, receipt has %s"
                 % (my_b4, fr(receipt_b4)))
    else:
        note("INFO", "B4 S: mid-rank value %d equals the receipt" % my_b4)
    require(combos <= 4096, "B4: too many tie-breakings to enumerate (%d)" % combos)
    lo_s = hi_s = None
    min_abs = None
    min_abs_d = None
    n_receipt = 0
    for choice in itertools.product(*[list(itertools.permutations(g)) for g in tied]):
        rank = [less[i] + 1 for i in range(n)]
        for g in choice:
            for off, i in enumerate(g):
                rank[i] = less[i] + 1 + off
        d = [abs(2 * rank[i] - (n + 1)) for i in range(n)]
        s = kendall_fast(d, y4)
        if s == receipt_b4:
            n_receipt += 1
        if lo_s is None or s < lo_s:
            lo_s = s
        if hi_s is None or s > hi_s:
            hi_s = s
        if min_abs is None or abs(s) < min_abs:
            min_abs, min_abs_d = abs(s), d
    note("MINE", "B4 S over all %d ordinal tie-breakings of the tied masses: min=%d max=%d "
         "(mid-rank %d; %d of the %d tie-breakings give the receipt's %s)"
         % (combos, lo_s, hi_s, my_b4, n_receipt, combos, fr(receipt_b4)))
    # The rule below is not in the plan. The probe's author disclosed it after
    # this verifier's first report: ordinal ranks 1..n, ties broken by
    # binomial name order. It was relayed in words; no probe code was read.
    check("B4 (a) receipt S equals S under the disclosed rule (ordinal, ties by binomial name)",
          s_by_name == receipt_b4,
          "disclosed-rule S=%d receipt=%s; the rule is not stated in the plan"
          % (s_by_name, fr(receipt_b4)))
    check("B4 (b) receipt S lies inside [min, max] over all tie-breakings",
          lo_s <= receipt_b4 <= hi_s,
          "min=%d receipt=%s max=%d" % (lo_s, fr(receipt_b4), hi_s))
    s_lo, c_lo, p_lo = perm_test(min_abs_d, y4, SEED_PREFIX + "B4")
    require(abs(s_lo) == min_abs, "B4: smallest-|S| bookkeeping")
    receipt_b4_rej = dig(payload, "part_b", "tests", "B4", "rejects")
    check("B4 (c) decision at 1/80 is the same at the smallest |S| over all tie-breakings",
          (p_lo <= LEVEL) == receipt_b4_rej and (p_lo <= LEVEL) == B["tests"]["B4"]["reject"]
          and sign(s_lo) == sign(my_b4) and sign(s_lo) == sign(receipt_b4),
          "smallest |S|: S=%d count=%d p=%s %s; receipt %s; mid-rank %s"
          % (s_lo, c_lo, fr(p_lo), "rejects" if p_lo <= LEVEL else "does not reject",
             "rejects" if receipt_b4_rej else "does not reject",
             "rejects" if B["tests"]["B4"]["reject"] else "does not reject"))

    # ---- 4. permutation p-values -----------------------------------------
    rt = dig(payload, "part_b", "tests")
    all_exact = True
    for tid in ("B1", "B2", "B3", "B4"):
        t = B["tests"][tid]
        p_r = rq(dig(rt, tid, "p_value"))
        c_r = p_r * 2000 - 1
        require(c_r.denominator == 1 and 0 <= c_r <= 1999, "receipt p-value is not (1+c)/2000")
        exact = (t["p"] == p_r)
        all_exact = all_exact and exact
        check("receipt: %s decision at 1/80" % tid, t["reject"] == dig(rt, tid, "rejects")
              and (p_r <= LEVEL) == dig(rt, tid, "rejects"),
              "mine %s, receipt %s" % ("rejects" if t["reject"] else "does not reject",
                                       "rejects" if dig(rt, tid, "rejects") else "does not reject"))
        check("receipt: %s permutation p-value (exact, else within Monte Carlo noise)" % tid,
              exact or noise_ok(t["count"], c_r.numerator),
              "mine=%s receipt=%s %s" % (fr(t["p"]), fr(p_r),
                                         "EXACT" if exact else "not exact; counts %d vs %d"
                                         % (t["count"], c_r.numerator)))
    note("FINDING", "the plan gives the seed string, m and the p-value formula but not the "
         "species order, which variable is shuffled, or whether shuffles are cumulative. "
         "Reading R10 (file order, one in-place cumulative shuffle per permutation, residual "
         "side re-assigned, ids B1..B4) %s the receipt's four p-values."
         % ("reproduces exactly" if all_exact else "does NOT reproduce exactly"))

    # sensitivity of the one borderline test to the unstated procedure
    t1 = B["tests"]["B1"]

    def variant(order, mode, swap):
        xs = [t1["x"][i] for i in order]
        ys = [t1["y"][i] for i in order]
        if swap:
            xs, ys = ys, xs
        kst = KendallStruct(xs, ys)
        a_obs = abs(kst.s())
        vr = random.Random(SEED_PREFIX + "B1")
        perm = list(range(kst.n))
        count = 0
        for _ in range(1999):
            if mode == "fresh":
                perm = list(range(kst.n))
            vr.shuffle(perm)
            if abs(kst.s(perm)) >= a_obs:
                count += 1
        return count

    file_order = list(range(n))
    name_order = sorted(range(n), key=lambda i: names[i])
    mass_order = sorted(range(n), key=lambda i: (sm[i], i))
    variants = [
        ("file order, cumulative, residual side (R10)", variant(file_order, "cum", False)),
        ("file order, fresh identity before each shuffle", variant(file_order, "fresh", False)),
        ("file order, cumulative, mass side shuffled", variant(file_order, "cum", True)),
        ("binomial order, cumulative", variant(name_order, "cum", False)),
        ("binomial order, fresh", variant(name_order, "fresh", False)),
        ("mass order, cumulative", variant(mass_order, "cum", False)),
        ("mass order, fresh", variant(mass_order, "fresh", False)),
    ]
    flips = []
    for label, count in variants:
        pv = Fraction(1 + count, 2000)
        rej = pv <= LEVEL
        if rej != t1["reject"]:
            flips.append(label)
        note("INFO", "B1 same seed, procedure '%s': count=%d p=%s %s%s"
             % (label, count, fr(pv), "rejects" if rej else "does not reject",
                " (p equals 1/80 exactly: '<=' or '<' decides)" if pv == LEVEL else ""))
    v_counts = [count for _label, count in variants]
    note("INFO", "B1 decision depends on the unpinned permutation procedure: across %d "
         "plan-compatible procedures with the plan's seed the count of |S_perm| >= |S_obs| "
         "ranges %d..%d of 1999 (p %s..%s; the 1/80 line is count 24); %d of the %d give the "
         "opposite decision%s. The plan also does not say whether 'judged at 1/80' means "
         "p <= 1/80 (used here) or p < 1/80."
         % (len(variants), min(v_counts), max(v_counts),
            fr(Fraction(1 + min(v_counts), 2000)), fr(Fraction(1 + max(v_counts), 2000)),
            len(flips), len(variants), (" (" + "; ".join(flips) + ")") if flips else ""))
    big_n = 100000
    kst = KendallStruct(t1["x"], t1["y"])
    a_obs = abs(kst.s())
    vr = random.Random("check_002|large-m|B1")
    perm = list(range(kst.n))
    big_c = 0
    for _ in range(big_n):
        vr.shuffle(perm)
        if abs(kst.s(perm)) >= a_obs:
            big_c += 1
    d = Fraction(big_c) - Fraction(big_n, 80)
    var0 = Fraction(big_n * 79, 6400)
    check("B1 decision is not a Monte Carlo accident (%d extra permutations, own seed)" % big_n,
          (d > 0 and d * d > 16 * var0) == (not t1["reject"])
          and (d < 0 and d * d > 16 * var0) == t1["reject"],
          "count=%d of %d (1/80 would be %s); p-hat=%s; more than 4 sd from 1/80: %s"
          % (big_c, big_n, fr(Fraction(big_n, 80)), fr(Fraction(1 + big_c, 1 + big_n)),
             "yes" if d * d > 16 * var0 else "no"))

    # ---- 5. must-fail controls -------------------------------------------
    # (a) destroy the mass-rate relation
    xr = dense_ranks(sm)
    s0, c0, p0 = perm_test(xr, dense_ranks(sb), "check_002|mustfail-a|perm")
    vr = random.Random("check_002|mustfail-a|shuffle")
    idx = list(range(n))
    vr.shuffle(idx)
    shb = [sb[idx[i]] for i in range(n)]
    s0s, c0s, p0s = perm_test(xr, dense_ranks(shb), "check_002|mustfail-a|perm")
    mustfail("(a1) rates shuffled against masses: the rate-mass test S(0) stops rejecting",
             p0 <= LEVEL and p0s > LEVEL,
             "real SEALED S(0)=%d p=%s; shuffled S(0)=%d p=%s" % (s0, fr(p0), s0s, fr(p0s)))
    kshuf = bracket(shb, sm)
    mustfail("(a1) rates shuffled against masses: bracket leaves [0.68, 0.74]",
             not (68 <= kshuf[0] and kshuf[1] <= 74),
             "shuffled bracket %d/100 .. %d/100" % (kshuf[0], kshuf[1]))
    y34s = residual_ranks(shb, sm, 3, 4)
    s34, c34, p34 = perm_test(xr, y34s, SEED_PREFIX + "B2")
    note("INFO", "(a) read literally ('B2 no longer rejects after shuffling rates') is not what "
         "a sound instrument does: shuffled rates have exponent near 0, so 'exponent is 3/4' is "
         "false and B2 still rejects: S(3/4)=%d p=%s. The controls (a1) and (a2) are the two "
         "sound versions." % (s34, fr(p34)))
    y34 = B["tests"]["B2"]["y"]
    vr = random.Random("check_002|mustfail-a2|shuffle")
    idx = list(range(n))
    vr.shuffle(idx)
    s2s, c2s, p2s = perm_test(xr, [y34[idx[i]] for i in range(n)], SEED_PREFIX + "B2")
    mustfail("(a2) residuals at 3/4 shuffled against masses (B2 null made true): B2 stops rejecting",
             B["tests"]["B2"]["reject"] and p2s > LEVEL,
             "real S=%d p=%s; shuffled S=%d p=%s"
             % (B["tests"]["B2"]["S"], fr(B["tests"]["B2"]["p"]), s2s, fr(p2s)))

    # (b) a planted factor of 1000 in one table
    quiet = []
    for rec in sorted(anage, key=lambda r: r["name"]):
        if rec["name"] in panth and rec["Adult weight (g)"] is not None:
            p = panth[rec["name"]]["5-1_AdultBodyMass_g"]
            if p is not None and p > 0 and rec["Adult weight (g)"] > 0:
                r = rec["Adult weight (g)"] / p
                if Fraction(99, 100) <= r <= Fraction(101, 100):
                    quiet.append(rec["name"])
    require(len(quiet) >= 10, "control (b): fewer than 10 agreeing mass pairs")
    pick_p, pick_a = quiet[:5], quiet[5:10]
    panth2 = dict(panth)
    for name in pick_p:
        panth2[name] = dict(panth[name])
        panth2[name]["5-1_AdultBodyMass_g"] = panth[name]["5-1_AdultBodyMass_g"] * 1000
    A2 = part_a(anage, panth2)
    hit2 = set(nm for nm, r, f10, fu, a, p in A2["flagged"]["mass"] if f10 and fu)
    mustfail("(b) five PanTHERIA masses x1000: 10x and unit-shaped flags fire on exactly those",
             A2["traits"]["mass"]["n10x"] == A["traits"]["mass"]["n10x"] + 5
             and A2["traits"]["mass"]["n_unit"] == A["traits"]["mass"]["n_unit"] + 5
             and all(nm in hit2 for nm in pick_p) and A2["A2"] and not A["A2"],
             "10x %d -> %d, unit-shaped %d -> %d, A2 %s -> %s"
             % (A["traits"]["mass"]["n10x"], A2["traits"]["mass"]["n10x"],
                A["traits"]["mass"]["n_unit"], A2["traits"]["mass"]["n_unit"],
                score_bool(A["A2"]), score_bool(A2["A2"])))
    pick_set = set(pick_a)
    anage3 = []
    for rec in anage:
        if rec["name"] in pick_set:
            rec = dict(rec)
            rec["Adult weight (g)"] = rec["Adult weight (g)"] * 1000
        anage3.append(rec)
    A3 = part_a(anage3, panth)
    hit3 = set(nm for nm, r, f10, fu, a, p in A3["flagged"]["mass"] if f10 and fu)
    mustfail("(b) five AnAge masses x1000: 10x and unit-shaped flags fire on exactly those",
             A3["traits"]["mass"]["n10x"] == A["traits"]["mass"]["n10x"] + 5
             and A3["traits"]["mass"]["n_unit"] == A["traits"]["mass"]["n_unit"] + 5
             and all(nm in hit3 for nm in pick_a),
             "10x %d -> %d, unit-shaped %d -> %d"
             % (A["traits"]["mass"]["n10x"], A3["traits"]["mass"]["n10x"],
                A["traits"]["mass"]["n_unit"], A3["traits"]["mass"]["n_unit"]))

    # (c) an exact power law B = M^(3/4): M = t^4, B = t^3
    ts = list(range(1, 41))
    cm = [Fraction(t ** 4) for t in ts]
    cb = [Fraction(t ** 3) for t in ts]
    pairs_c = len(ts) * (len(ts) - 1) // 2
    c_fast = s_exponent(cb, cm, 3, 4)
    c_slow = s_exponent_slow(cb, cm, 3, 4)
    c_br = bracket(cb, cm)
    c_s, c_cnt, c_p = perm_test(dense_ranks(cm), residual_ranks(cb, cm, 3, 4),
                                SEED_PREFIX + "B2")
    mustfail("(c) exact B = M^(3/4): S(3/4) is exactly 0, bracket closes on 0.75, B2 silent",
             c_fast == 0 and c_slow == 0 and c_br[0] == 74 and c_br[1] == 76
             and c_br[2] == pairs_c and c_br[3] == -pairs_c and c_p == 1,
             "S(3/4)=%d (slow %d); S(74/100)=%d, S(76/100)=%d; sign changes between %d/100 and "
             "%d/100; p=%s" % (c_fast, c_slow, c_br[2], c_br[3], c_br[0], c_br[1], fr(c_p)))
    mustfail("(c) exact B = M^(3/4): the 2/3 test fires with S > 0 (exponent above 2/3)",
             s_exponent(cb, cm, 2, 3) == pairs_c
             and perm_test(dense_ranks(cm), residual_ranks(cb, cm, 2, 3),
                           SEED_PREFIX + "B1")[2] == Fraction(1, 2000),
             "S(2/3)=%d = all %d pairs" % (s_exponent(cb, cm, 2, 3), pairs_c))
    # planted exponent 141/200 lands in the bracket 70/100..71/100
    ts2 = list(range(2, 14))
    pm = [Fraction(t ** 200) for t in ts2]
    pbv = [Fraction(t ** 141) for t in ts2]
    p_br = bracket(pbv, pm)
    check("planted exact exponent 141/200 is bracketed by 70/100 and 71/100",
          p_br[0] == 70 and p_br[1] == 71, "bracket %d/100 .. %d/100" % (p_br[0], p_br[1]))
    # curvature control for the B4 instrument: residual = 1 + (t - 21)^2
    ts3 = list(range(1, 42))
    qm = [Fraction(t ** 4) for t in ts3]
    qb_flat = [Fraction(t ** 3) for t in ts3]
    qb_bent = [Fraction(t ** 3 * (1 + (t - 21) ** 2)) for t in ts3]
    n3 = len(ts3)
    qd = [abs(2 * (i + 1) - (n3 + 1)) for i in range(n3)]
    s_flat, _c, p_flat = perm_test(qd, residual_ranks(qb_flat, qm, 3, 4), SEED_PREFIX + "B4")
    s_bent, _c, p_bent = perm_test(qd, residual_ranks(qb_bent, qm, 3, 4), SEED_PREFIX + "B4")
    mustfail("(d) B4 instrument: silent on a straight power law, fires on planted curvature",
             s_flat == 0 and p_flat == 1 and s_bent > 0 and p_bent == Fraction(1, 2000),
             "flat S=%d p=%s; bent S=%d p=%s" % (s_flat, fr(p_flat), s_bent, fr(p_bent)))
    # (e) the comparison with the receipt is itself able to fail
    forged = json.loads(_text, parse_float=Fraction)
    fp = forged["payload"]
    fp["part_b"]["tests"]["B2"]["S"] += 1
    fp["part_a"]["traits"]["mass"]["flag_2x"] += 1
    fp["part_b"]["sealed"]["bracket"]["lower"] = "17/25"
    fp["part_a"]["flagged_rows"] = fp["part_a"]["flagged_rows"][1:]
    base_bad = set(nm for nm, ok, _d in results if not ok)
    forged_bad = set(nm for nm, ok, _d in receipt_checks(mine, fp) if not ok)
    want = set(["B2 S (SEALED)", "A mass 2x count", "B SEALED bracket lower",
                "A flagged rows (10x or unit-shaped): species, trait, values, ratio"])
    mustfail("(e) four planted edits in a copy of the receipt are each reported",
             forged_bad - base_bad == want,
             "new mismatches: " + "; ".join(sorted(forged_bad - base_bad)))
    # (f) the split rule depends on its salt
    other = [hashlib.sha256(("bi0-living-systems-2026-13|" + rec["hash_name"]).encode("utf-8"))
             .digest()[-1] % 2 == 1 for rec in B["pop"]]
    this = [is_sealed(rec["hash_name"]) for rec in B["pop"]]
    moved = sum(1 for i in range(len(this)) if this[i] != other[i])
    mustfail("(f) a different salt gives a different split", moved > 0,
             "%d of %d species change half" % (moved, len(this)))

    print("ELAPSED ms=%d" % ((time.monotonic_ns() - t0) // 1000000))


if __name__ == "__main__":
    try:
        main()
    except CheckError as exc:
        print("FAIL internal requirement :: " + str(exc))
        print("RESULT FAIL (stopped early)")
        sys.exit(2)
    nd = len(DISAGREES)
    dtext = "%d documented disagreement%s" % (nd, "" if nd == 1 else "s")
    if FAILS:
        print("RESULT FAIL (%d of %d checks failed; %s)" % (len(FAILS), NCHECK[0], dtext))
        for name in FAILS:
            print("  failed: " + name)
        sys.exit(2)
    if nd:
        print("RESULT PASS with %s (%d checks)" % (dtext, NCHECK[0]))
    else:
        print("RESULT PASS (%d checks)" % NCHECK[0])
    sys.exit(0)
