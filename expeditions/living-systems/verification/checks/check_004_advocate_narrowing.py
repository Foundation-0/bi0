#!/usr/bin/env python3
"""check_004: second-pass "advocate" verifier for two narrowing findings.

Written by an AI agent. Not reviewed by a person.

Two findings of the genetic-code study narrow or dismiss an attractive
claim.  This file rebuilds the evidence for each from the data file and
the plain-language definitions only, argues the strongest case FOR the
attractive claim, and prints a ruling.

  Finding 1  "Natural codon reassignments look more robust than chance at
             layer 0 but not at layer 1."
  Finding 2  "Rumer's exchange is not unusual."

Independence: this file does not import, open or read any .py file under
probes/, nor check_001.  The two JSON receipts under probes/biology/ are
read as data, after this script's own numbers exist, for comparison only.

House rules followed here:
  * Python 3 standard library only.
  * Every quantity is an int or a fractions.Fraction.  No float anywhere;
    decimal renderings are produced with integer division and are marked
    as rounded down.
  * No bare assert: require(cond, msg) raises in every interpreter mode.
  * The data file is parsed as untrusted bytes.  Run as
        python3 -I -B <this file>
    (also identical under -O and under -W error).
  * One line per check, PASS or FAIL.  Exit status 2 on any FAIL.
  * Lines that start with EXPLORE are explorations made while arguing for
    the attractive claim.  They are not confirmatory; the number of
    explorations tried is printed.

Readings used where the definitions leave a choice (each is printed on a
line that starts with READING).
"""

import hashlib
import itertools
import json
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
GC_PATH = os.path.join(ROOT, "data", "gc.prt")
GC_SHA256 = "2aecbdd09ecc5e0d233c105090a593737298ef93d88f6bc0c1bef26df6051a04"
RECEIPT_CODE = os.path.join(ROOT, "probes", "biology", "genetic_code_receipt.json")
RECEIPT_RUMER = os.path.join(ROOT, "probes", "biology", "rumer_null_receipt.json")

BASES = "TCAG"
PR = {"A": 70, "R": 91, "N": 100, "D": 130, "C": 48, "Q": 86, "E": 125,
      "G": 79, "H": 84, "I": 49, "L": 49, "K": 101, "M": 53, "F": 50,
      "P": 66, "S": 75, "T": 66, "W": 52, "Y": 54, "V": 56}
AMINO = sorted(PR)
ALPHA = Fraction(1, 20)

FAILS = []
NCHECK = [0]
NEXPLORE = [0]


class CheckError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckError(msg)


def check(name, cond, detail=""):
    NCHECK[0] += 1
    if cond:
        print("PASS " + name + ((" :: " + detail) if detail else ""))
    else:
        FAILS.append(name)
        print("FAIL " + name + ((" :: " + detail) if detail else ""))


def explore(label, text):
    print("EXPLORE %s :: %s" % (label, text))


def fs(x):
    """Exact text of an int or Fraction."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def dec(x, places=4):
    """Decimal rendering of a non-negative Fraction, rounded DOWN (truncated),
    using integer arithmetic only.  Every '~' figure printed is truncated."""
    x = Fraction(x)
    require(x >= 0, "dec() takes non-negative values")
    scaled = (x.numerator * 10 ** places) // x.denominator
    whole, frac = divmod(scaled, 10 ** places)
    return "%d.%s" % (whole, str(frac).rjust(places, "0"))


def fd(x, places=4):
    """Exact value followed by its rounded-down decimal.

    Fractions whose exact text is longer than 60 characters are shown as
    the decimal only; they stay exact inside the program."""
    text = fs(x)
    if len(text) > 60:
        return "~%s (exact fraction of %d characters not printed)" % (dec(x, places), len(text))
    return "%s (~%s)" % (text, dec(x, places))


# ---------------------------------------------------------------------------
# Part 0: the data file
# ---------------------------------------------------------------------------

def load_tables():
    with open(GC_PATH, "rb") as fh:
        raw = fh.read()
    digest = hashlib.sha256(raw).hexdigest()
    check("0.1 data file SHA-256 matches", digest == GC_SHA256, digest)
    text = raw.decode("ascii", "strict")
    tables = {}
    current = None
    for line in text.split("\n"):
        s = line.strip()
        if s.startswith("--"):
            continue
        m = re.match(r"^id\s+(\d+)\s*,?$", s)
        if m:
            current = int(m.group(1))
            require(current not in tables, "duplicate table id %d" % current)
            continue
        m = re.match(r'^ncbieaa\s+"([A-Z*]+)"\s*,?$', s)
        if m:
            require(current is not None, "ncbieaa line before any id line")
            aa = m.group(1)
            require(len(aa) == 64, "table %d: ncbieaa is not 64 letters" % current)
            require(all(ch == "*" or ch in PR for ch in aa),
                    "table %d: unexpected letter in ncbieaa" % current)
            tables[current] = aa
            current = None
    check("0.2 27 tables parsed, table 1 present", len(tables) == 27 and 1 in tables,
          "ids " + " ".join(str(k) for k in sorted(tables)))
    return tables


def codon(i):
    return BASES[i // 16] + BASES[(i // 4) % 4] + BASES[i % 4]


def neighbours_of(i):
    digits = [i // 16, (i // 4) % 4, i % 4]
    out = []
    for pos in range(3):
        for b in range(4):
            if b != digits[pos]:
                d = list(digits)
                d[pos] = b
                out.append(16 * d[0] + 4 * d[1] + d[2])
    return out


NEIGH = [neighbours_of(i) for i in range(64)]


def cost(code):
    """Mean over ordered one-base-apart sense pairs of the squared PR gap."""
    total = 0
    n = 0
    for i in range(64):
        a = code[i]
        if a == "*":
            continue
        pa = PR[a]
        for j in NEIGH[i]:
            b = code[j]
            if b == "*":
                continue
            d = pa - PR[b]
            total += d * d
            n += 1
    require(n > 0, "a code with no sense pair")
    return Fraction(total, n)


# ---------------------------------------------------------------------------
# Part 1: reassignment units and the rank-sum test
# ---------------------------------------------------------------------------

def build_units(tables, per_codon=False):
    std = tables[1]
    records = {}
    for tid in sorted(tables):
        if tid == 1:
            continue
        for i in range(64):
            if tables[tid][i] != std[i]:
                records.setdefault((i, tables[tid][i]), set()).add(tid)
    groups = {}
    for (i, new), tset in records.items():
        key = (i // 4, std[i], new, frozenset(tset))
        if per_codon:
            key = key + (i,)
        groups.setdefault(key, []).append(i)
    units = []
    for key in groups:
        units.append({"box": key[0], "std": key[1], "new": key[2],
                      "tables": tuple(sorted(key[3])),
                      "codons": tuple(sorted(groups[key]))})
    units.sort(key=lambda u: (u["codons"], u["new"], u["tables"]))
    return units, len(records)


def unit_name(u):
    return "%s:%s>%s" % ("+".join(codon(i) for i in u["codons"]), u["std"], u["new"])


def pool_layer0(std, u):
    return [a for a in AMINO if a != u["std"]]


def pool_within(std, u, steps):
    inside = set(u["codons"])
    seen = set(u["codons"])
    frontier = set(u["codons"])
    for _ in range(steps):
        nxt = set()
        for i in frontier:
            for j in NEIGH[i]:
                if j not in seen:
                    nxt.add(j)
        seen |= nxt
        frontier = nxt
    found = set()
    for j in seen:
        if j in inside:
            continue
        a = std[j]
        if a != "*" and a != u["std"]:
            found.add(a)
    return sorted(found)


def pool_layer1(std, u):
    return pool_within(std, u, 1)


def pool_two_steps(std, u):
    return pool_within(std, u, 2)


COST_CACHE = {}


def alt_cost(std, u, a):
    key = (u["codons"], a)
    if key not in COST_CACHE:
        code = list(std)
        for i in u["codons"]:
            code[i] = a
        COST_CACHE[key] = cost(code)
    return COST_CACHE[key]


def scores_in_pool(std, u, pool, half_ties=False):
    """score(a) = number of pool members strictly cheaper than a.

    With half_ties the value returned is DOUBLED: 2*(strictly cheaper) +
    (other members with exactly the same cost)."""
    costs = dict((a, alt_cost(std, u, a)) for a in pool)
    out = {}
    for a in pool:
        lower = sum(1 for b in pool if costs[b] < costs[a])
        if half_ties:
            ties = sum(1 for b in pool if b != a and costs[b] == costs[a])
            out[a] = 2 * lower + ties
        else:
            out[a] = lower
    return out


def convolve(dists):
    total = {0: Fraction(1)}
    for d in dists:
        nxt = {}
        for s0, p0 in total.items():
            for s1, p1 in d.items():
                nxt[s0 + s1] = nxt.get(s0 + s1, 0) + p0 * p1
        total = nxt
    return total


def cdf_at(dist, s):
    return sum((p for k, p in dist.items() if k <= s), Fraction(0))


def uniform_dist(score_map):
    n = len(score_map)
    d = {}
    for a in score_map:
        d[score_map[a]] = d.get(score_map[a], 0) + Fraction(1, n)
    return d


def weighted_dist(score_map, weight):
    w = dict((a, Fraction(weight(score_map[a], len(score_map)))) for a in score_map)
    tot = sum(w.values(), Fraction(0))
    require(tot > 0, "alternative with zero total weight")
    d = {}
    for a in score_map:
        if w[a] != 0:
            d[score_map[a]] = d.get(score_map[a], 0) + w[a] / tot
    return d


def rank_test(std, units, pool_fn, half_ties=False, score_pool_fn=None):
    """Exact rank-sum test.  Returns a dict of everything needed later.

    score_pool_fn (exploration only): take the scores from a wider pool but
    draw the null target from pool_fn's pool."""
    used = []
    for u in units:
        pool = pool_fn(std, u)
        if u["new"] not in pool or len(pool) < 2:
            continue
        if score_pool_fn is None:
            sc = scores_in_pool(std, u, pool, half_ties)
        else:
            wide = scores_in_pool(std, u, score_pool_fn(std, u), half_ties)
            sc = dict((a, wide[a]) for a in pool)
        used.append((u, pool, sc))
    observed = sum(sc[u["new"]] for (u, pool, sc) in used)
    null = convolve([uniform_dist(sc) for (u, pool, sc) in used])
    require(sum(null.values(), Fraction(0)) == 1, "null distribution does not sum to 1")
    mean = sum((k * p for k, p in null.items()), Fraction(0))
    scale = 2 if half_ties else 1
    return {"used": used, "n": len(used),
            "observed": Fraction(observed, scale),
            "observed_raw": observed,
            "mean": mean / scale,
            "p": cdf_at(null, observed),
            "null": null, "scale": scale}


def critical_sum(null, alpha):
    """Largest attainable sum s with P(null <= s) <= alpha, or None."""
    best = None
    for s in sorted(null):
        if cdf_at(null, s) <= alpha:
            best = s
        else:
            break
    return best


ALTERNATIVES = [
    ("A0 always the cheapest (uniform over score 0)",
     lambda s, n: 1 if s == 0 else 0),
    ("A1 always one of the best two (uniform over score <= 1)",
     lambda s, n: 1 if s <= 1 else 0),
    ("A2 weight halves with every cheaper rival (2^-score)",
     lambda s, n: Fraction(1, 2 ** s)),
    ("A3 linear preference (weight = pool size - score)",
     lambda s, n: n - s),
]


def power_of(res, weight):
    """(critical sum, P_alt(p <= 1/20), P_alt(sum >= observed))."""
    crit = critical_sum(res["null"], ALPHA)
    alt = convolve([weighted_dist(sc, weight) for (u, pool, sc) in res["used"]])
    upper = sum((p for k, p in alt.items() if k >= res["observed_raw"]), Fraction(0))
    if crit is None:
        return None, Fraction(0), upper
    return crit, cdf_at(alt, crit), upper


GRID = [Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(4, 5),
        Fraction(5, 6), Fraction(7, 8), Fraction(9, 10), Fraction(19, 20)]


def global_preference(std, res, r):
    """Alternative G(r): every amino acid a carries weight r^(layer-0 score
    of a for this unit); the target is drawn with those weights from the
    pool of the test in `res`.  Returns the distribution of the test's sum."""
    dists = []
    for (u, pool, sc) in res["used"]:
        s0 = scores_in_pool(std, u, pool_layer0(std, u))
        w = dict((a, r ** s0[a]) for a in pool)
        tot = sum(w.values(), Fraction(0))
        d = {}
        for a in pool:
            d[sc[a]] = d.get(sc[a], 0) + w[a] / tot
        dists.append(d)
    return convolve(dists)


def describe(res):
    return "n=%d observed=%s null mean=%s p=%s (~%s)" % (
        res["n"], fs(res["observed"]), fs(res["mean"]), fs(res["p"]), dec(res["p"], 5))


def finding_one(tables):
    std = tables[1]
    print("READING R1 a unit is keyed by (box, standard meaning, new meaning, exact table set)")
    print("READING R2 layer-1 pool: standard meanings of codons one base change away from "
          "any codon of the unit, minus the unit's codons, stop and the unit's own meaning")
    print("READING R3 score = number of pool members with strictly lower cost; "
          "tied members do not count against each other")

    std_cost = cost(std)
    check("1.01 standard code cost is a positive exact fraction", std_cost > 0,
          "cost(table 1) = " + fd(std_cost, 3))

    units_all, nrecords = build_units(tables)
    ranked = [u for u in units_all if u["new"] != "*"]
    sense = [u for u in ranked if u["std"] != "*"]
    stop = [u for u in ranked if u["std"] == "*"]
    to_stop = [u for u in units_all if u["new"] == "*"]
    check("1.02 19 ranked units (new meaning is an amino acid)", len(ranked) == 19,
          "%d (codon,new) records, %d units, %d with new meaning stop (not ranked)"
          % (nrecords, len(units_all), len(to_stop)))
    check("1.03 9 sense units and 10 stop units", len(sense) == 9 and len(stop) == 10,
          "sense %d, stop %d" % (len(sense), len(stop)))
    for u in ranked:
        p1 = pool_layer1(std, u)
        s0 = scores_in_pool(std, u, pool_layer0(std, u))
        if u["new"] in p1 and len(p1) >= 2:
            s1 = scores_in_pool(std, u, p1)
            l1 = "layer1 pool {%s} score %d of %d" % ("".join(p1), s1[u["new"]], len(p1))
        else:
            l1 = "layer1 pool {%s} target NOT in pool -> unit dropped" % "".join(p1)
        print("UNIT %-14s tables %-22s layer0 score %2d of %d; %s" % (
            unit_name(u), ",".join(str(t) for t in u["tables"]),
            s0[u["new"]], len(s0), l1))

    # ---- (a) reproduce every number -------------------------------------
    expect = {
        ("L0", "all"): (19, 136, Fraction(65859, 380),
                        Fraction(223050871552552574125393, 3304322025256960000000000)),
        ("L0", "sense"): (9, 38, Fraction(1525, 19), Fraction(1572603596, 322687697779)),
        ("L0", "stop"): (10, 98, None, Fraction(630728248961, 1024000000000)),
        ("L1", "all"): (16, 38, Fraction(85, 2), Fraction(576235933411, 1976051427840)),
        ("L1", "sense"): (6, 11, Fraction(15), Fraction(4699, 22680)),
        ("L1", "stop"): (10, 27, Fraction(55, 2), Fraction(1, 2)),
    }
    subsets = (("all", ranked), ("sense", sense), ("stop", stop))
    res = {}
    k = 4
    for layer, pool_fn in (("L0", pool_layer0), ("L1", pool_layer1)):
        for name, us in subsets:
            r = rank_test(std, us, pool_fn)
            res[(layer, name)] = r
            en, eo, em, ep = expect[(layer, name)]
            ok = (r["n"] == en and r["observed"] == eo and r["p"] == ep
                  and (em is None or r["mean"] == em))
            check("1.%02d %s %s units reproduce the stated n, observed, null mean, p"
                  % (k, layer, name), ok,
                  describe(r) + ("" if ok else " ; STATED n=%d observed=%d mean=%s p=%s"
                                 % (en, eo, "-" if em is None else fs(em), fs(ep))))
            k += 1
    check("1.10 layer 0 clears 1/20 for the sense units only (not all 19, not the stop units)",
          res[("L0", "all")]["p"] > ALPHA and res[("L0", "sense")]["p"] <= ALPHA
          and res[("L0", "stop")]["p"] > ALPHA,
          "all ~%s, sense ~%s, stop ~%s; NOTE the all-units layer-0 p is ABOVE 1/20: "
          "the layer-0 signal is carried by the 9 sense units alone"
          % (dec(res[("L0", "all")]["p"], 5), dec(res[("L0", "sense")]["p"], 5),
             dec(res[("L0", "stop")]["p"], 5)))
    check("1.11 layer 1 clears 1/20 for no subset",
          all(res[("L1", n)]["p"] > ALPHA for n in ("all", "sense", "stop")),
          "all ~%s, sense ~%s, stop ~%s" % tuple(
              dec(res[("L1", n)]["p"], 5) for n in ("all", "sense", "stop")))
    check("1.12 layer-1 direction: observed sum is below the null mean for all and sense",
          res[("L1", "all")]["observed"] < res[("L1", "all")]["mean"]
          and res[("L1", "sense")]["observed"] < res[("L1", "sense")]["mean"],
          "all %s vs %s; sense %s vs %s; stop %s vs %s" % (
              fs(res[("L1", "all")]["observed"]), fs(res[("L1", "all")]["mean"]),
              fs(res[("L1", "sense")]["observed"]), fs(res[("L1", "sense")]["mean"]),
              fs(res[("L1", "stop")]["observed"]), fs(res[("L1", "stop")]["mean"])))
    dropped = [u for u in ranked if u not in [x[0] for x in res[("L1", "all")]["used"]]]
    check("1.13 exactly three units leave at layer 1, all sense, target not a neighbour",
          len(dropped) == 3 and all(u["std"] != "*" for u in dropped)
          and all(u["new"] not in pool_layer1(std, u) for u in dropped),
          "; ".join(unit_name(u) for u in dropped))
    hit_dists = []
    for u in ranked:
        q = Fraction(len(pool_layer1(std, u)), len(pool_layer0(std, u)))
        hit_dists.append({1: q, 0: 1 - q})
    hit_dist = convolve(hit_dists)
    hits = sum(1 for u in ranked if u["new"] in pool_layer1(std, u))
    hit_mean = sum((k2 * p for k2, p in hit_dist.items()), Fraction(0))
    hit_tail = sum((p for k2, p in hit_dist.items() if k2 >= hits), Fraction(0))
    check("1.13b what survives: 16 of 19 targets are neighbours; uniform null expects "
          "463/76; exact tail 49123327952016423/12907507911160000000000",
          hits == 16 and hit_mean == Fraction(463, 76)
          and hit_tail == Fraction(49123327952016423, 12907507911160000000000),
          "hits %d, null mean %s, P(hits >= 16) = %s" % (hits, fs(hit_mean), fd(hit_tail, 8)))

    # ---- (b) power -------------------------------------------------------
    power_rows = {}
    refute_rows = {}
    for key in (("L1", "sense"), ("L1", "all"), ("L1", "stop"),
                ("L0", "sense"), ("L0", "all"), ("L0", "stop")):
        r = res[key]
        smin = min(r["null"])
        pmin = r["null"][smin]
        crit = critical_sum(r["null"], ALPHA)
        print("POWER %s %-5s smallest attainable sum %d with p = %s; largest sum with "
              "p <= 1/20: %s%s; observed %s" % (
                  key[0], key[1], smin, fd(pmin, 6),
                  "none" if crit is None else str(crit),
                  "" if crit is None else " (p = %s)" % fd(cdf_at(r["null"], crit), 5),
                  fs(r["observed"])))
        for label, weight in ALTERNATIVES:
            c, pw, upper = power_of(r, weight)
            power_rows[(key, label[:2])] = pw
            refute_rows[(key, label[:2])] = upper
            print("POWER %s %-5s under %s: P(p <= 1/20) = %s; P(sum >= observed) = %s" % (
                key[0], key[1], label, fd(pw, 4), fd(upper, 4)))
    r1s = res[("L1", "sense")]
    crit1s = critical_sum(r1s["null"], ALPHA)
    check("1.14 layer-1 sense test CAN reach 1/20 (its smallest attainable p is below 1/20)",
          crit1s is not None,
          "smallest p = %s; needs observed sum <= %s, saw %s (null mean %s)" % (
              fd(r1s["null"][min(r1s["null"])], 6), str(crit1s),
              fs(r1s["observed"]), fs(r1s["mean"])))
    check("1.15 layer-1 sense power is 1 if targets were always the cheapest neighbour",
          power_rows[(("L1", "sense"), "A0")] == 1,
          "so a maximal preference is excluded by this test only in the weak sense "
          "that it was not observed: observed %s is not the minimum %d" % (
              fs(r1s["observed"]), min(r1s["null"])))
    weak = power_rows[(("L1", "sense"), "A3")]
    mid = power_rows[(("L1", "sense"), "A2")]
    check("1.16 layer-1 sense power is below 1/2 under the linear-preference alternative A3",
          weak < Fraction(1, 2),
          "A3 power %s; A2 power %s; A1 power %s" % (
              fd(weak, 4), fd(mid, 4), fd(power_rows[(("L1", "sense"), "A1")], 4)))
    check("1.17 the same alternatives are detected more often by the layer-0 sense test",
          all(power_rows[(("L0", "sense"), a)] >= power_rows[(("L1", "sense"), a)]
              for a in ("A0", "A1", "A2", "A3")),
          "L0 sense power A1 %s, A2 %s, A3 %s (preference then acts on a 19-member pool)" % (
              dec(power_rows[(("L0", "sense"), "A1")], 4),
              dec(power_rows[(("L0", "sense"), "A2")], 4),
              dec(power_rows[(("L0", "sense"), "A3")], 4)))
    # per-unit resolution of the layer-1 sense test
    sizes = [len(pool) for (u, pool, sc) in r1s["used"]]
    print("POWER L1 sense pool sizes %s; actual scores %s" % (
        " ".join(str(s) for s in sizes),
        " ".join(str(sc[u["new"]]) for (u, pool, sc) in r1s["used"])))
    check("1.17b strong within-neighbour preferences ARE excluded for the sense units: "
          "the observed sum has probability 0 under A0 and A1",
          refute_rows[(("L1", "sense"), "A0")] == 0 and refute_rows[(("L1", "sense"), "A1")] == 0,
          "P(sum >= 11): A0 %s, A1 %s, A2 %s, A3 %s" % tuple(
              dec(refute_rows[(("L1", "sense"), a)], 4) for a in ("A0", "A1", "A2", "A3")))

    # one-parameter family G(r), comparable across layers: weight r^(layer-0 score)
    print("READING R3b alternative G(r): each amino acid has weight r^(its layer-0 score "
          "for the unit); at layer 1 the same weights are used inside the neighbour pool")
    fam = {}
    for r in GRID:
        row = {}
        for key in (("L0", "sense"), ("L1", "sense"), ("L1", "all"), ("L0", "all")):
            alt = global_preference(std, res[key], r)
            crit = critical_sum(res[key]["null"], ALPHA)
            row[key] = (sum((k2 * p for k2, p in alt.items()), Fraction(0)),
                        cdf_at(alt, crit),
                        sum((p for k2, p in alt.items() if k2 >= res[key]["observed_raw"]),
                            Fraction(0)))
        fam[r] = row
        print("POWER G(%s): expected L0 sense sum ~%s (observed 38) | L1 sense: power ~%s, "
              "P(sum >= 11) ~%s | L1 all: power ~%s, P(sum >= 38) ~%s | L0 all: "
              "P(sum >= 136) ~%s" % (
                  fs(r), dec(row[("L0", "sense")][0], 2),
                  dec(row[("L1", "sense")][1], 4), dec(row[("L1", "sense")][2], 4),
                  dec(row[("L1", "all")][1], 4), dec(row[("L1", "all")][2], 4),
                  dec(row[("L0", "all")][2], 4)))
    obs0 = res[("L0", "sense")]["observed"]
    r_cal = min(GRID, key=lambda r: (abs(fam[r][("L0", "sense")][0] - obs0), r))
    cal = fam[r_cal]
    check("1.17c calibrated power: against a preference as strong as the layer-0 sense "
          "signal, the layer-1 sense test detects it between 1/2 and 3/5 of the time",
          r_cal == Fraction(5, 6)
          and Fraction(1, 2) < cal[("L1", "sense")][1] < Fraction(3, 5),
          "grid member closest to the observed layer-0 sense sum: G(%s) (expects ~%s); "
          "layer-1 sense power %s" % (fs(r_cal), dec(cal[("L0", "sense")][0], 2),
                                      fd(cal[("L1", "sense")][1], 4)))
    check("1.17d the observed layer-1 sense sum is unsurprising under BOTH the null and "
          "the calibrated alternative (neither is rejected at 1/20)",
          cal[("L1", "sense")][2] > ALPHA and res[("L1", "sense")]["p"] > ALPHA,
          "P(sum <= 11 | null) ~%s; P(sum >= 11 | G(%s)) ~%s" % (
              dec(res[("L1", "sense")]["p"], 4), fs(r_cal), dec(cal[("L1", "sense")][2], 4)))
    rejected = [r for r in GRID if fam[r][("L1", "sense")][2] <= ALPHA]
    check("1.17e the layer-1 sense data reject G(1/2), G(2/3), G(3/4) and nothing weaker",
          rejected == [Fraction(1, 2), Fraction(2, 3), Fraction(3, 4)],
          "rejected at 1/20: " + ", ".join("G(%s)" % fs(r) for r in rejected))
    check("1.17f a preference of that strength acting on ALL units (stop units too) is "
          "rejected already at layer 0, and again at layer 1",
          cal[("L0", "all")][2] <= ALPHA and cal[("L1", "all")][2] <= ALPHA,
          "under G(%s): P(L0 all sum >= 136) ~%s; P(L1 all sum >= 38) ~%s; L1 all power ~%s"
          % (fs(r_cal), dec(cal[("L0", "all")][2], 4), dec(cal[("L1", "all")][2], 4),
             dec(cal[("L1", "all")][1], 4)))

    # ---- (c) explorations that could rescue the attractive claim ---------
    rescued = []

    neighbour_null_hits = []

    def report(label, tag, r, neighbour_null=False):
        hit = r["p"] <= ALPHA
        if hit:
            rescued.append(label + " " + tag)
            if neighbour_null:
                neighbour_null_hits.append(label + " " + tag)
        explore(label, "%-12s %s%s" % (tag, describe(r), "  <= 1/20" if hit else ""))

    NEXPLORE[0] += 1
    for name, us in subsets:
        report("E1 ties count one half, layer 1", name,
               rank_test(std, us, pool_layer1, True), True)
    for name, us in subsets:
        report("E1 ties count one half, layer 0", name, rank_test(std, us, pool_layer0, True))

    NEXPLORE[0] += 1
    e2 = {}
    for name, us in subsets:
        e2[name] = rank_test(std, us, pool_two_steps)
        report("E2 pool = amino acids within two base changes", name, e2[name])
    e2_sizes = sorted(len(pool) for (u, pool, sc) in e2["all"]["used"])
    explore("E2 pool = amino acids within two base changes",
            "pool sizes run from %d to %d: this pool is nearly every amino acid, so E2 "
            "is a layer-0 type comparison, not a tighter one" % (e2_sizes[0], e2_sizes[-1]))

    NEXPLORE[0] += 1
    cunits, _ = build_units(tables, per_codon=True)
    cranked = [u for u in cunits if u["new"] != "*"]
    csub = (("all", cranked), ("sense", [u for u in cranked if u["std"] != "*"]),
            ("stop", [u for u in cranked if u["std"] == "*"]))
    for name, us in csub:
        report("E3 one unit per codon, layer 0", name, rank_test(std, us, pool_layer0))
    for name, us in csub:
        report("E3 one unit per codon, layer 1", name,
               rank_test(std, us, pool_layer1), True)

    NEXPLORE[0] += 1
    kept_all = [x[0] for x in res[("L1", "all")]["used"]]
    kept_sense = [x[0] for x in res[("L1", "sense")]["used"]]
    e4 = {"all": rank_test(std, kept_all, pool_layer0),
          "sense": rank_test(std, kept_sense, pool_layer0)}
    report("E4 layer 0 on the layer-1 units only", "all(16)", e4["all"])
    report("E4 layer 0 on the layer-1 units only", "sense(6)", e4["sense"])
    e4d = rank_test(std, dropped, pool_layer0)
    report("E4 layer 0 on the three dropped units only", "sense(3)", e4d)

    NEXPLORE[0] += 1
    e5 = {}
    for name, us in subsets:
        e5[name] = rank_test(std, us, pool_layer1, False, pool_layer0)
        report("E5 layer-0 scores, null target uniform over neighbours", name,
               e5[name], True)

    NEXPLORE[0] += 1
    for layer in ("L0", "L1"):
        for name in ("all", "sense", "stop"):
            r = res[(layer, name)]
            hits = sum(1 for (u, pool, sc) in r["used"] if sc[u["new"]] == 0)
            dist = convolve([{1: Fraction(sum(1 for a in sc if sc[a] == 0), len(sc)),
                              0: 1 - Fraction(sum(1 for a in sc if sc[a] == 0), len(sc))}
                             for (u, pool, sc) in r["used"]])
            ptop = sum((p for k2, p in dist.items() if k2 >= hits), Fraction(0))
            tag = "E6 count of units whose target is the cheapest, %s %s" % (layer, name)
            if ptop <= ALPHA:
                rescued.append(tag)
                if layer == "L1":
                    neighbour_null_hits.append(tag)
            explore("E6 count of units whose target is the cheapest, %s" % layer,
                    "%-12s n=%d hits=%d P(hits >= observed)=%s%s" % (
                        name, r["n"], hits, fd(ptop, 5), "  <= 1/20" if ptop <= ALPHA else ""))

    print("EXPLORE count :: %d variations tried for finding 1 (E1..E6), each on up to "
          "3 subsets and 2 layers; no p-value above is corrected for that" % NEXPLORE[0])
    check("1.18 no variation whose null draws the target from one-step neighbours "
          "reaches 1/20 (E1 layer 1, E3 layer 1, E5, E6 layer 1)",
          len(neighbour_null_hits) == 0,
          "reaching 1/20 under a neighbour null: %s" % (
              "; ".join(neighbour_null_hits) if neighbour_null_hits else "none"))
    wide = [x for x in rescued if x not in neighbour_null_hits]
    check("1.18b every variation that reaches 1/20 uses a wide pool and concerns sense "
          "units (or all units counted per codon)",
          len(wide) > 0 and all(("sense" in x or "E3 one unit per codon, layer 0 all" in x)
                                for x in wide),
          "; ".join(wide))
    check("1.19 the layer-0 sense signal is not only the three dropped units",
          e4["sense"]["p"] < Fraction(1, 2) and e4["sense"]["observed"] < e4["sense"]["mean"],
          "layer 0 on the 6 retained sense units: " + describe(e4["sense"])
          + " ; on the 3 dropped: " + describe(e4d))
    check("1.20 the layer-0 advantage of the retained units is what neighbour-only "
          "choice gives (E5 not below 1/20)",
          e5["sense"]["p"] > ALPHA and e5["all"]["p"] > ALPHA,
          "sense " + describe(e5["sense"]))

    # ---- receipt comparison (data only, after the numbers above exist) ---
    compare_receipt_one(res, std_cost)

    # ---- ruling ----------------------------------------------------------
    print("RULING finding 1 :: stands with changes")
    print("RULING finding 1 :: every stated number reproduces exactly.  Case for the "
          "attractive claim: the layer-1 direction agrees with it (sense 11 against a "
          "null mean of 15); the layer-0 sense signal survives on the very six units "
          "layer 1 uses (p ~%s), with half-weight ties (~%s) and per codon; and against "
          "a preference as strong as the layer-0 sense signal, G(%s), the layer-1 sense "
          "test would notice only ~%s of the time, the observed sum being ordinary "
          "under it (~%s)." % (
              dec(e4["sense"]["p"], 4),
              dec(rank_test(std, sense, pool_layer0, True)["p"], 4), fs(r_cal),
              dec(cal[("L1", "sense")][1], 3), dec(cal[("L1", "sense")][2], 3)))
    print("RULING finding 1 :: case against: no variation with a neighbour null reaches "
          "1/20; the layer-0 scores of those six units are what a uniform draw among "
          "neighbours gives (E5 p ~%s); strong within-neighbour preferences are excluded "
          "(A0, A1 impossible; G(3/4) and stronger rejected); stop units show nothing at "
          "either layer; and %d variations were tried with no correction." % (
              dec(e5["sense"]["p"], 3), NEXPLORE[0]))
    print("RULING finding 1 :: required wording changes: (1) wherever the layer-0 result "
          "is stated without 'sense codons', add it: sense units p ~%s, all 19 units "
          "p ~%s (NOT below 1/20), stop units ~%s.  (2) replace 'little power' by the "
          "figures: the sense test needs a sum <= %s (saw %s, null mean %s); it is "
          "certain to detect 'always one of the best two', detects a preference as "
          "strong as the layer-0 one about %s of the time, and a linear preference "
          "about %s of the time; for all 16 units together the power against the "
          "layer-0-strength preference is ~%s and the data reject it (~%s), so 'little "
          "power' is true of the six sense units only.  (3) 'vanishes' may stay only with its gloss 'not "
          "shown, not shown absent'; add that strong within-neighbour preference IS "
          "shown absent.  (4) say that three sense units leave at layer 1 (target not a "
          "neighbour) and that the six that stay still carry the layer-0 signal." % (
              dec(res[("L0", "sense")]["p"], 4), dec(res[("L0", "all")]["p"], 4),
              dec(res[("L0", "stop")]["p"], 4), str(crit1s), fs(r1s["observed"]),
              fs(r1s["mean"]), dec(cal[("L1", "sense")][1], 3), dec(weak, 3),
              dec(cal[("L1", "all")][1], 3), dec(cal[("L1", "all")][2], 4)))
    return res


def walk_values(x, out):
    if isinstance(x, dict):
        for v in x.values():
            walk_values(v, out)
    elif isinstance(x, list):
        for v in x:
            walk_values(v, out)
    else:
        out.append(x)


def load_receipt(path):
    with open(path, "rb") as fh:
        return json.loads(fh.read().decode("utf-8"))


def compare_receipt_one(res, std_cost):
    doc = load_receipt(RECEIPT_CODE)
    payload = doc["payload"]
    block = payload["natural_variants"]["reassignments"]
    values = []
    walk_values(block, values)
    as_text = set(str(v) for v in values if not isinstance(v, bool))
    missing = []
    for key in sorted(res):
        r = res[key]
        for label, val in (("observed", r["observed"]), ("p", r["p"]), ("mean", r["mean"])):
            if fs(val) not in as_text:
                missing.append("%s %s %s=%s" % (key[0], key[1], label, fs(val)))
    check("1.21 receipt: every observed sum, null mean and p computed here appears "
          "verbatim under natural_variants.reassignments", len(missing) == 0,
          "not found: %s" % ("; ".join(missing) if missing else "none"))
    check("1.22 receipt: standard_code.polar_cost equals the cost computed here "
          "(receipt in squared polar-requirement units, here in squared tenths: factor 100)",
          Fraction(str(payload["standard_code"]["polar_cost"])) * 100 == std_cost,
          "receipt %s, here %s = 100 x %s" % (
              payload["standard_code"]["polar_cost"], fs(std_cost), fs(std_cost / 100)))
    names = {("L0", "all"): ("layer_0_any_amino_acid", "all_units"),
             ("L0", "sense"): ("layer_0_any_amino_acid", "sense_codon_units"),
             ("L0", "stop"): ("layer_0_any_amino_acid", "stop_codon_units"),
             ("L1", "all"): ("layer_1_neighbour_amino_acids_only", "all_units"),
             ("L1", "sense"): ("layer_1_neighbour_amino_acids_only", "sense_codon_units"),
             ("L1", "stop"): ("layer_1_neighbour_amino_acids_only", "stop_codon_units")}
    diffs = []
    for key in sorted(res):
        r = res[key]
        cell = block[names[key][0]][names[key][1]]
        mine = (r["n"], fs(r["observed"]), fs(r["mean"]), fs(r["p"]),
                fs(r["null"][min(r["null"])]))
        theirs = (cell["units_used"], str(cell["observed_sum_of_strictly_better"]),
                  str(cell["null_mean"]), str(cell["exact_p_value_sum_at_most_observed"]),
                  str(cell["smallest_attainable_p_value"]))
        if mine != theirs:
            diffs.append("%s %s: here %s, receipt %s" % (key[0], key[1], mine, theirs))
    check("1.22b receipt: field by field, units used, observed sum, null mean, p and "
          "smallest attainable p agree for all six cells", len(diffs) == 0,
          "; ".join(diffs) if diffs else "6 cells x 5 fields")
    check("1.23 receipt: polar requirement table equals the one used here",
          payload["polar_requirement_tenths"] == PR, "20 amino acids")


# ---------------------------------------------------------------------------
# Part 2: Rumer's exchange
# ---------------------------------------------------------------------------

PERMS = list(itertools.permutations(range(4)))
FULL = 0xFFFF


def box_bit(b1, b2):
    return 1 << (4 * b1 + b2)


def mask_of(pairs):
    m = 0
    for (b1, b2) in pairs:
        m |= box_bit(b1, b2)
    return m


def pairs_of(mask):
    return [(b1, b2) for b1 in range(4) for b2 in range(4) if mask & box_bit(b1, b2)]


def rows_of(mask):
    return [(mask >> (4 * b1)) & 15 for b1 in range(4)]


def popcount(x):
    return bin(x).count("1")


def is_nested(mask):
    rows = rows_of(mask)
    for i in range(4):
        for j in range(i + 1, 4):
            both = rows[i] & rows[j]
            if both != rows[i] and both != rows[j]:
                return False
    return True


def profile(mask):
    rows = rows_of(mask)
    rsz = tuple(sorted(popcount(r) for r in rows))
    csz = tuple(sorted(sum((r >> b2) & 1 for r in rows) for b2 in range(4)))
    return rsz, csz


def perm_name(p):
    done = set()
    parts = []
    for b in range(4):
        if b in done or p[b] == b:
            continue
        cyc = [b]
        done.add(b)
        nxt = p[b]
        while nxt != b:
            cyc.append(nxt)
            done.add(nxt)
            nxt = p[nxt]
        if len(cyc) == 2:
            parts.append("%s<->%s" % (BASES[cyc[0]], BASES[cyc[1]]))
        else:
            parts.append("->".join(BASES[c] for c in cyc) + "->" + BASES[cyc[0]])
    return ", ".join(parts) if parts else "identity"


def byte_tables(p1, p2):
    """Image of a 16-bit box set under (p1, p2), as two 256-entry tables."""
    image_bit = [0] * 16
    for b1 in range(4):
        for b2 in range(4):
            image_bit[4 * b1 + b2] = box_bit(p1[b1], p2[b2])
    lo = [0] * 256
    hi = [0] * 256
    for x in range(1, 256):
        low = x & (-x)
        i = low.bit_length() - 1
        lo[x] = lo[x ^ low] | image_bit[i]
        hi[x] = hi[x ^ low] | image_bit[8 + i]
    return lo, hi


def nibble_tables():
    out = []
    for p in PERMS:
        t = [0] * 16
        for x in range(16):
            y = 0
            for b in range(4):
                if (x >> b) & 1:
                    y |= 1 << p[b]
            t[x] = y
        out.append(t)
    return out


def canonical(mask, nib):
    """Smallest (sorted rows) over the 24 second-base relabellings.

    Sorting the rows absorbs the 24 first-base relabellings, so two sets
    have the same canonical form exactly when some (p1, p2) maps one onto
    the other."""
    rows = rows_of(mask)
    best = None
    for t in nib:
        cand = tuple(sorted(t[r] for r in rows))
        if best is None or cand < best:
            best = cand
    return best


def share(n, d):
    return "%d/%d (~%s%%)" % (n, d, dec(Fraction(100 * n, d), 2))


def finding_two(tables):
    std = tables[1]
    print("READING R4 a relabelling (p1, p2) sends box (b1, b2) to (p1[b1], p2[b2]); "
          "it exchanges S when the image of S is exactly the complement of S")
    print("READING R5 nested: the four second-base sets, one per first base, are "
          "pairwise comparable under inclusion (equal sets are comparable)")

    real_pairs = [(b1, b2) for b1 in range(4) for b2 in range(4)
                  if len(set(std[16 * b1 + 4 * b2 + b3] for b3 in range(4))) == 1]
    real = mask_of(real_pairs)
    names = " ".join(BASES[b1] + BASES[b2] for (b1, b2) in real_pairs)
    check("2.01 eight four-fold boxes: TC CT CC CG AC GT GC GG",
          names == "TC CT CC CG AC GT GC GG", names)

    # -- the real set, by literal set arithmetic over all 576 relabellings --
    S = set(real_pairs)
    comp = set((b1, b2) for b1 in range(4) for b2 in range(4)) - S
    exch = []
    fixers = []
    for p1 in PERMS:
        for p2 in PERMS:
            image = set((p1[b1], p2[b2]) for (b1, b2) in S)
            if image == comp:
                exch.append((p1, p2))
            if image == S:
                fixers.append((p1, p2))
    twice = [g for g in exch if g[0] == g[1]]
    check("2.02 576 relabellings; exactly 8 exchange the real set and 8 fix it",
          len(PERMS) ** 2 == 576 and len(exch) == 8 and len(fixers) == 8,
          "exchanging %d, fixing %d" % (len(exch), len(fixers)))
    check("2.03 exactly one exchanging relabelling has p1 = p2, and it is T<->G, C<->A",
          len(twice) == 1 and perm_name(twice[0][0]) == "T<->G, C<->A",
          "; ".join(perm_name(g[0]) for g in twice))
    for (p1, p2) in exch:
        print("REAL exchanging relabelling: first base [%s]  second base [%s]" % (
            perm_name(p1), perm_name(p2)))
    check("2.04 the real set is nested", is_nested(real),
          "second bases after T,C,A,G: " + " ".join(
              "{" + "".join(BASES[b] for b in range(4) if (r >> b) & 1) + "}"
              for r in rows_of(real)))

    # -- all 12,870 choices, method A: bit images under all 576 maps --------
    masks = [m for m in range(1 << 16) if popcount(m) == 8]
    index = dict((m, k) for k, m in enumerate(masks))
    n = len(masks)
    check("2.05 12,870 choices of 8 boxes out of 16", n == 12870, str(n))
    comps = [m ^ FULL for m in masks]
    n_exch = [0] * n
    n_fix = [0] * n
    has_twice = [False] * n
    twice_by = [[] for _ in range(n)]
    for i1, p1 in enumerate(PERMS):
        for i2, p2 in enumerate(PERMS):
            lo, hi = byte_tables(p1, p2)
            imgs = [lo[m & 255] | hi[m >> 8] for m in masks]
            same = (i1 == i2)
            for k in range(n):
                img = imgs[k]
                if img == comps[k]:
                    n_exch[k] += 1
                    if same:
                        has_twice[k] = True
                        twice_by[k].append(i1)
                elif img == masks[k]:
                    n_fix[k] += 1
    any_exch = sum(1 for k in range(n) if n_exch[k] > 0)
    any_twice = sum(1 for k in range(n) if has_twice[k])
    check("2.06 6,246 choices admit an exchanging relabelling", any_exch == 6246, str(any_exch))
    check("2.07 744 choices admit one with p1 = p2", any_twice == 744, str(any_twice))
    nested = [is_nested(m) for m in masks]
    n_nested = sum(1 for k in range(n) if nested[k])
    nested_exch = sum(1 for k in range(n) if nested[k] and n_exch[k] > 0)
    nested_twice = sum(1 for k in range(n) if nested[k] and has_twice[k])
    check("2.08 1,020 choices are nested", n_nested == 1020, str(n_nested))
    check("2.09 732 nested choices admit an exchange", nested_exch == 732, str(nested_exch))
    check("2.10 300 nested choices admit one with p1 = p2", nested_twice == 300,
          str(nested_twice))
    bad = sum(1 for k in range(n) if n_exch[k] > 0 and n_exch[k] != n_fix[k])
    check("2.11 whenever an exchange exists, #exchanging = #fixing relabellings",
          bad == 0, "%d violations among %d choices with an exchange" % (bad, any_exch))
    kreal = index[real]
    check("2.12 method A agrees with the literal count for the real set",
          n_exch[kreal] == 8 and n_fix[kreal] == 8 and has_twice[kreal],
          "exchanging %d, fixing %d" % (n_exch[kreal], n_fix[kreal]))

    # -- method B: orbits by canonical form (no 576-map loop) ---------------
    nib = nibble_tables()
    canon = [canonical(m, nib) for m in masks]
    orbit_size = {}
    for c in canon:
        orbit_size[c] = orbit_size.get(c, 0) + 1
    exch_b = [canon[k] == canon[index[comps[k]]] for k in range(n)]
    check("2.13 method B (orbit canonical forms) gives the same 6,246, choice by choice",
          sum(1 for e in exch_b if e) == 6246
          and all(exch_b[k] == (n_exch[k] > 0) for k in range(n)),
          "%d choices; %d orbits" % (sum(1 for e in exch_b if e), len(orbit_size)))
    check("2.14 orbit-stabiliser: orbit size x #fixing relabellings = 576 for every choice",
          all(orbit_size[canon[k]] * n_fix[k] == 576 for k in range(n)),
          "orbit sizes from %d to %d" % (min(orbit_size.values()), max(orbit_size.values())))
    orbit_nested = {}
    orbit_exch = {}
    orbit_twice = {}
    for k in range(n):
        c = canon[k]
        orbit_exch[c] = n_exch[k] > 0
        orbit_twice[c] = orbit_twice.get(c, False) or has_twice[k]
        orbit_nested.setdefault(c, set()).add(nested[k])
    check("2.15 nestedness and exchangeability are properties of whole orbits",
          all(len(v) == 1 for v in orbit_nested.values()),
          "%d orbits, %d nested orbits" % (
              len(orbit_size), sum(1 for v in orbit_nested.values() if v == set([True]))))

    # -- (b) the strongest case that the symmetry IS special ----------------
    n2 = [0]

    def ex(label, text):
        n2[0] += 1
        explore("R%d %s" % (n2[0], label), text)

    ex("labelled shares, all choices",
       "some exchange %s; exchange with p1 = p2 %s; nested %s" % (
           share(any_exch, n), share(any_twice, n), share(n_nested, n)))
    ex("labelled shares, nested choices",
       "some exchange %s; exchange with p1 = p2 %s" % (
           share(nested_exch, n_nested), share(nested_twice, n_nested)))

    n_orb = len(orbit_size)
    orb_ex = sum(1 for c in orbit_size if orbit_exch[c])
    orb_tw = sum(1 for c in orbit_size if orbit_twice[c])
    nest_orbs = [c for c in orbit_size if orbit_nested[c] == set([True])]
    ex("patterns up to relabelling (orbits), all",
       "%d orbits; self-exchanging %s; holding a member with a p1 = p2 exchange %s" % (
           n_orb, share(orb_ex, n_orb), share(orb_tw, n_orb)))
    ex("patterns up to relabelling (orbits), nested",
       "%d nested orbits; self-exchanging %s; holding a member with a p1 = p2 exchange %s"
       % (len(nest_orbs), share(sum(1 for c in nest_orbs if orbit_exch[c]), len(nest_orbs)),
          share(sum(1 for c in nest_orbs if orbit_twice[c]), len(nest_orbs))))

    rp = profile(real)
    same_prof = [k for k in range(n) if profile(masks[k]) == rp]
    sp_e = sum(1 for k in same_prof if n_exch[k] > 0)
    sp_t = sum(1 for k in same_prof if has_twice[k])
    sp_n = sum(1 for k in same_prof if nested[k])
    ex("same row-size and column-size profile as the real set",
       "rows %s columns %s: %d choices, nested %s, some exchange %s, p1 = p2 exchange %s" % (
           "".join(str(x) for x in rp[0]), "".join(str(x) for x in rp[1]),
           len(same_prof), share(sp_n, len(same_prof)), share(sp_e, len(same_prof)),
           share(sp_t, len(same_prof))))
    same_rows = [k for k in range(n) if profile(masks[k])[0] == rp[0]]
    ex("same row sizes only",
       "rows %s: %d choices, nested %s, some exchange %s, p1 = p2 exchange %s" % (
           "".join(str(x) for x in rp[0]), len(same_rows),
           share(sum(1 for k in same_rows if nested[k]), len(same_rows)),
           share(sum(1 for k in same_rows if n_exch[k] > 0), len(same_rows)),
           share(sum(1 for k in same_rows if has_twice[k]), len(same_rows))))
    real_orbit = [k for k in range(n) if canon[k] == canon[kreal]]
    ro_t = sum(1 for k in real_orbit if has_twice[k])
    nested_same_rows = [k for k in same_rows if nested[k]]
    check("2.16 the real set's orbit IS the set of nested choices with row sizes 1,1,3,3",
          sorted(real_orbit) == sorted(nested_same_rows) and len(real_orbit) == 72,
          "%d choices; all admit an exchange: %s" % (
              len(real_orbit), all(n_exch[k] > 0 for k in real_orbit)))
    ex("within the real set's own orbit (nested, rows 1,1,3,3)",
       "%d choices: some exchange %s; p1 = p2 exchange %s" % (
           len(real_orbit), share(sum(1 for k in real_orbit if n_exch[k] > 0),
                                  len(real_orbit)), share(ro_t, len(real_orbit))))

    # chemically meaningful pairings applied identically at both positions
    def perm_of(pairs):
        p = list(range(4))
        for (a, b) in pairs:
            ia, ib = BASES.index(a), BASES.index(b)
            p[ia], p[ib] = ib, ia
        return PERMS.index(tuple(p))
    chem = [("Rumer T<->G C<->A (keeps amino/keto class, swaps purine and pyrimidine)",
             perm_of((("T", "G"), ("C", "A")))),
            ("transition T<->C A<->G (keeps purine/pyrimidine class)",
             perm_of((("T", "C"), ("A", "G")))),
            ("complement T<->A C<->G (Watson-Crick partner, keeps strong/weak class)",
             perm_of((("T", "A"), ("C", "G"))))]
    chem_idx = [c[1] for c in chem]
    for label, pi in chem:
        cnt = sum(1 for k in range(n) if pi in twice_by[k])
        cn = sum(1 for k in range(n) if nested[k] and pi in twice_by[k])
        co = sum(1 for k in real_orbit if pi in twice_by[k])
        ex("one named pairing at both positions: " + label,
           "all %s; nested %s; real orbit %s; exchanges the real set: %s" % (
               share(cnt, n), share(cn, n_nested), share(co, len(real_orbit)),
               "yes" if pi in twice_by[kreal] else "no"))
    any3 = sum(1 for k in range(n) if any(pi in twice_by[k] for pi in chem_idx))
    any3n = sum(1 for k in range(n) if nested[k] and any(pi in twice_by[k] for pi in chem_idx))
    any3o = sum(1 for k in real_orbit if any(pi in twice_by[k] for pi in chem_idx))
    ex("any of the three base pairings (fixed-point-free involutions) at both positions",
       "all %s; nested %s; real orbit %s" % (
           share(any3, n), share(any3n, n_nested), share(any3o, len(real_orbit))))
    invol = [i for i, p in enumerate(PERMS) if all(p[p[b]] == b for b in range(4))]
    anyinv = sum(1 for k in range(n) if any(pi in invol for pi in twice_by[k]))
    anyinvn = sum(1 for k in range(n) if nested[k] and any(pi in invol for pi in twice_by[k]))
    ex("any involution at both positions",
       "all %s; nested %s (non-involutions add %d and %d choices)" % (
           share(anyinv, n), share(anyinvn, n_nested),
           any_twice - anyinv, nested_twice - anyinvn))
    rumer_i = chem_idx[0]
    rumer_all = sum(1 for k in range(n) if rumer_i in twice_by[k])
    rumer_nested = sum(1 for k in range(n) if nested[k] and rumer_i in twice_by[k])
    check("2.17 a fixed base pairing used twice exchanges exactly 2^8 = 256 choices",
          all(sum(1 for k in range(n) if pi in twice_by[k]) == 256 for pi in chem_idx),
          "share %s for the one pairing named in advance" % share(256, n))
    check("2.18 strongest case: Rumer's own pairing used twice is rare among all choices "
          "(below 1/20) but not among nested ones",
          Fraction(rumer_all, n) < ALPHA and Fraction(rumer_nested, n_nested) > ALPHA,
          "all %s; nested %s; own orbit %s" % (
              share(rumer_all, n), share(rumer_nested, n_nested),
              share(sum(1 for k in real_orbit if rumer_i in twice_by[k]), len(real_orbit))))
    check("2.19 'mostly expected' holds for SOME exchange among nested choices (above 1/2)",
          2 * nested_exch > n_nested, share(nested_exch, n_nested))
    check("2.20 'mostly expected' does NOT hold for a p1 = p2 exchange among nested "
          "choices (below 1/2, above 1/20)",
          2 * nested_twice < n_nested and 20 * nested_twice > n_nested,
          share(nested_twice, n_nested))
    check("2.21 a p1 = p2 exchange becomes the majority case once row sizes 1,1,3,3 "
          "are also given",
          2 * ro_t > len(real_orbit), share(ro_t, len(real_orbit)))
    def self_complementary(mask):
        rsz = profile(mask)[0]
        return tuple(sorted(4 - x for x in rsz)) == rsz
    check("2.21b among nested choices an exchange exists exactly when the row sizes are "
          "their own complement (s -> 4 - s); nothing else is needed",
          all((n_exch[k] > 0) == self_complementary(masks[k]) for k in range(n) if nested[k]),
          "%d nested choices have self-complementary row sizes, %d admit an exchange" % (
              sum(1 for k in range(n) if nested[k] and self_complementary(masks[k])),
              nested_exch))
    ex("joint share among all choices: nested AND a p1 = p2 exchange",
       "%s; nested AND exchanged by Rumer's own pairing twice %s" % (
           share(nested_twice, n), share(rumer_nested, n)))
    print("EXPLORE count :: %d advocate cuts computed for finding 2 (R1..R%d)" % (
        n2[0], n2[0]))

    # -- nested choices by row sizes (for the receipt) ----------------------
    by_rows = {}
    for k in range(n):
        if nested[k]:
            key = "".join(str(x) for x in profile(masks[k])[0])
            row = by_rows.setdefault(key, [0, 0, 0])
            row[0] += 1
            row[1] += 1 if n_exch[k] > 0 else 0
            row[2] += 1 if has_twice[k] else 0
    for key in sorted(by_rows):
        print("NESTED rows %s: %d choices, %d with an exchange, %d with p1 = p2" % (
            key, by_rows[key][0], by_rows[key][1], by_rows[key][2]))

    compare_receipt_two({
        "choices": n, "any_exch": any_exch, "any_twice": any_twice,
        "n_nested": n_nested, "nested_exch": nested_exch, "nested_twice": nested_twice,
        "real_exch": len(exch), "real_fix": len(fixers), "real_nested": is_nested(real),
        "real_rows": [popcount(r) for r in rows_of(real)], "by_rows": by_rows,
        "real_twice": ["".join(BASES[g[0][b]] for b in range(4)) for g in twice]})

    print("RULING finding 2 :: stands with changes")
    print("RULING finding 2 :: every stated count reproduces by two methods.  Case for "
          "'special': over ALL half-filled choices a same-relabelling exchange is had by "
          "%s, by Rumer's own pairing %s, and only %s are both nested and exchanged by "
          "one relabelling twice.  Case against: each of those figures is small because "
          "nestedness is rare (%s), not because the exchange is; given nestedness no "
          "cut falls below 1/20 (some exchange %s; same relabelling twice %s; Rumer's "
          "own pairing %s, and that pairing was read off the code, not named in "
          "advance); given the real row sizes as well, an exchange is certain (%s) and "
          "the same-relabelling form is the majority case (%s)." % (
              share(any_twice, n), share(rumer_all, n), share(nested_twice, n),
              share(n_nested, n), share(nested_exch, n_nested),
              share(nested_twice, n_nested), share(rumer_nested, n_nested),
              share(sum(1 for k in real_orbit if n_exch[k] > 0), len(real_orbit)),
              share(ro_t, len(real_orbit))))
    print("RULING finding 2 :: required wording changes: (1) 'mostly what one should "
          "expect from a half-filled, nested pattern' is true of the EXISTENCE of an "
          "exchange (%s) and false as stated of Rumer's actual form, the same swap at "
          "both positions (%s of nested patterns).  Write: 'an exchange is what most "
          "nested half-filled patterns have, and every one whose row sizes are their "
          "own complement; the same-swap form is had by 5 in 17 of them, and by %d of "
          "the %d with the real row sizes 1,1,3,3'.  (2) any sentence that says an "
          "exchange 'of Rumer's kind' exists for 61 of 85 nested patterns must say "
          "'an exchanging relabelling'; for Rumer's kind (same swap twice) the figure "
          "is 5 of 17.  (3) a verdict that 'unusual' is falsified should cite the "
          "same-swap shares (124/2145 of all, 5/17 of nested) beside 347/715 and 61/85; "
          "the first of these is only just above 1/20." % (
              share(nested_exch, n_nested), share(nested_twice, n_nested),
              ro_t, len(real_orbit)))


def compare_receipt_two(mine):
    doc = load_receipt(RECEIPT_RUMER)
    p = doc["payload"]
    l0 = p["layer_0_all_choices_of_8_boxes"]
    l1 = p["layer_1_nested_choices_only"]
    sc = p["standard_code"]
    got = (l0["choices"], l0["with_an_exchanging_relabelling"],
           l0["with_one_using_the_same_relabelling_twice"],
           l1["choices"], l1["with_an_exchanging_relabelling"],
           l1["with_one_using_the_same_relabelling_twice"])
    want = (mine["choices"], mine["any_exch"], mine["any_twice"],
            mine["n_nested"], mine["nested_exch"], mine["nested_twice"])
    check("2.22 receipt: the six layer counts equal the counts computed here",
          got == want, "receipt %s ; here %s" % (
              " ".join(str(x) for x in got), " ".join(str(x) for x in want)))
    check("2.23 receipt: standard-code block equals the values computed here",
          sc["relabellings_exchanging"] == mine["real_exch"]
          and sc["relabellings_fixing_the_set"] == mine["real_fix"]
          and sc["is_nested"] is mine["real_nested"]
          and sorted(sc["row_sizes"]) == sorted(mine["real_rows"]),
          "receipt exchanging %s fixing %s nested %s row sizes %s" % (
              sc["relabellings_exchanging"], sc["relabellings_fixing_the_set"],
              sc["is_nested"], sc["row_sizes"]))
    theirs = {}
    for key, cell in l1["by_row_sizes"].items():
        norm = "".join(sorted(str(key).replace(",", "").replace(" ", "")))
        theirs[norm] = (cell["choices"], cell["with_exchange"])
    here = dict((key, (row[0], row[1])) for key, row in mine["by_rows"].items())
    check("2.24 receipt: nested choices and exchanges by row sizes equal the counts here",
          theirs == here, "%d row-size classes here, %d in the receipt" % (
              len(here), len(theirs)))
    check("2.25 receipt: the four shares and the same-twice relabelling agree",
          Fraction(str(l0["share"])) == Fraction(mine["any_exch"], mine["choices"])
          and Fraction(str(l0["share_same_twice"])) == Fraction(mine["any_twice"], mine["choices"])
          and Fraction(str(l1["share"])) == Fraction(mine["nested_exch"], mine["n_nested"])
          and Fraction(str(l1["share_same_twice"]))
          == Fraction(mine["nested_twice"], mine["n_nested"])
          and list(sc["same_relabelling_at_both_positions"]) == mine["real_twice"],
          "receipt %s %s %s %s %s; images of TCAG here %s" % (
              l0["share"], l0["share_same_twice"], l1["share"], l1["share_same_twice"],
              sc["same_relabelling_at_both_positions"], mine["real_twice"]))
    print("RECEIPT reading text :: " + str(p.get("reading", "")))


def main():
    tables = load_tables()
    finding_one(tables)
    finding_two(tables)


if __name__ == "__main__":
    try:
        main()
    except CheckError as exc:
        print("FAIL internal requirement :: " + str(exc))
        print("RESULT FAIL (stopped early)")
        sys.exit(2)
    if FAILS:
        print("RESULT FAIL (%d of %d checks failed)" % (len(FAILS), NCHECK[0]))
        for failed in FAILS:
            print("  failed: " + failed)
        sys.exit(2)
    print("RESULT PASS (%d checks)" % NCHECK[0])
    sys.exit(0)
