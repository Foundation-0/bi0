#!/usr/bin/env python3
"""Exact structure of the genetic code tables published by NCBI.

Reads data/gc.prt (pinned in manifests/fetch_manifest.json) and computes, in
integer and rational arithmetic only:

  1. per table: degeneracy classes, the 16 codon boxes and their split patterns;
  2. symmetry: which relabellings of the four bases keep the synonym structure
     (all 13,824 triples of base permutations, one per codon position);
  3. the Rumer split: which of the 576 relabellings of the first two positions
     exchange the four-fold boxes with the other boxes;
  4. error robustness under polar requirement, ranked against
       (a) all 13,824 base relabellings of the same code            [exhaustive]
       (b) all 190 swaps of two amino acids                         [exhaustive]
       (c) seeded random permutations of the 20 amino acids         [sampled]
  5. natural codon reassignments: where each observed target amino acid ranks
     among the alternatives for the same codon, with an exact null distribution;
  6. lumpability: how far the codon substitution chain is from being a Markov
     chain on amino acids, for each table and each choice of which base pairs
     count as "transitions".

Run from the expedition root:

    python3 -I -B probes/biology/genetic_code_structure.py --json
    python3 -I -B probes/biology/genetic_code_structure.py --check \
        probes/biology/genetic_code_receipt.json

No floats, no logarithms, no bare assert. Exit code 2 on any failed check.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GC_PATH = ROOT / "data" / "gc.prt"
MANIFEST_PATH = ROOT / "manifests" / "fetch_manifest.json"

BASES = "TCAG"
PERMS = tuple(itertools.permutations(range(4)))
AMINO = "ACDEFGHIKLMNPQRSTVWY"
STOP = "*"

# Polar requirement, the scale labelled "Woese et al. 1966", in tenths.
# Status: source-checked against two later papers that tabulate it (Buhrman
# et al. 2011, arXiv:0909.1442, Table 1; Geyer & Madany Mamlouk 2018, PeerJ
# 6:e4825, Table 1). The 1966 paper itself was not read. The 1973 revision
# (AAindex WOEC730101) differs for C, W and Y. See peer-web/PRIOR_ART.md.
POLAR_TENTHS = {
    "A": 70, "R": 91, "N": 100, "D": 130, "C": 48, "Q": 86, "E": 125,
    "G": 79, "H": 84, "I": 49, "L": 49, "K": 101, "M": 53, "F": 50,
    "P": 66, "S": 75, "T": 66, "W": 52, "Y": 54, "V": 56,
}

# For each position, the three ways to split the four bases into two pairs.
# Index 0 is the chemical one (pyrimidines TC, purines AG): a substitution
# inside a pair is a "transition".
PAIRINGS = (
    ((0, 1), (2, 3)),  # TC | AG
    ((0, 2), (1, 3)),  # TA | CG
    ((0, 3), (1, 2)),  # TG | CA
)

SAMPLE_SIZE = 99999
SAMPLE_SEED = "bi0-genetic-code|amino-acid-permutations"


class CheckFailed(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def fq(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# ----------------------------------------------------------------- parsing

def parse_gc_prt(text: str) -> dict[int, dict]:
    """Parse the ASN.1 print form of the NCBI genetic code tables."""
    tables: dict[int, dict] = {}
    cur: dict = {}
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith("name "):
            cur.setdefault("names", []).append(line.split('"')[1])
        elif line.startswith("id "):
            cur["id"] = int(line.split()[1])
        elif line.startswith("ncbieaa"):
            cur["aa"] = line.split('"')[1]
        elif line.startswith("sncbieaa"):
            cur["starts"] = line.split('"')[1]
        elif line.startswith("-- Base"):
            cur.setdefault("bases", []).append(line.split()[2])
        elif line.startswith("}") and "id" in cur:
            require(len(cur.get("aa", "")) == 64, f"table {cur['id']}: need 64 symbols")
            require(len(cur.get("bases", [])) == 3, f"table {cur['id']}: need 3 base lines")
            for pos, expect in enumerate(_canonical_base_lines()):
                require(cur["bases"][pos] == expect, f"table {cur['id']}: codon order differs")
            require(set(cur["aa"]) <= set(AMINO + STOP), f"table {cur['id']}: unknown symbol")
            require(cur["id"] not in tables, f"table {cur['id']}: duplicate id")
            tables[cur["id"]] = {"name": cur["names"][0], "aa": cur["aa"]}
            cur = {}
    require(len(tables) >= 20, "fewer than 20 tables parsed")
    require(1 in tables, "standard table missing")
    return tables


def _canonical_base_lines() -> tuple[str, str, str]:
    b1 = "".join(BASES[i // 16] for i in range(64))
    b2 = "".join(BASES[(i // 4) % 4] for i in range(64))
    b3 = "".join(BASES[i % 4] for i in range(64))
    return b1, b2, b3


def codon_str(i: int) -> str:
    return BASES[i // 16] + BASES[(i // 4) % 4] + BASES[i % 4]


def neighbours(i: int) -> list[tuple[int, int, int, int]]:
    """Single-base neighbours of codon i as (j, position, old base, new base)."""
    digits = [i // 16, (i // 4) % 4, i % 4]
    out = []
    for pos in range(3):
        for nb in range(4):
            if nb != digits[pos]:
                d = list(digits)
                d[pos] = nb
                out.append((16 * d[0] + 4 * d[1] + d[2], pos, digits[pos], nb))
    return out


NEIGH = tuple(tuple(neighbours(i)) for i in range(64))


# ------------------------------------------------------- classes and boxes

def box_pattern(aa: str, box: int) -> str:
    """Split of the four third bases of a box into synonym blocks, e.g. 'TC|AG'."""
    groups: dict[str, str] = {}
    for b3 in range(4):
        groups.setdefault(aa[4 * box + b3], "")
        groups[aa[4 * box + b3]] += BASES[b3]
    return "|".join(sorted(groups.values(), key=lambda s: BASES.index(s[0])))


def table_structure(aa: str) -> dict:
    sizes: dict[str, int] = {}
    for sym in aa:
        sizes[sym] = sizes.get(sym, 0) + 1
    deg = sorted(v for k, v in sizes.items() if k != STOP)
    patterns = [box_pattern(aa, b) for b in range(16)]
    fourfold = [b for b in range(16) if patterns[b] == "TCAG"]
    pattern_counts: dict[str, int] = {}
    for p in patterns:
        pattern_counts[p] = pattern_counts.get(p, 0) + 1
    return {
        "stop_codons": sizes.get(STOP, 0),
        "amino_acids_encoded": len(deg),
        "degeneracy_multiset": deg,
        "box_patterns": {BASES[b // 4] + BASES[b % 4]: patterns[b] for b in range(16)},
        "box_pattern_counts": dict(sorted(pattern_counts.items())),
        "fourfold_boxes": [BASES[b // 4] + BASES[b % 4] for b in fourfold],
    }


# ----------------------------------------------------------------- symmetry

def apply_triple(i: int, g: tuple) -> int:
    return 16 * g[0][i // 16] + 4 * g[1][(i // 4) % 4] + g[2][i % 4]


def preserves_synonymy(aa: str, g: tuple) -> bool:
    """True when g maps synonym classes onto synonym classes."""
    fwd: dict[str, str] = {}
    back: dict[str, str] = {}
    for i in range(64):
        a, b = aa[i], aa[apply_triple(i, g)]
        if fwd.setdefault(a, b) != b or back.setdefault(b, a) != a:
            return False
    return True


def perm_name(p: tuple) -> str:
    return "".join(BASES[k] for k in p)


def synonymy_symmetries(aa: str) -> list[str]:
    out = []
    for g in itertools.product(PERMS, repeat=3):
        if preserves_synonymy(aa, g):
            out.append("/".join(perm_name(p) for p in g))
    return out


def rumer_analysis(aa: str) -> dict:
    """Relabellings (p1, p2) of the first two positions acting on the 16 boxes."""
    patterns = [box_pattern(aa, b) for b in range(16)]
    four = frozenset(b for b in range(16) if patterns[b] == "TCAG")
    rest = frozenset(range(16)) - four
    swap, keep, keep_pattern = [], [], []
    for p1 in PERMS:
        for p2 in PERMS:
            image = frozenset(4 * p1[b // 4] + p2[b % 4] for b in four)
            name = perm_name(p1) + "/" + perm_name(p2)
            if image == rest:
                swap.append(name)
            if image == four:
                keep.append(name)
                if all(patterns[4 * p1[b // 4] + p2[b % 4]] == patterns[b] for b in range(16)):
                    keep_pattern.append(name)
    return {
        "fourfold_box_count": len(four),
        "relabellings_exchanging_fourfold_with_rest": swap,
        "of_which_same_permutation_at_both_positions": [s for s in swap if s[:4] == s[5:]],
        "relabellings_fixing_fourfold_set": len(keep),
        "relabellings_fixing_every_box_pattern": keep_pattern,
    }


# --------------------------------------------------------------- robustness

def cost(aa: str, weights: tuple | None = None) -> tuple[Fraction, list[Fraction]]:
    """Mean squared polar-requirement change over single-base changes between
    sense codons. Returns (overall, per position). With weights, each change is
    weighted by weights[position][old][new]."""
    num = [0, 0, 0]
    den = [0, 0, 0]
    for i in range(64):
        a = aa[i]
        if a == STOP:
            continue
        pa = POLAR_TENTHS[a]
        for j, pos, old, new in NEIGH[i]:
            b = aa[j]
            if b == STOP:
                continue
            w = 1 if weights is None else weights[pos][old][new]
            d = pa - POLAR_TENTHS[b]
            num[pos] += w * d * d
            den[pos] += w
    require(sum(den) > 0, "no sense-to-sense changes")
    overall = Fraction(sum(num), 100 * sum(den))
    return overall, [Fraction(num[p], 100 * den[p]) for p in range(3)]


def relabelled(aa: str, g: tuple) -> str:
    out = [""] * 64
    for i in range(64):
        out[apply_triple(i, g)] = aa[i]
    return "".join(out)


def relabelled_full(aa: str, g: tuple, order: tuple) -> str:
    """Relabel bases at each position with g, then permute the three positions."""
    out = [""] * 64
    for i in range(64):
        d = (g[0][i // 16], g[1][(i // 4) % 4], g[2][i % 4])
        out[16 * d[order[0]] + 4 * d[order[1]] + d[order[2]]] = aa[i]
    return "".join(out)


def orbit_rank(aa: str) -> dict:
    """Unweighted cost over every relabelling of bases and positions (82,944).
    All of them are symmetries of the single-base-change graph, so an
    unweighted cost cannot tell them apart; the counts below record that."""
    base, _ = cost(aa)
    lower = equal = higher = 0
    distinct = set()
    for order in itertools.permutations(range(3)):
        for g in itertools.product(PERMS, repeat=3):
            code = relabelled_full(aa, g, order)
            distinct.add(code)
            c, _ = cost(code)
            if c < base:
                lower += 1
            elif c == base:
                equal += 1
            else:
                higher += 1
    return {
        "family_size": 82944,
        "distinct_codes": len(distinct),
        "cost_lower": lower,
        "cost_equal": equal,
        "cost_higher": higher,
        "reading": "this family cannot discriminate under an unweighted cost",
    }


def block_pair_counts(aa: str) -> dict[tuple[str, str], int]:
    counts: dict[tuple[str, str], int] = {}
    for i in range(64):
        a = aa[i]
        if a == STOP:
            continue
        for j, _pos, _old, _new in NEIGH[i]:
            b = aa[j]
            if b == STOP or b == a:
                continue
            counts[(a, b)] = counts.get((a, b), 0) + 1
    return counts


def sense_pair_total(aa: str) -> int:
    return sum(1 for i in range(64) if aa[i] != STOP
               for j, _p, _o, _n in NEIGH[i] if aa[j] != STOP)


def swap_rank(aa: str) -> dict:
    base, _ = cost(aa)
    lower = equal = 0
    best = None
    for x, y in itertools.combinations(AMINO, 2):
        code = aa.translate(str.maketrans(x + y, y + x))
        c, _ = cost(code)
        if c < base:
            lower += 1
            if best is None or c < best[0]:
                best = (c, x + "<->" + y)
        elif c == base:
            equal += 1
    return {
        "family_size": 190,
        "cost_lower": lower,
        "cost_equal": equal,
        "best_swap": None if best is None else best[1],
        "best_swap_cost": None if best is None else fq(best[0]),
    }


def sampled_rank(aa: str) -> dict:
    pairs = block_pair_counts(aa)
    total = sense_pair_total(aa)
    items = [(AMINO.index(a), AMINO.index(b), n) for (a, b), n in sorted(pairs.items())]
    pr = [POLAR_TENTHS[a] for a in AMINO]
    base_num = sum(n * (pr[a] - pr[b]) ** 2 for a, b, n in items)
    rng = random.Random(SAMPLE_SEED)
    lower_or_equal = 0
    values = list(pr)
    for _ in range(SAMPLE_SIZE):
        rng.shuffle(values)
        num = 0
        for a, b, n in items:
            d = values[a] - values[b]
            num += n * d * d
        if num <= base_num:
            lower_or_equal += 1
    return {
        "oracle_class": "sampled",
        "seed": SAMPLE_SEED,
        "draws": SAMPLE_SIZE,
        "draws_with_cost_at_most_observed": lower_or_equal,
        "p_value": fq(Fraction(1 + lower_or_equal, 1 + SAMPLE_SIZE)),
        "observed_cost_check": fq(Fraction(base_num, 100 * total)),
    }


# ------------------------------------------------- natural reassignments

def _sum_distribution(dists: list[tuple[dict[int, int], int]]) -> dict[int, Fraction]:
    total = {0: Fraction(1)}
    for dist, n in dists:
        nxt: dict[int, Fraction] = {}
        for t, p in total.items():
            for k, c in dist.items():
                nxt[t + k] = nxt.get(t + k, Fraction(0)) + p * Fraction(c, n)
        total = nxt
    require(sum(total.values()) == 1, "null distribution does not sum to 1")
    return total


def _rank_test(units: list[dict], pool_key: str) -> dict:
    """Sum over units of the number of pool members with strictly lower cost
    than the natural target, against targets drawn uniformly from the pool."""
    observed = 0
    dists = []
    used = 0
    for u in units:
        pool = u[pool_key]
        if u["target"] not in pool or len(pool) < 2:
            continue
        used += 1
        better = {a: sum(1 for b in pool if u["costs"][b] < u["costs"][a]) for a in pool}
        observed += better[u["target"]]
        dist: dict[int, int] = {}
        for a in pool:
            dist[better[a]] = dist.get(better[a], 0) + 1
        dists.append((dist, len(pool)))
    total = _sum_distribution(dists)
    return {
        "units_used": used,
        "smallest_attainable_p_value": fq(total[min(total)]),
        "observed_sum_of_strictly_better": observed,
        "null_mean": fq(sum(t * p for t, p in total.items())),
        "exact_p_value_sum_at_most_observed": fq(sum(p for t, p in total.items() if t <= observed)),
    }


def reassignment_events(tables: dict[int, dict]) -> dict:
    """Natural reassignments relative to the standard code.

    A unit is a set of codons in one box that share the standard meaning, the
    new meaning and the set of tables that carry the change. Units, not
    codons, are ranked, so that one tRNA change is not counted four times."""
    std = tables[1]["aa"]
    std_cost, _ = cost(std)
    groups: dict[tuple, list[int]] = {}
    for tid, tab in sorted(tables.items()):
        for i in range(64):
            if tab["aa"][i] != std[i]:
                groups.setdefault((i, tab["aa"][i]), []).append(tid)
    units_by_key: dict[tuple, list[int]] = {}
    for (i, target), tids in sorted(groups.items()):
        units_by_key.setdefault((i // 4, std[i], target, tuple(tids)), []).append(i)
    units = []
    to_stop = []
    for (box, current, target, tids), codons in sorted(units_by_key.items()):
        row = {"codons": [codon_str(i) for i in codons], "standard": current,
               "reassigned_to": target, "tables": list(tids)}
        if target == STOP:
            to_stop.append(row)
            continue
        reachable = set()
        for i in codons:
            for j, _p, _o, _n in NEIGH[i]:
                if j not in codons and std[j] != STOP and std[j] != current:
                    reachable.add(std[j])
        pool_all = [a for a in AMINO if a != current]
        costs = {}
        for a in pool_all:
            code = list(std)
            for i in codons:
                code[i] = a
            costs[a], _ = cost("".join(code))
        pool_near = sorted(reachable)
        units.append({
            "row": row, "target": target, "costs": costs,
            "pool_all": pool_all, "pool_near": pool_near,
            "from_stop": current == STOP,
        })
        row.update({
            "alternatives": len(pool_all),
            "alternatives_strictly_better": sum(1 for b in pool_all if costs[b] < costs[target]),
            "neighbour_amino_acids": "".join(pool_near),
            "target_is_neighbour_amino_acid": target in reachable,
            "neighbour_alternatives_strictly_better":
                sum(1 for b in pool_near if costs[b] < costs[target]) if target in reachable else None,
            "lowers_cost_vs_standard": costs[target] < std_cost,
        })
    near_hits = sum(1 for u in units if u["target"] in u["pool_near"])
    # exact chance of at least that many neighbour hits under the uniform null
    hit_dist = {0: Fraction(1)}
    for u in units:
        q = Fraction(len(u["pool_near"]), len(u["pool_all"]))
        nxt: dict[int, Fraction] = {}
        for k, pr in hit_dist.items():
            nxt[k] = nxt.get(k, Fraction(0)) + pr * (1 - q)
            nxt[k + 1] = nxt.get(k + 1, Fraction(0)) + pr * q
        hit_dist = nxt
    p_near_tail = sum(pr for k, pr in hit_dist.items() if k >= near_hits)
    sense = [u for u in units if not u["from_stop"]]
    stop = [u for u in units if u["from_stop"]]
    return {
        "units_to_amino_acid": len(units),
        "units": [u["row"] for u in units],
        "units_to_stop_not_ranked": to_stop,
        "units_lowering_cost": sum(1 for u in units if u["row"]["lowers_cost_vs_standard"]),
        "units_whose_target_is_a_neighbour_amino_acid": near_hits,
        "expected_neighbour_hits_under_uniform_null": fq(sum(k * pr for k, pr in hit_dist.items())),
        "exact_chance_of_at_least_that_many_under_uniform_null": fq(p_near_tail),
        "layer_0_any_amino_acid": {
            "null": "target uniform among the other amino acids; units independent",
            "all_units": _rank_test(units, "pool_all"),
            "sense_codon_units": _rank_test(sense, "pool_all"),
            "stop_codon_units": _rank_test(stop, "pool_all"),
        },
        "layer_1_neighbour_amino_acids_only": {
            "null": "target uniform among amino acids one base change away; units independent",
            "all_units": _rank_test(units, "pool_near"),
            "sense_codon_units": _rank_test(sense, "pool_near"),
            "stop_codon_units": _rank_test(stop, "pool_near"),
        },
    }


# -------------------------------------------------------------- lumpability

def pairing_weights(choice: tuple[int, int, int], kappa: Fraction) -> tuple:
    out = []
    for pos in range(3):
        pair_of = {}
        for pair in PAIRINGS[choice[pos]]:
            pair_of[pair[0]] = pair[1]
            pair_of[pair[1]] = pair[0]
        out.append(tuple(tuple(kappa if pair_of[o] == n else Fraction(1) for n in range(4))
                         for o in range(4)))
    return tuple(out)


def lumpability(aa: str, weights: tuple, kappa: Fraction) -> tuple[Fraction, Fraction, int]:
    """Codon chain: from codon i move to a single-base neighbour with probability
    proportional to its weight. Lump by the code (stop is one class).
    Returns (largest spread, sum of squared deviations, block pairs that vary)."""
    z = 3 * kappa + 6
    classes: dict[str, list[int]] = {}
    for i in range(64):
        classes.setdefault(aa[i], []).append(i)
    syms = sorted(classes)
    idx = {s: k for k, s in enumerate(syms)}
    into = []
    for i in range(64):
        row = [Fraction(0)] * len(syms)
        for j, pos, old, new in NEIGH[i]:
            row[idx[aa[j]]] += weights[pos][old][new] / z
        require(sum(row) == 1, "row of the codon chain does not sum to 1")
        into.append(row)
    worst = Fraction(0)
    ss = Fraction(0)
    varying = 0
    for s in syms:
        members = classes[s]
        for k in range(len(syms)):
            vals = [into[i][k] for i in members]
            spread = max(vals) - min(vals)
            if spread > 0:
                varying += 1
            if spread > worst:
                worst = spread
            mean = sum(vals, Fraction(0)) / len(vals)
            ss += sum(((v - mean) ** 2 for v in vals), Fraction(0))
    return worst, ss, varying


def within_pair_means(aa: str) -> list[dict]:
    """For each position and each pairing: the mean squared polar-requirement
    change over the substitutions inside the pairs. No rate parameter."""
    out = []
    for pos in range(3):
        vals = []
        for k in range(3):
            partner = {}
            for pair in PAIRINGS[k]:
                partner[pair[0]] = pair[1]
                partner[pair[1]] = pair[0]
            num = den = 0
            for i in range(64):
                if aa[i] == STOP:
                    continue
                for j, p, old, new in NEIGH[i]:
                    if p == pos and partner[old] == new and aa[j] != STOP:
                        d = POLAR_TENTHS[aa[i]] - POLAR_TENTHS[aa[j]]
                        num += d * d
                        den += 1
            vals.append(Fraction(num, 100 * den))
        out.append({
            "position": pos + 1,
            "TC_AG": fq(vals[0]), "TA_CG": fq(vals[1]), "TG_CA": fq(vals[2]),
            "chemical_pairing_is_strictly_lowest": vals[0] < vals[1] and vals[0] < vals[2],
        })
    return out


def pairing_scan(aa: str, kappa: Fraction) -> dict:
    rows = []
    for choice in itertools.product(range(3), repeat=3):
        w = pairing_weights(choice, kappa)
        worst, ss, _ = lumpability(aa, w, kappa)
        c, _ = cost(aa, w)
        rows.append((choice, worst, ss, c))
    true = rows[0]
    require(true[0] == (0, 0, 0), "first pairing choice must be the chemical one")
    by_position = []
    for pos in range(3):
        vals = []
        for k in range(3):
            choice = [0, 0, 0]
            choice[pos] = k
            _c, per_pos = cost(aa, pairing_weights(tuple(choice), kappa))
            vals.append(per_pos[pos])
        by_position.append({
            "position": pos + 1,
            "cost_TC_AG": fq(vals[0]), "cost_TA_CG": fq(vals[1]), "cost_TG_CA": fq(vals[2]),
            "chemical_pairing_is_strictly_lowest": vals[0] < vals[1] and vals[0] < vals[2],
        })
    return {
        "by_position": by_position,
        "kappa": fq(kappa),
        "choices": 27,
        "chemical_pairing": {"largest_spread": fq(true[1]), "sum_squares": fq(true[2]),
                             "weighted_cost": fq(true[3])},
        "choices_with_smaller_sum_squares": sum(1 for r in rows if r[2] < true[2]),
        "choices_with_equal_sum_squares": sum(1 for r in rows if r[2] == true[2]) - 1,
        "choices_with_lower_weighted_cost": sum(1 for r in rows if r[3] < true[3]),
        "choices_with_equal_weighted_cost": sum(1 for r in rows if r[3] == true[3]) - 1,
    }


# -------------------------------------------------------------------- main

def build() -> dict:
    raw = GC_PATH.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    require(manifest["entries"]["NCBI_GC"]["sha256"] == digest,
            "data/gc.prt does not match the fetch manifest")
    tables = parse_gc_prt(raw.decode("ascii"))
    std = tables[1]["aa"]
    require(std == "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG",
            "standard code differs from the textbook table")

    uniform = pairing_weights((0, 0, 0), Fraction(1))
    per_table = {}
    for tid, tab in sorted(tables.items()):
        aa = tab["aa"]
        c, by_pos = cost(aa)
        worst, ss, varying = lumpability(aa, uniform, Fraction(1))
        syms = synonymy_symmetries(aa)
        rum = rumer_analysis(aa)
        per_table[str(tid)] = {
            "name": tab["name"],
            "codons_differing_from_standard": sum(1 for i in range(64) if aa[i] != std[i]),
            "structure": table_structure(aa),
            "synonymy_symmetry_count": len(syms),
            "synonymy_symmetries": syms if len(syms) <= 16 else syms[:16] + ["..."],
            "rumer": rum,
            "polar_cost": fq(c),
            "polar_cost_by_position": [fq(x) for x in by_pos],
            "polar_cost_vs_standard": ("lower" if c < cost(std)[0]
                                       else "equal" if c == cost(std)[0] else "higher"),
            "lumpability_uniform": {"largest_spread": fq(worst), "sum_squares": fq(ss),
                                    "block_pairs_that_vary": varying},
        }

    lower_cost_tables = [t for t, v in per_table.items() if v["polar_cost_vs_standard"] == "lower"]
    ss_std = Fraction(per_table["1"]["lumpability_uniform"]["sum_squares"])
    closer = [t for t, v in per_table.items()
              if Fraction(v["lumpability_uniform"]["sum_squares"]) < ss_std]

    payload = {
        "source": {"file": "data/gc.prt", "sha256": digest, "tables": len(tables)},
        "polar_requirement_tenths": dict(sorted(POLAR_TENTHS.items())),
        "tables": per_table,
        "standard_code": {
            "polar_cost": per_table["1"]["polar_cost"],
            "relabelling_orbit": orbit_rank(std),
            "amino_acid_swaps": swap_rank(std),
            "amino_acid_permutations": sampled_rank(std),
            "within_pair_mean_change": within_pair_means(std),
            "pairing_scan": [pairing_scan(std, Fraction(k)) for k in (2, 4)],
        },
        "natural_variants": {
            "tables_with_lower_polar_cost_than_standard": lower_cost_tables,
            "tables_closer_to_lumpable_than_standard": closer,
            "reassignments": reassignment_events(tables),
        },
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")
    return {"payload": payload, "payload_sha256": hashlib.sha256(blob).hexdigest()}


def main(argv: list[str]) -> int:
    try:
        receipt = build()
        text = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
        if "--check" in argv:
            path = Path(argv[argv.index("--check") + 1])
            stored = path.read_text(encoding="ascii")
            require(stored == text, "recomputed receipt differs from " + str(path))
            print("PASS genetic_code_structure payload_sha256=" + receipt["payload_sha256"])
        elif "--write" in argv:
            path = Path(argv[argv.index("--write") + 1])
            path.write_text(text, encoding="ascii")
            print("wrote", path.name, receipt["payload_sha256"])
        else:
            sys.stdout.write(text)
        return 0
    except (CheckFailed, OSError, KeyError, ValueError, IndexError) as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
