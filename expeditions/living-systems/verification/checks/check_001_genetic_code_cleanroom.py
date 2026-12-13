#!/usr/bin/env python3
"""check_001 - clean-room check of the genetic code receipt.

Written by an AI agent, from a written list of definitions only.  The probe
script that produced the receipt was not opened, read or imported.  The only
files read here are

  data/gc.prt                                   (NCBI genetic code tables)
  probes/biology/genetic_code_receipt.json      (read last, only to compare)

Everything is computed twice over in spirit: first against the values the
brief expects (hard-coded below), then against the receipt.

Rules followed: Python 3 standard library only; whole numbers and exact
fractions only (no floats); no bare assert, so the script behaves the same
under  python3 -I -B,  python3 -I -O -B  and  python3 -I -B -W error.

Exit status: 0 if every check passes, 2 if any check fails or the script
has to stop early.
"""

import hashlib
import itertools
import json
import os
import re
import sys
from fractions import Fraction

# --------------------------------------------------------------------------
# small helpers
# --------------------------------------------------------------------------


class CheckError(Exception):
    """Raised when the script cannot go on (bad input, broken invariant)."""


def require(cond, msg):
    """Replacement for assert that still runs under -O."""
    if not cond:
        raise CheckError(msg)


RESULTS = []  # list of (ok, label)


def check(label, ok, detail=""):
    """Record one check and print one line for it."""
    ok = bool(ok)
    RESULTS.append((ok, label))
    line = ("PASS  " if ok else "FAIL  ") + label
    if detail:
        line += "  [" + detail + "]"
    print(line)
    return ok


def info(text):
    print("INFO  " + text)


def mustfail(label, ok, detail=""):
    """A negative control: passes when the altered input was noticed."""
    ok = bool(ok)
    RESULTS.append((ok, "MUSTFAIL " + label))
    line = "MUSTFAIL  " + label + ("  PASS" if ok else "  FAIL")
    if detail:
        line += "  [" + detail + "]"
    print(line)
    return ok


def fr(text):
    """Exact fraction from text such as '136591/26300' or '15'."""
    return Fraction(text)


# --------------------------------------------------------------------------
# fixed definitions from the brief
# --------------------------------------------------------------------------

BASES = "TCAG"
STOP = "*"

# Item 1: polar requirement, in tenths.
PR_TENTHS = {
    "A": 70, "R": 91, "N": 100, "D": 130, "C": 48, "Q": 86, "E": 125,
    "G": 79, "H": 84, "I": 49, "L": 49, "K": 101, "M": 53, "F": 50,
    "P": 66, "S": 75, "T": 66, "W": 52, "Y": 54, "V": 56,
}
AMINO_ACIDS = sorted(PR_TENTHS)

EXPECTED_SHA256 = (
    "2aecbdd09ecc5e0d233c105090a593737298ef93d88f6bc0c1bef26df6051a04"
)
EXPECTED_TABLE_COUNT = 27

# Codons are numbered 0..63 with the first base slowest, order T, C, A, G.
CODONS = [a + b + c for a in BASES for b in BASES for c in BASES]
CODON_INDEX = {name: i for i, name in enumerate(CODONS)}


def bases_of(i):
    """Base numbers (0..3) at the three positions of codon number i."""
    return (i >> 4, (i >> 2) & 3, i & 3)


def codon_number(b):
    return 16 * b[0] + 4 * b[1] + b[2]


# All ordered pairs (codon, codon') that differ at exactly one position,
# together with the position at which they differ.  64 * 9 = 576 of them.
ORDERED_PAIRS = []          # (i, j)
ORDERED_PAIRS_POS = []      # (i, j, position 0..2)
NEIGHBOURS = [[] for _ in range(64)]
for _i in range(64):
    _b = bases_of(_i)
    for _pos in range(3):
        for _new in range(4):
            if _new != _b[_pos]:
                _c = list(_b)
                _c[_pos] = _new
                _j = codon_number(_c)
                ORDERED_PAIRS.append((_i, _j))
                ORDERED_PAIRS_POS.append((_i, _j, _pos))
                NEIGHBOURS[_i].append(_j)

# The 24 permutations of the four bases.  p[k] is the base number that base
# number k is sent to.  The label of p lists the images of T, C, A, G.
PERMS = list(itertools.permutations(range(4)))
POSITION_PERMS = list(itertools.permutations(range(3)))


def perm_label(p):
    return "".join(BASES[p[k]] for k in range(4))


# The 16 boxes: codons sharing the first two bases.
BOXES = [(a, b) for a in range(4) for b in range(4)]


def box_label(box):
    return BASES[box[0]] + BASES[box[1]]


# --------------------------------------------------------------------------
# reading the table file
# --------------------------------------------------------------------------


def read_tables(path):
    """Return (sha256 hex, {table id: 64-letter string in our codon order})."""
    with open(path, "rb") as handle:
        raw = handle.read()
    digest = hashlib.sha256(raw).hexdigest()
    text = raw.decode("ascii")

    re_id = re.compile(r'^\s*id\s+(\d+)\s*,?\s*$')
    re_aa = re.compile(r'^\s*ncbieaa\s+"([^"]*)"\s*,?\s*$')
    re_base = re.compile(r'^\s*--\s*Base([123])\s+([A-Z]+)\s*$')

    tables = {}
    cur_id = None
    cur_aa = None
    cur_bases = {}
    for line in text.splitlines():
        m = re_id.match(line)
        if m:
            require(cur_id is None,
                    "table id %s seen before table %s was complete"
                    % (m.group(1), cur_id))
            cur_id = int(m.group(1))
            cur_aa = None
            cur_bases = {}
            continue
        m = re_aa.match(line)
        if m:
            require(cur_id is not None, "ncbieaa line outside a table")
            require(cur_aa is None, "two ncbieaa lines in table %s" % cur_id)
            cur_aa = m.group(1)
            continue
        m = re_base.match(line)
        if m:
            require(cur_id is not None, "Base line outside a table")
            cur_bases[int(m.group(1))] = m.group(2)
            if len(cur_bases) == 3:
                require(cur_aa is not None,
                        "table %s has no ncbieaa line" % cur_id)
                require(len(cur_aa) == 64,
                        "table %s: ncbieaa is not 64 letters" % cur_id)
                for k in (1, 2, 3):
                    require(len(cur_bases[k]) == 64,
                            "table %s: Base%d is not 64 letters" % (cur_id, k))
                # Put the letters into our own codon order using the base
                # lines of the file, rather than trusting the file order.
                code = [None] * 64
                for col in range(64):
                    name = (cur_bases[1][col] + cur_bases[2][col]
                            + cur_bases[3][col])
                    require(name in CODON_INDEX,
                            "table %s: odd codon %r" % (cur_id, name))
                    idx = CODON_INDEX[name]
                    require(code[idx] is None,
                            "table %s: codon %s listed twice" % (cur_id, name))
                    code[idx] = cur_aa[col]
                require(all(x is not None for x in code),
                        "table %s: a codon is missing" % cur_id)
                for letter in code:
                    require(letter == STOP or letter in PR_TENTHS,
                            "table %s: unknown letter %r" % (cur_id, letter))
                require(cur_id not in tables,
                        "table id %s appears twice" % cur_id)
                tables[cur_id] = "".join(code)
                cur_id = None
                cur_aa = None
                cur_bases = {}
    require(cur_id is None, "file ended inside table %s" % cur_id)
    return digest, tables


# --------------------------------------------------------------------------
# item 2: polar cost
# --------------------------------------------------------------------------


def polar_cost(code, pr=PR_TENTHS):
    """Mean of (PR difference)^2 over ordered one-base changes between two
    amino-acid codons, in polar-requirement units squared."""
    total = 0
    count = 0
    for i, j in ORDERED_PAIRS:
        a = code[i]
        if a == STOP:
            continue
        b = code[j]
        if b == STOP:
            continue
        d = pr[a] - pr[b]
        total += d * d
        count += 1
    require(count > 0, "no sense-to-sense pairs")
    return Fraction(total, 100 * count)


# --------------------------------------------------------------------------
# items 5 and 6: boxes and the Rumer count
# --------------------------------------------------------------------------


def fourfold_boxes(code):
    out = set()
    for box in BOXES:
        meanings = set(code[codon_number((box[0], box[1], c))]
                       for c in range(4))
        if len(meanings) == 1:
            out.add(box)
    return out


def rumer_exchanges(code):
    """All pairs (p1, p2) of base permutations, applied to the first and
    second letter of the box label, that send the set of four-fold boxes
    exactly onto the set of the other boxes."""
    four = fourfold_boxes(code)
    rest = set(BOXES) - four
    found = []
    for p1 in PERMS:
        for p2 in PERMS:
            image = set((p1[b[0]], p2[b[1]]) for b in four)
            if image == rest:
                found.append((p1, p2))
    return found


# --------------------------------------------------------------------------
# item 7: synonymy symmetries
# --------------------------------------------------------------------------

UNORDERED_CODON_PAIRS = [(c, d) for c in range(64) for d in range(c + 1, 64)]

# For every triple (g1, g2, g3): the list giving, for each codon, the codon
# obtained by applying g_k to the base at position k.
TRIPLES = []
TRIPLE_IMAGES = []
for _g1 in PERMS:
    for _g2 in PERMS:
        for _g3 in PERMS:
            TRIPLES.append((_g1, _g2, _g3))
            TRIPLE_IMAGES.append(
                [16 * _g1[c >> 4] + 4 * _g2[(c >> 2) & 3] + _g3[c & 3]
                 for c in range(64)])


def preserves_synonymy(code, image):
    """True if for every two codons c, c':
    meaning(c) == meaning(c')  exactly when  meaning(g c) == meaning(g c').
    Stop counts as a meaning.  The test is symmetric in c, c' and trivially
    true for c == c', so unordered pairs of different codons are enough."""
    moved = [code[k] for k in image]
    for c, d in UNORDERED_CODON_PAIRS:
        if (code[c] == code[d]) != (moved[c] == moved[d]):
            return False
    return True


def synonymy_symmetries(code):
    return [TRIPLES[n] for n in range(len(TRIPLES))
            if preserves_synonymy(code, TRIPLE_IMAGES[n])]


def triple_label(g):
    return "/".join(perm_label(p) for p in g)


# --------------------------------------------------------------------------
# item 8: within-pair mean change
# --------------------------------------------------------------------------

# The three ways to split the four bases into two pairs.
PAIRINGS = {
    "TC_AG": (frozenset("TC"), frozenset("AG")),
    "TA_CG": (frozenset("TA"), frozenset("CG")),
    "TG_CA": (frozenset("TG"), frozenset("CA")),
}


def within_pair_mean(code, position, pairing, pr=PR_TENTHS):
    total = 0
    count = 0
    for i, j, pos in ORDERED_PAIRS_POS:
        if pos != position:
            continue
        old = BASES[bases_of(i)[pos]]
        new = BASES[bases_of(j)[pos]]
        if not any(old in part and new in part for part in pairing):
            continue
        a = code[i]
        b = code[j]
        if a == STOP or b == STOP:
            continue
        d = pr[a] - pr[b]
        total += d * d
        count += 1
    require(count > 0, "no changes to average")
    return Fraction(total, 100 * count)


# --------------------------------------------------------------------------
# item 9: lumpability of the uniform codon chain
# --------------------------------------------------------------------------


def lumpability(code):
    """Return (sum of squares, largest spread, number of (S,T) with spread>0).

    The chain moves from a codon to each of its 9 one-base neighbours with
    probability 1/9.  Codons are lumped by meaning (stop is one class)."""
    classes = sorted(set(code))
    members = dict((s, [i for i in range(64) if code[i] == s])
                   for s in classes)
    sum_squares = Fraction(0)
    largest = Fraction(0)
    varying = 0
    for s in classes:
        for t in classes:
            values = []
            for i in members[s]:
                hits = sum(1 for j in NEIGHBOURS[i] if code[j] == t)
                values.append(Fraction(hits, 9))
            spread = max(values) - min(values)
            mean = sum(values, Fraction(0)) / len(values)
            sum_squares += sum(((v - mean) ** 2 for v in values), Fraction(0))
            if spread > largest:
                largest = spread
            if spread > 0:
                varying += 1
    return sum_squares, largest, varying


# --------------------------------------------------------------------------
# item 11: natural reassignments
# --------------------------------------------------------------------------


def reassignment_units(tables):
    """Group the codon changes seen in the non-standard tables into units."""
    std = tables[1]
    change_tables = {}  # (codon number, new meaning) -> set of table ids
    for tid in sorted(tables):
        if tid == 1:
            continue
        for i in range(64):
            if tables[tid][i] != std[i]:
                change_tables.setdefault((i, tables[tid][i]), set()).add(tid)
    grouped = {}
    for (i, new), tids in change_tables.items():
        key = (i >> 2, std[i], new, frozenset(tids))
        grouped.setdefault(key, []).append(i)
    units = []
    for (box, old, new, tids), members in grouped.items():
        units.append({
            "codons": sorted(members),
            "standard": old,
            "new": new,
            "tables": sorted(tids),
        })
    units.sort(key=lambda u: (u["codons"], u["new"], u["tables"]))
    return units


def neighbour_amino_acids(std, unit):
    inside = set(unit["codons"])
    out = set()
    for i in unit["codons"]:
        for j in NEIGHBOURS[i]:
            if j in inside:
                continue
            m = std[j]
            if m == STOP or m == unit["standard"]:
                continue
            out.add(m)
    return out


def chance_of_at_least(probabilities, threshold):
    """Exact chance that at least `threshold` of the independent events
    with the given probabilities happen."""
    dist = [Fraction(1)]
    for p in probabilities:
        nxt = [Fraction(0)] * (len(dist) + 1)
        for k, w in enumerate(dist):
            nxt[k] += w * (1 - p)
            nxt[k + 1] += w * p
        dist = nxt
    require(sum(dist, Fraction(0)) == 1, "distribution does not sum to 1")
    return sum(dist[threshold:], Fraction(0))


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(os.path.dirname(here))
    gc_path = os.path.join(root, "data", "gc.prt")
    receipt_path = os.path.join(root, "probes", "biology",
                                "genetic_code_receipt.json")

    # ---------------- input ----------------
    digest, tables = read_tables(gc_path)
    check("input: sha256 of data/gc.prt is the expected one",
          digest == EXPECTED_SHA256, digest)
    check("input: 27 tables parsed", len(tables) == EXPECTED_TABLE_COUNT,
          "ids " + " ".join(str(t) for t in sorted(tables)))
    require(1 in tables, "table 1 missing")
    std = tables[1]
    table_ids = sorted(tables)

    check("item 1: polar requirement table has the 20 amino acids",
          len(PR_TENTHS) == 20
          and set(std) - {STOP} == set(PR_TENTHS))

    # ---------------- item 2 ----------------
    std_cost = polar_cost(std)
    check("item 2: polar cost of the standard code = 136591/26300",
          std_cost == fr("136591/26300"), str(std_cost))

    # ---------------- item 3 ----------------
    swap_costs = {}
    for a, b in itertools.combinations(AMINO_ACIDS, 2):
        swapped = "".join(b if x == a else a if x == b else x for x in std)
        swap_costs[(a, b)] = polar_cost(swapped)
    n_swaps = len(swap_costs)
    n_lower = sum(1 for v in swap_costs.values() if v < std_cost)
    n_equal = sum(1 for v in swap_costs.values() if v == std_cost)
    best_cost = min(swap_costs.values())
    best_pairs = sorted(k for k, v in swap_costs.items() if v == best_cost)
    check("item 3: 190 amino-acid swaps", n_swaps == 190, str(n_swaps))
    check("item 3: 28 swaps give strictly lower cost", n_lower == 28,
          str(n_lower))
    check("item 3: 2 swaps give equal cost", n_equal == 2,
          "%d: %s" % (n_equal, " ".join(
              "%s<->%s" % k for k, v in sorted(swap_costs.items())
              if v == std_cost)))
    check("item 3: the best swap is R<->Y alone, cost 4845/1052",
          best_pairs == [("R", "Y")] and best_cost == fr("4845/1052"),
          "%s cost %s" % (" ".join("%s<->%s" % k for k in best_pairs),
                          best_cost))

    # ---------------- item 4 ----------------
    # Why every cost must be equal: each relabelling is a one-to-one map of
    # the 64 codons that sends codons one base apart to codons one base
    # apart, so the list of (amino acid, amino acid) pairs that the cost
    # averages over is the same list in another order.  It is still
    # computed here for every one of the 82,944 relabellings.
    orbit_equal = 0
    orbit_lower = 0
    orbit_higher = 0
    orbit_total = 0
    triples_equal = 0     # the 13,824 with positions left in place
    distinct = set()
    identity_positions = (0, 1, 2)
    for g1 in PERMS:
        for g2 in PERMS:
            for g3 in PERMS:
                relabelled = [(g1[c >> 4], g2[(c >> 2) & 3], g3[c & 3])
                              for c in range(64)]
                for s in POSITION_PERMS:
                    new = [None] * 64
                    for c in range(64):
                        y = relabelled[c]
                        # position k of the new codon takes the relabelled
                        # base that sat at position s[k]
                        new[16 * y[s[0]] + 4 * y[s[1]] + y[s[2]]] = std[c]
                    cost = polar_cost(new)
                    orbit_total += 1
                    if cost == std_cost:
                        orbit_equal += 1
                        if s == identity_positions:
                            triples_equal += 1
                    elif cost < std_cost:
                        orbit_lower += 1
                    else:
                        orbit_higher += 1
                    distinct.add("".join(new))
    check("item 4: 82,944 relabellings enumerated", orbit_total == 82944,
          str(orbit_total))
    check("item 4: all 13,824 base-only relabellings have equal cost",
          triples_equal == 13824, str(triples_equal))
    check("item 4: all 82,944 relabellings have cost equal to the standard",
          orbit_equal == 82944 and orbit_lower == 0 and orbit_higher == 0,
          "equal %d lower %d higher %d"
          % (orbit_equal, orbit_lower, orbit_higher))
    check("item 4: 41,472 distinct codes among the 82,944",
          len(distinct) == 41472, str(len(distinct)))

    # ---------------- item 5 ----------------
    std_four = fourfold_boxes(std)
    check("item 5: the standard code has 8 four-fold boxes",
          len(std_four) == 8,
          " ".join(box_label(b) for b in sorted(std_four)))

    # ---------------- item 6 ----------------
    std_rumer = rumer_exchanges(std)
    same_both = [p1 for p1, p2 in std_rumer if p1 == p2]
    tg_ca = tuple(BASES.index(x) for x in "GACT")  # T<->G and C<->A
    check("item 6: exactly 8 of the 576 relabellings exchange the two sets",
          len(std_rumer) == 8,
          " ".join(perm_label(a) + "/" + perm_label(b)
                   for a, b in std_rumer))
    check("item 6: exactly one uses the same permutation twice, T<->G C<->A",
          same_both == [tg_ca],
          " ".join(perm_label(p) for p in same_both))
    table_four = dict((t, fourfold_boxes(tables[t])) for t in table_ids)
    table_rumer = dict((t, rumer_exchanges(tables[t])) for t in table_ids)
    like_std = [t for t in table_ids
                if len(table_four[t]) == 8 and len(table_rumer[t]) == 8]
    check("item 6: 19 of the 27 tables (table 1 counted) have 8 and 8",
          len(like_std) == 19 and 1 in like_std,
          "%d: %s" % (len(like_std), " ".join(str(t) for t in like_std)))

    # ---------------- item 7 ----------------
    table_sym = dict((t, synonymy_symmetries(tables[t])) for t in table_ids)
    identity = tuple(range(4))
    third_tc = tuple(BASES.index(x) for x in "CTAG")  # T<->C
    std_sym_expected = [(identity, identity, identity),
                        (identity, identity, third_tc)]
    check("item 7: standard code has exactly 2 synonymy symmetries "
          "(identity; third-position T<->C)",
          sorted(table_sym[1]) == sorted(std_sym_expected),
          " ".join(triple_label(g) for g in table_sym[1]))
    for t in (2, 3, 5, 13):
        require(t in tables, "table %d missing" % t)
        check("item 7: table %d has exactly 4 synonymy symmetries" % t,
              len(table_sym[t]) == 4,
              " ".join(triple_label(g) for g in table_sym[t]))

    # ---------------- item 8 ----------------
    within = {}
    for pos in range(3):
        for name in sorted(PAIRINGS):
            within[(pos, name)] = within_pair_mean(std, pos, PAIRINGS[name])
    expected_within = {
        (0, "TC_AG"): "10837/2900",
        (1, "TC_AG"): "8341/1500",
        (2, "TC_AG"): "2/375",
        (0, "TA_CG"): "15663/2900",
        (0, "TG_CA"): "15963/2900",
    }
    for key in sorted(expected_within):
        check("item 8: within-pair mean, position %d, %s = %s"
              % (key[0] + 1, key[1].replace("_", "|"), expected_within[key]),
              within[key] == fr(expected_within[key]), str(within[key]))
    for pos in range(3):
        check("item 8: position %d, TC|AG is strictly the lowest" % (pos + 1),
              within[(pos, "TC_AG")] < within[(pos, "TA_CG")]
              and within[(pos, "TC_AG")] < within[(pos, "TG_CA")],
              "TC|AG %s  TA|CG %s  TG|CA %s"
              % (within[(pos, "TC_AG")], within[(pos, "TA_CG")],
                 within[(pos, "TG_CA")]))

    # ---------------- item 9 ----------------
    lump = dict((t, lumpability(tables[t])) for t in table_ids)
    check("item 9: standard code has 21 classes",
          len(set(std)) == 21, str(len(set(std))))
    check("item 9: standard code sum of squares = 77/54",
          lump[1][0] == fr("77/54"), str(lump[1][0]))
    check("item 9: standard code largest spread = 1/3",
          lump[1][1] == fr("1/3"), str(lump[1][1]))
    exactly_lumpable = [t for t in table_ids if lump[t][1] == 0]
    check("item 9: no table has every spread equal to zero",
          exactly_lumpable == [],
          "tables with all spreads zero: %s" % (exactly_lumpable or "none"))
    closer = [t for t in table_ids if t != 1 and lump[t][0] < lump[1][0]]
    check("item 9: 18 other tables have a smaller sum of squares",
          len(closer) == 18,
          "%d: %s" % (len(closer), " ".join(str(t) for t in closer)))

    # ---------------- item 10 ----------------
    table_cost = dict((t, polar_cost(tables[t])) for t in table_ids)
    lower_cost = [t for t in table_ids if table_cost[t] < std_cost]
    check("item 10: tables with lower polar cost are 2 3 5 9 13 14 21 25 26",
          lower_cost == [2, 3, 5, 9, 13, 14, 21, 25, 26],
          " ".join(str(t) for t in lower_cost))

    # ---------------- item 11 ----------------
    units = reassignment_units(tables)
    aa_units = [u for u in units if u["new"] != STOP]
    stop_units = [u for u in units if u["new"] == STOP]
    check("item 11: 19 units are reassigned to an amino acid",
          len(aa_units) == 19, str(len(aa_units)))
    check("item 11: 3 units are reassigned to stop",
          len(stop_units) == 3,
          "; ".join("%s %s->* tables %s"
                    % ("+".join(CODONS[i] for i in u["codons"]),
                       u["standard"], u["tables"]) for u in stop_units))

    def lowered(u):
        changed = list(std)
        for i in u["codons"]:
            changed[i] = u["new"]
        return polar_cost(changed) < std_cost

    probs_literal = []   # 19 other amino acids if sense, 20 if stop
    probs_all20 = []     # other reading: always 20
    probs_all19 = []     # other reading: always 19
    for u in aa_units:
        u["neighbours"] = neighbour_amino_acids(std, u)
        u["hit"] = u["new"] in u["neighbours"]
        u["alternatives"] = 20 if u["standard"] == STOP else 19
        u["lowers"] = lowered(u)
        require(u["new"] != u["standard"], "a unit changes nothing")
        probs_literal.append(Fraction(len(u["neighbours"]),
                                      u["alternatives"]))
        probs_all20.append(Fraction(len(u["neighbours"]), 20))
        probs_all19.append(Fraction(len(u["neighbours"]), 19))
    hits = sum(1 for u in aa_units if u["hit"])
    check("item 11: for 16 of the 19 units the new meaning is a neighbour",
          hits == 16,
          "%d; misses: %s" % (hits, "; ".join(
              "%s %s->%s" % ("+".join(CODONS[i] for i in u["codons"]),
                             u["standard"], u["new"])
              for u in aa_units if not u["hit"])))
    expected_hits = sum(probs_literal, Fraction(0))
    chance = chance_of_at_least(probs_literal, 16)
    check("item 11: expected hits under the null = 463/76 "
          "(19 choices if sense, 20 if stop)",
          expected_hits == fr("463/76"), str(expected_hits))
    check("item 11: exact chance of at least 16 hits = "
          "49123327952016423/12907507911160000000000",
          chance == fr("49123327952016423/12907507911160000000000"),
          str(chance))
    info("item 11 other readings of the null, not used: always 20 choices "
         "gives expected hits %s; always 19 gives %s"
         % (sum(probs_all20, Fraction(0)), sum(probs_all19, Fraction(0))))
    n_lowering = sum(1 for u in aa_units if u["lowers"])
    check("item 11: 8 of the 19 amino-acid units lower the polar cost",
          n_lowering == 8, str(n_lowering))
    for u in stop_units:
        u["lowers"] = lowered(u)
    info("item 11: of the 3 units reassigned to stop, %d lower the polar "
         "cost (not counted in the 8)"
         % sum(1 for u in stop_units if u["lowers"]))

    # ---------------- must-fail tests ----------------
    # (a) one changed letter in the standard code: TTT now means L.
    bad = list(std)
    require(bad[CODON_INDEX["TTT"]] == "F", "TTT is not F in table 1")
    bad[CODON_INDEX["TTT"]] = "L"
    bad = "".join(bad)
    bad_cost = polar_cost(bad)
    bad_sym = len(synonymy_symmetries(bad))
    bad_four = len(fourfold_boxes(bad))
    mustfail("(a) one changed letter (TTT=L): polar cost is no longer "
             "136591/26300",
             bad_cost != fr("136591/26300"), str(bad_cost))
    mustfail("(a) one changed letter (TTT=L): symmetry count or box count "
             "changes",
             bad_sym != len(table_sym[1]) or bad_four != len(std_four),
             "symmetries %d (was %d), four-fold boxes %d (was %d)"
             % (bad_sym, len(table_sym[1]), bad_four, len(std_four)))
    # (b) one polar value moved by one tenth.
    pr_bad = dict(PR_TENTHS)
    pr_bad["A"] += 1
    pr_bad_cost = polar_cost(std, pr_bad)
    mustfail("(b) polar requirement of A moved by one tenth: cost changes",
             pr_bad_cost != std_cost, str(pr_bad_cost))
    # (c) a code that is exactly lumpable by construction: the meaning
    # depends only on the first base.
    toy = "".join("ACDE"[i >> 4] for i in range(64))
    toy_lump = lumpability(toy)
    mustfail("(c) first-base-only code is exactly lumpable: sum of squares "
             "0, largest spread 0",
             toy_lump[0] == 0 and toy_lump[1] == 0,
             "sum of squares %s, largest spread %s"
             % (toy_lump[0], toy_lump[1]))
    mustfail("(c) the standard code is not: sum of squares is not 0",
             lump[1][0] != 0, str(lump[1][0]))
    # (d) the Rumer count notices a broken four-fold box (GGG=W).
    bad2 = list(std)
    bad2[CODON_INDEX["GGG"]] = "W"
    mustfail("(d) one broken four-fold box (GGG=W): the count of 8 "
             "exchanging relabellings is lost",
             len(rumer_exchanges(bad2)) != 8,
             "%d four-fold boxes, %d exchanging relabellings"
             % (len(fourfold_boxes(bad2)), len(rumer_exchanges(bad2))))

    # ---------------- compare with the receipt ----------------
    # Lists whose order carries no meaning (codons of a unit, tables, lists
    # of relabellings) are sorted on both sides before comparing.
    with open(receipt_path, "r", encoding="utf-8") as handle:
        receipt = json.load(handle)
    require(isinstance(receipt, dict) and "payload" in receipt,
            "receipt has no payload")
    pay = receipt["payload"]

    def same(label, mine, theirs):
        return check("receipt: " + label, mine == theirs,
                     "mine %s | receipt %s" % (mine, theirs)
                     if mine != theirs else "")

    same("polar_requirement_tenths", PR_TENTHS,
         pay["polar_requirement_tenths"])
    same("source sha256", digest, pay["source"]["sha256"])
    same("source table count", len(tables), pay["source"]["tables"])
    same("table ids", table_ids, sorted(int(k) for k in pay["tables"]))

    sc = pay["standard_code"]
    same("standard polar_cost", std_cost, fr(sc["polar_cost"]))
    sw = sc["amino_acid_swaps"]
    same("amino_acid_swaps",
         (n_swaps, n_lower, n_equal,
          "<->".join(best_pairs[0]) if len(best_pairs) == 1 else best_pairs,
          best_cost),
         (sw["family_size"], sw["cost_lower"], sw["cost_equal"],
          sw["best_swap"], fr(sw["best_swap_cost"])))
    ro = sc["relabelling_orbit"]
    same("relabelling_orbit",
         (orbit_total, orbit_equal, orbit_lower, orbit_higher, len(distinct)),
         (ro["family_size"], ro["cost_equal"], ro["cost_lower"],
          ro["cost_higher"], ro["distinct_codes"]))
    mine_within = []
    theirs_within = []
    for pos in range(3):
        mine_within.append((
            pos + 1, within[(pos, "TC_AG")], within[(pos, "TA_CG")],
            within[(pos, "TG_CA")],
            within[(pos, "TC_AG")] < within[(pos, "TA_CG")]
            and within[(pos, "TC_AG")] < within[(pos, "TG_CA")]))
    for row in sc["within_pair_mean_change"]:
        theirs_within.append((
            row["position"], fr(row["TC_AG"]), fr(row["TA_CG"]),
            fr(row["TG_CA"]), row["chemical_pairing_is_strictly_lowest"]))
    same("within_pair_mean_change, all 9 values and 3 flags",
         mine_within, sorted(theirs_within))

    def per_table(label, mine_of, theirs_of):
        wrong = []
        for t in table_ids:
            entry = pay["tables"][str(t)]
            a = mine_of(t)
            b = theirs_of(entry)
            if a != b:
                wrong.append("table %d: mine %s | receipt %s" % (t, a, b))
        return check("receipt: all 27 tables, " + label, not wrong,
                     "; ".join(wrong))

    per_table("polar_cost",
              lambda t: table_cost[t],
              lambda e: fr(e["polar_cost"]))
    per_table("polar_cost_vs_standard",
              lambda t: ("lower" if table_cost[t] < std_cost else
                         "equal" if table_cost[t] == std_cost else "higher"),
              lambda e: e["polar_cost_vs_standard"])
    per_table("codons_differing_from_standard",
              lambda t: sum(1 for i in range(64) if tables[t][i] != std[i]),
              lambda e: e["codons_differing_from_standard"])
    per_table("fourfold_box_count and fourfold_boxes",
              lambda t: (len(table_four[t]),
                         sorted(box_label(b) for b in table_four[t])),
              lambda e: (e["rumer"]["fourfold_box_count"],
                         sorted(e["structure"]["fourfold_boxes"])))
    per_table("relabellings_exchanging_fourfold_with_rest",
              lambda t: sorted(perm_label(a) + "/" + perm_label(b)
                               for a, b in table_rumer[t]),
              lambda e: sorted(
                  e["rumer"]["relabellings_exchanging_fourfold_with_rest"]))
    per_table("of_which_same_permutation_at_both_positions",
              lambda t: sorted(perm_label(a) + "/" + perm_label(b)
                               for a, b in table_rumer[t] if a == b),
              lambda e: sorted(
                  e["rumer"]["of_which_same_permutation_at_both_positions"]))
    receipt_like_std = sorted(
        int(k) for k, e in pay["tables"].items()
        if e["rumer"]["fourfold_box_count"] == 8
        and len(e["rumer"]["relabellings_exchanging_fourfold_with_rest"]) == 8)
    same("tables with 8 four-fold boxes and 8 exchanging relabellings "
         "(19, table 1 counted)",
         like_std, receipt_like_std)
    per_table("synonymy_symmetry_count and synonymy_symmetries",
              lambda t: (len(table_sym[t]),
                         sorted(triple_label(g) for g in table_sym[t])),
              lambda e: (e["synonymy_symmetry_count"],
                         sorted(e["synonymy_symmetries"])))
    per_table("lumpability sum_squares",
              lambda t: lump[t][0],
              lambda e: fr(e["lumpability_uniform"]["sum_squares"]))
    per_table("lumpability largest_spread",
              lambda t: lump[t][1],
              lambda e: fr(e["lumpability_uniform"]["largest_spread"]))
    per_table("lumpability block_pairs_that_vary "
              "(read as: class pairs with spread above zero)",
              lambda t: lump[t][2],
              lambda e: e["lumpability_uniform"]["block_pairs_that_vary"])

    nv = pay["natural_variants"]
    same("tables_closer_to_lumpable_than_standard", closer,
         sorted(int(x) for x in nv["tables_closer_to_lumpable_than_standard"]))
    same("tables_with_lower_polar_cost_than_standard", lower_cost,
         sorted(int(x)
                for x in nv["tables_with_lower_polar_cost_than_standard"]))
    ra = nv["reassignments"]
    same("reassignment counts (to amino acid, to stop, neighbour hits, "
         "lowering cost)",
         (len(aa_units), len(stop_units), hits, n_lowering),
         (ra["units_to_amino_acid"], len(ra["units_to_stop_not_ranked"]),
          ra["units_whose_target_is_a_neighbour_amino_acid"],
          ra["units_lowering_cost"]))
    same("expected_neighbour_hits_under_uniform_null", expected_hits,
         fr(ra["expected_neighbour_hits_under_uniform_null"]))
    same("exact_chance_of_at_least_that_many_under_uniform_null", chance,
         fr(ra["exact_chance_of_at_least_that_many_under_uniform_null"]))
    mine_units = sorted(
        (tuple(sorted(CODONS[i] for i in u["codons"])), u["standard"],
         u["new"],
         tuple(u["tables"]), "".join(sorted(u["neighbours"])), u["hit"],
         u["alternatives"], u["lowers"])
        for u in aa_units)
    theirs_units = sorted(
        (tuple(sorted(u["codons"])), u["standard"], u["reassigned_to"],
         tuple(sorted(u["tables"])), "".join(sorted(u["neighbour_amino_acids"])),
         u["target_is_neighbour_amino_acid"], u["alternatives"],
         u["lowers_cost_vs_standard"])
        for u in ra["units"])
    same("the 19 amino-acid units, field by field (codons, standard, new, "
         "tables, neighbours, hit, choices, lowers cost)",
         mine_units, theirs_units)
    mine_stop = sorted(
        (tuple(sorted(CODONS[i] for i in u["codons"])), u["standard"],
         u["new"], tuple(u["tables"])) for u in stop_units)
    theirs_stop = sorted(
        (tuple(sorted(u["codons"])), u["standard"], u["reassigned_to"],
         tuple(sorted(u["tables"]))) for u in ra["units_to_stop_not_ranked"])
    same("the 3 units reassigned to stop", mine_stop, theirs_stop)

    # (e) the comparison itself can fail: a receipt value altered in memory
    # must not compare equal.
    altered = fr(sc["polar_cost"]) + Fraction(1, 26300)
    mustfail("(e) receipt polar cost altered by 1/26300 is seen as "
             "different",
             altered != std_cost, "altered %s vs mine %s"
             % (altered, std_cost))

    # ---------------- summary ----------------
    failed = [label for ok, label in RESULTS if not ok]
    print("SUMMARY  %d checks, %d failed" % (len(RESULTS), len(failed)))
    return 0 if not failed else 2


if __name__ == "__main__":
    try:
        status = main()
    except CheckError as err:
        print("FAIL  stopped early: %s" % err)
        status = 2
    sys.exit(status)
