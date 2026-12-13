#!/usr/bin/env python3
"""check_003: clean-room verifier for PREREG-002 (nestedness of mutualistic webs).

Written by an AI agent. Not reviewed by a person.

Independence: this file was written from the plan text
(preregistrations/PREREG-002-mutualistic-webs.md, including Amendment 1) and
the downloaded Web of Life files only. It does not import, open or read any
.py file under probes/. The JSON receipt under probes/ is read as data, for
comparison only, and only after this script's own NODF values and its own
null-model p-values for every kept network exist.

House rules followed here:
  * Python 3 standard library only.
  * Every quantity that decides a result is an int or a fractions.Fraction.
    No float is used anywhere (timing uses integer ns; decimals that are
    printed for the reader are made by integer division).
  * No bare assert: require(cond, msg) raises in every interpreter mode.
  * Data files are parsed as untrusted bytes; nothing in data/ is executed.
    Run as:  python3 -I -B <this file> [--draws N] [--seed TEXT]
  * One line per check, PASS or FAIL. Exit status 2 on any FAIL.

What is deterministic and must match the receipt exactly: file hashes, the
kept-network list, rows/cols/links, NODF as a rational, the binomial tail
numbers, and the receipt's own counts recomputed from its own p-values.

What is sampled: null-model p-values. This script uses its own seeds
(random.Random(SEED + "|" + network + "|" + sampler)), so its p-values differ
from the receipt's by Monte Carlo noise. They are compared at the level of
the predictions W1-W3 (hit or miss), and per-network disagreements in the
"p <= 1/20" classification are printed as INFO with a count.

Readings of the plan used where its text leaves a choice (each is printed on
a line that starts with READING):
  R1  rows = distinct `species1` values (plants), columns = distinct
      `species2` values (animals). NODF does not depend on this choice; the
      trade count T = max(100, 5 * rows) does.
  R2  species names are compared verbatim (no trimming, no case folding).
  R3  "a link is any positive weight": `connection_strength` is a decimal
      string; it is positive when it has no minus sign and a non-zero digit.
  R4  NODF denominator = C(rows,2) + C(cols,2), i.e. all row pairs and all
      column pairs, including pairs that score 0 because of equal degrees.
  R5  in an N1 draw a row or column may be empty. It stays in the matrix;
      any pair that contains it scores 0 (the plan asks for k_j > 0) and
      still counts in the denominator.
  R6  N1 draw = a uniform random subset of `links` cells (the positions of
      the ones after a uniform shuffle of the cells).
  R7  curveball "trade" (Strona et al. 2014): two distinct rows chosen
      uniformly; the columns that only one of the two holds are pooled and
      dealt back uniformly at random, each row keeping its degree. A trade
      in which nothing can move still counts as a trade (the plan's K3 says
      a frozen chain "cannot move", which only makes sense on this reading).
  R8  N2 chain: 10*T trades of burn-in, then draw k is taken after
      (10 + k) * T trades, k = 1..m.
  R9  "at least 60%" = 5*count >= 3*n; "at most 15%" = 20*count <= 3*n.
  R10 a name is "answered with the empty-set text" when its file starts with
      `sql query result in an Empty set` (after leading white space).

The sampler-bias audit (section E) asks whether the W3 result ("many
networks are LESS nested than fixed-degree chance") could be made by the
curveball chain rather than by the data:
  E1  exact: on a small class of matrices with fixed degrees, the one-trade
      transition matrix of the curveball chain as read in R7 is symmetric
      and connected, so its stationary law is uniform. A variant that
      counts only productive trades is not uniform (must-fail).
  E2  sampled: the code of both samplers visits that class uniformly.
  E3  an independent sampler (checkerboard swaps: two random links, swap
      their columns when that keeps a 0/1 matrix; every attempt counts) is
      run on every kept network and W2/W3 are scored again from it.
  E4  an exactly valid test (Besag and Clifford 1989, parallel method):
      K trades back from the data to a hub, then m independent K-trade
      chains from the hub. Under the null the data and the m draws are
      exchangeable whatever K is, so short burn-in cannot inflate the
      false-alarm rate of this test. Run on the networks any sampler
      flagged as low (K = 5*T; networks outside that set count as not
      flagged, which can only lower the count).
  E5  diagnostics: lag-1 autocorrelation of the NODF series of each chain,
      share of draws equal to the data, null means compared across
      samplers.
  E6  the receipt's per-network p-values against this script's, over all
      kept networks: a sampler in the receipt that leaned towards more or
      less nested matrices would show as a one-sided shift.
"""

import argparse
import csv
import hashlib
import io
import itertools
import json
import os
import random
import re
import sys
import time
from fractions import Fraction
from math import comb, isqrt, lcm

# --------------------------------------------------------------------------
# plumbing
# --------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PLAN = os.path.join(ROOT, "preregistrations", "PREREG-002-mutualistic-webs.md")
MANIFEST = os.path.join(ROOT, "manifests", "fetch_manifest.json")
DATA_DIR = os.path.join(ROOT, "data")
INDEX = os.path.join(DATA_DIR, "wol_network_info.csv")
RECEIPT = os.path.join(ROOT, "probes", "biology", "mutualistic_webs_receipt.json")

MAX_BYTES = 32 * 1024 * 1024  # refuse absurd inputs
MAX_SIDE = 60
MIN_SIDE = 5
ONE_20 = Fraction(1, 20)
EMPTY_SET_TEXT = b"sql query result in an Empty set"

FAILS = []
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
    sys.stdout.flush()
    if not ok:
        FAILS.append(name)
    return ok


def mustfail(name, cond, detail=""):
    """A control with a known answer. cond = the instrument gave that answer."""
    NCHECK[0] += 1
    ok = bool(cond)
    line = "MUSTFAIL " + name + (" PASS" if ok else " FAIL")
    if detail:
        line += " :: " + detail
    print(line)
    sys.stdout.flush()
    if not ok:
        FAILS.append("MUSTFAIL " + name)
    return ok


def note(tag, text):
    print(tag + " " + text)
    sys.stdout.flush()


def fr(x):
    """Fraction or int -> 'p/q' text."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def dec(x, places=4):
    """Fraction -> decimal text, rounded half up, by integer division only."""
    x = Fraction(x)
    sign = "-" if x < 0 else ""
    x = abs(x)
    scaled = (2 * x.numerator * 10 ** places + x.denominator) // (2 * x.denominator)
    digits = str(scaled).rjust(places + 1, "0")
    return sign + digits[:-places] + "." + digits[-places:]


def ms_since(t0):
    return (time.perf_counter_ns() - t0) // 1000000


def read_bytes(path):
    size = os.path.getsize(path)
    require(size <= MAX_BYTES, "file too large: " + path)
    with open(path, "rb") as fh:
        data = fh.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, "file too large: " + path)
    return data


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


def parse_fraction_text(text):
    """'p/q' or 'p' (non-negative integers) -> Fraction. Anything else raises."""
    require(isinstance(text, str), "fraction text is not a string")
    m = re.fullmatch(r"(\d+)(?:/(\d+))?", text)
    require(m is not None, "not a fraction string: %r" % (text[:60],))
    num = int(m.group(1))
    den = int(m.group(2)) if m.group(2) is not None else 1
    require(den > 0, "zero denominator in fraction string")
    return Fraction(num, den)


# --------------------------------------------------------------------------
# parsing (untrusted input)
# --------------------------------------------------------------------------

NAME_RE = re.compile(r"[A-Za-z0-9_]{1,64}")
WEIGHT_RE = re.compile(r"([+-]?)((?:\d+(?:\.\d*)?)|(?:\.\d+))(?:[eE][+-]?\d+)?")


def weight_is_positive(value):
    """R3. Returns True/False for a well-formed decimal, None if malformed."""
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return value > 0
    if not isinstance(value, str):
        return None
    m = WEIGHT_RE.fullmatch(value.strip())
    if m is None:
        return None
    if m.group(1) == "-":
        return False
    return any(ch in "123456789" for ch in m.group(2))


def reject_constant(text):
    raise CheckError("JSON constant not allowed: " + text)


def parse_index(raw):
    text = raw.decode("utf-8")
    reader = csv.reader(io.StringIO(text, newline=""))
    header = next(reader)
    require("network_name" in header, "index has no network_name column")
    col = header.index("network_name")
    names = []
    for row in reader:
        if not row:
            continue
        require(len(row) > col, "short index row")
        names.append(row[col])
    return names


def parse_network(name, raw):
    """Returns ("nodata", None, info) or ("ok", net, info).

    net = dict(rows=R, cols=C, links=L, masks=[int]*R) where bit c of
    masks[r] says that row r (a species1) and column c (a species2) are
    linked. Rows and columns are numbered by first appearance in the file.
    """
    info = {"records": 0, "nonpositive": 0, "malformed": 0, "foreign": 0,
            "duplicates": 0, "whitespace_or_case_collisions": 0}
    if raw.lstrip().startswith(EMPTY_SET_TEXT):
        return "nodata", None, info
    text = raw.decode("utf-8")
    doc = json.loads(text, parse_float=str, parse_constant=reject_constant)
    require(isinstance(doc, list), name + ": top level is not a list")
    row_of = {}
    col_of = {}
    cells = set()
    for rec in doc:
        require(isinstance(rec, dict), name + ": record is not an object")
        info["records"] += 1
        s1 = rec.get("species1")
        s2 = rec.get("species2")
        require(isinstance(s1, str) and isinstance(s2, str),
                name + ": species name is not a string")
        if rec.get("network_name") != name:
            info["foreign"] += 1
            continue
        pos = weight_is_positive(rec.get("connection_strength"))
        if pos is None:
            info["malformed"] += 1
            continue
        if not pos:
            info["nonpositive"] += 1
            continue
        if s1 not in row_of:
            row_of[s1] = len(row_of)
        if s2 not in col_of:
            col_of[s2] = len(col_of)
        cell = (row_of[s1], col_of[s2])
        if cell in cells:
            info["duplicates"] += 1
        cells.add(cell)
    for table in (row_of, col_of):
        folded = set(" ".join(k.split()).casefold() for k in table)
        info["whitespace_or_case_collisions"] += len(table) - len(folded)
    n_rows = len(row_of)
    n_cols = len(col_of)
    masks = [0] * n_rows
    for (r, c) in cells:
        masks[r] |= 1 << c
    net = {"rows": n_rows, "cols": n_cols, "links": len(cells), "masks": masks}
    return "ok", net, info


def inclusion(net):
    """The plan's rule. Returns 'kept', 'size', 'empty' or 'full'."""
    if net["links"] == 0:
        return "empty"
    if not (MIN_SIDE <= net["rows"] <= MAX_SIDE and MIN_SIDE <= net["cols"] <= MAX_SIDE):
        return "size"
    if net["links"] == net["rows"] * net["cols"]:
        return "full"
    return "kept"


# --------------------------------------------------------------------------
# NODF
# --------------------------------------------------------------------------

def nodf_reference(matrix):
    """NODF straight from the plan's words, on a list of 0/1 rows, exact.

    For two rows with degrees k_i > k_j > 0 the pair scores shared / k_j; a
    pair with equal degrees scores 0 (and so does a pair with an empty
    line, R5). Columns the same way. The sum is divided by the number of
    row pairs plus the number of column pairs (R4). No factor of 100.
    """
    n_rows = len(matrix)
    n_cols = len(matrix[0])
    columns = [[matrix[r][c] for r in range(n_rows)] for c in range(n_cols)]
    total = Fraction(0)
    pairs = 0
    for lines in (matrix, columns):
        degs = [sum(line) for line in lines]
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                pairs += 1
                lo = min(degs[i], degs[j])
                if degs[i] == degs[j] or lo == 0:
                    continue
                shared = sum(a * b for a, b in zip(lines[i], lines[j]))
                total += Fraction(shared, lo)
    require(pairs > 0, "NODF of a matrix with no pairs")
    return total / pairs


BIG = 1
for _k in range(1, MAX_SIDE + 1):
    BIG = lcm(BIG, _k)
INV = [0] + [BIG // _k for _k in range(1, MAX_SIDE + 1)]  # INV[k] = BIG / k, exact


def side_scaled(masks):
    """BIG * (sum of pair scores) for one side, as an int (second, fast route)."""
    items = sorted(((m.bit_count(), m) for m in masks), reverse=True)
    total = 0
    n = len(items)
    for a in range(n - 1):
        ka, ma = items[a]
        for b in range(a + 1, n):
            kb, mb = items[b]
            if kb != ka and kb:
                total += (ma & mb).bit_count() * INV[kb]
    return total


def transpose(masks, n_cols):
    cols = [0] * n_cols
    bit = 1
    for r in masks:
        while r:
            low = r & -r
            cols[low.bit_length() - 1] |= bit
            r ^= low
        bit <<= 1
    return cols


def nodf_scaled(masks, n_cols):
    """BIG * (sum of all pair scores). NODF = this / (BIG * pairs)."""
    return side_scaled(masks) + side_scaled(transpose(masks, n_cols))


def pair_count(n_rows, n_cols):
    return comb(n_rows, 2) + comb(n_cols, 2)


def nodf_fast(masks, n_cols):
    require(len(masks) <= MAX_SIDE and n_cols <= MAX_SIDE, "matrix too large for INV table")
    return Fraction(nodf_scaled(masks, n_cols), BIG * pair_count(len(masks), n_cols))


def masks_to_matrix(masks, n_cols):
    return [[(m >> c) & 1 for c in range(n_cols)] for m in masks]


def matrix_to_masks(matrix):
    out = []
    for row in matrix:
        m = 0
        for c, v in enumerate(row):
            if v:
                m |= 1 << c
        out.append(m)
    return out


# --------------------------------------------------------------------------
# samplers
# --------------------------------------------------------------------------

def n1_draws(n_rows, n_cols, links, m, rng):
    """N1 (R6): `links` cells chosen uniformly; returns the m scaled NODFs."""
    out = []
    cells = range(n_rows * n_cols)
    for _ in range(m):
        rows = [0] * n_rows
        cols = [0] * n_cols
        for cell in rng.sample(cells, links):
            r, c = divmod(cell, n_cols)
            rows[r] |= 1 << c
            cols[c] |= 1 << r
        out.append(side_scaled(rows) + side_scaled(cols))
    return out


def curveball_run(rows, n_trades, rng):
    """n_trades curveball trades on the row masks, in place (R7)."""
    n = len(rows)
    randrange = rng.randrange
    sample = rng.sample
    for _ in range(n_trades):
        i = randrange(n)
        j = randrange(n - 1)
        if j >= i:
            j += 1
        ri = rows[i]
        rj = rows[j]
        common = ri & rj
        ui = ri ^ common
        uj = rj ^ common
        if not ui or not uj:
            continue  # nothing can move; the trade still counts
        union = ui | uj
        pool = []
        x = union
        while x:
            low = x & -x
            pool.append(low)
            x ^= low
        new_i = 0
        for b in sample(pool, ui.bit_count()):
            new_i |= b
        rows[i] = common | new_i
        rows[j] = common | (union ^ new_i)


def curveball_run_productive_only(rows, n_trades, rng):
    """A WRONG variant kept for a must-fail control: a trade is counted only
    when both rows hold something the other lacks. Its stationary law is
    proportional to the number of such row pairs, not uniform."""
    n = len(rows)
    for _ in range(n_trades):
        tries = 0
        while True:
            tries += 1
            require(tries < 100000, "productive-only variant found no tradeable pair")
            i = rng.randrange(n)
            j = rng.randrange(n - 1)
            if j >= i:
                j += 1
            common = rows[i] & rows[j]
            ui = rows[i] ^ common
            uj = rows[j] ^ common
            if ui and uj:
                break
        union = ui | uj
        pool = []
        x = union
        while x:
            low = x & -x
            pool.append(low)
            x ^= low
        new_i = 0
        for b in rng.sample(pool, ui.bit_count()):
            new_i |= b
        rows[i] = common | new_i
        rows[j] = common | (union ^ new_i)


def trades_per_draw(n_rows):
    return max(100, 5 * n_rows)


def n2_curveball(masks, n_cols, m, rng):
    """N2 as the plan describes it (R8). Returns (scaled NODFs, draws != data)."""
    t = trades_per_draw(len(masks))
    rows = list(masks)
    curveball_run(rows, 10 * t, rng)
    out = []
    differ = 0
    for _ in range(m):
        curveball_run(rows, t, rng)
        out.append(nodf_scaled(rows, n_cols))
        if rows != masks:
            differ += 1
    return out, differ


BC_TRADES = 5  # times T


def n2_besag_clifford(masks, n_cols, m, rng):
    """E4. K = BC_TRADES*T trades from the data to a hub, then m independent
    K-trade chains from the hub. The curveball kernel is symmetric (E1), so
    under the null (data uniform on its degree class) the data and the m
    draws are exchangeable given the hub, for any K: K only sets the power
    of the test, never its false-alarm rate."""
    k = BC_TRADES * trades_per_draw(len(masks))
    hub = list(masks)
    curveball_run(hub, k, rng)
    out = []
    for _ in range(m):
        rows = list(hub)
        curveball_run(rows, k, rng)
        out.append(nodf_scaled(rows, n_cols))
    return out


def edge_list(masks, n_cols):
    return [(r, c) for r in range(len(masks)) for c in range(n_cols) if (masks[r] >> c) & 1]


def swap_run(rows, edges, n_attempts, rng):
    """n_attempts checkerboard-swap attempts, in place. Two links (r1,c1),
    (r2,c2) are chosen uniformly with replacement; when r1 != r2, c1 != c2
    and cells (r1,c2), (r2,c1) are empty the links become (r1,c2), (r2,c1).
    Every attempt counts, so the kernel is symmetric. Returns accepted."""
    n = len(edges)
    randrange = rng.randrange
    accepted = 0
    for _ in range(n_attempts):
        a = randrange(n)
        b = randrange(n)
        r1, c1 = edges[a]
        r2, c2 = edges[b]
        if r1 == r2 or c1 == c2:
            continue
        if (rows[r1] >> c2) & 1 or (rows[r2] >> c1) & 1:
            continue
        flip = (1 << c1) | (1 << c2)
        rows[r1] ^= flip
        rows[r2] ^= flip
        edges[a] = (r1, c2)
        edges[b] = (r2, c1)
        accepted += 1
    return accepted


SWAP_BURN = 200  # times links
SWAP_THIN = 10   # times links


def n2_swap(masks, n_cols, m, rng):
    """E3. Independent fixed-degree sampler: one swap chain from the data,
    SWAP_BURN*links attempts of burn-in, one draw every SWAP_THIN*links."""
    rows = list(masks)
    edges = edge_list(rows, n_cols)
    links = len(edges)
    swap_run(rows, edges, SWAP_BURN * links, rng)
    out = []
    differ = 0
    accepted = 0
    for _ in range(m):
        accepted += swap_run(rows, edges, SWAP_THIN * links, rng)
        out.append(nodf_scaled(rows, n_cols))
        if rows != masks:
            differ += 1
    return out, differ, Fraction(accepted, max(1, m * SWAP_THIN * links))


def tails(observed, null):
    """The plan's one-sided p-values, exact."""
    m = len(null)
    hi = sum(1 for v in null if v >= observed)
    lo = sum(1 for v in null if v <= observed)
    return Fraction(1 + hi, 1 + m), Fraction(1 + lo, 1 + m)


def lag1(series):
    """Lag-1 autocorrelation of an int series as a Fraction, None if constant."""
    m = len(series)
    if m < 3:
        return None
    total = sum(series)
    d = [m * v - total for v in series]
    den = sum(v * v for v in d)
    if den == 0:
        return None
    num = sum(d[k] * d[k + 1] for k in range(m - 1))
    return Fraction(num, den)


def mean_var(series):
    m = len(series)
    total = sum(series)
    mean = Fraction(total, m)
    var = Fraction(sum((m * v - total) ** 2 for v in series), m * m * max(1, m - 1))
    return mean, var


# --------------------------------------------------------------------------
# small exact machinery for the sampler audit
# --------------------------------------------------------------------------

def enumerate_class(row_degs, col_degs):
    """All 0/1 matrices (tuples of row masks) with the given degrees."""
    n_cols = len(col_degs)
    out = []

    def rec(r, left, acc):
        if r == len(row_degs):
            if not any(left):
                out.append(tuple(acc))
            return
        for combo in itertools.combinations(range(n_cols), row_degs[r]):
            if all(left[c] > 0 for c in combo):
                nxt = list(left)
                mask = 0
                for c in combo:
                    nxt[c] -= 1
                    mask |= 1 << c
                rec(r + 1, nxt, acc + [mask])

    rec(0, list(col_degs), [])
    return out


def curveball_kernel(state, productive_only):
    """Exact one-trade transition law from `state` as {state: Fraction}."""
    n = len(state)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    movable = []
    for (i, j) in pairs:
        common = state[i] & state[j]
        ui = state[i] ^ common
        uj = state[j] ^ common
        if ui and uj:
            movable.append((i, j, common, ui, uj))
    out = {}
    if productive_only:
        if not movable:
            return {state: Fraction(1)}
        w_pair = Fraction(1, len(movable))
    else:
        w_pair = Fraction(1, len(pairs))
        stay = Fraction(len(pairs) - len(movable), len(pairs))
        if stay:
            out[state] = stay
    for (i, j, common, ui, uj) in movable:
        union = ui | uj
        pool = []
        x = union
        while x:
            low = x & -x
            pool.append(low)
            x ^= low
        k = ui.bit_count()
        w = w_pair / comb(len(pool), k)
        for combo in itertools.combinations(pool, k):
            new_i = 0
            for b in combo:
                new_i |= b
            nxt = list(state)
            nxt[i] = common | new_i
            nxt[j] = common | (union ^ new_i)
            nxt = tuple(nxt)
            out[nxt] = out.get(nxt, Fraction(0)) + w
    return out


def kernel_report(states, productive_only):
    """Returns (rows sum to 1, symmetric, connected, asymmetric pair count)."""
    index = set(states)
    kern = {}
    for s in states:
        kern[s] = curveball_kernel(s, productive_only)
    sums_ok = all(sum(k.values()) == 1 and all(t in index for t in k) for k in kern.values())
    asym = 0
    for s in states:
        for t, p in kern[s].items():
            if kern[t].get(s, Fraction(0)) != p:
                asym += 1
    seen = {states[0]}
    stack = [states[0]]
    while stack:
        s = stack.pop()
        for t in kern[s]:
            if t not in seen:
                seen.add(t)
                stack.append(t)
    return sums_ok, asym == 0, len(seen) == len(states), asym


def chi_square_uniform(counts, n_states):
    """Pearson statistic against the uniform law, exact. `counts` maps the
    visited states to visit counts; unvisited states count as zero."""
    n = sum(counts.values())
    return Fraction(n_states * sum(v * v for v in counts.values()), n) - n


def chi_bound(df):
    """A fixed generous bound: mean + about 5 standard deviations."""
    return df + 5 * isqrt(2 * df) + 5


def binom_tail_ge(n, c, p):
    """P(X >= c) for X ~ Binomial(n, p), exact."""
    q = 1 - p
    return sum(comb(n, k) * p ** k * q ** (n - k) for k in range(max(0, c), n + 1))


def largest_allowed(n, p, alpha):
    """Smallest b with P(X > b) < alpha: counts above b are 'more than chance'."""
    for b in range(n + 1):
        if binom_tail_ge(n, b + 1, p) < alpha:
            return b
    return n


def score_at_least_60(count, n):
    return "hit" if 5 * count >= 3 * n else "miss"


def score_at_most_15(count, n):
    return "hit" if 20 * count <= 3 * n else "miss"


def staircase(n_rows, n_cols, widths):
    """Perfectly nested matrix: row r holds the first widths[r] columns."""
    require(len(widths) == n_rows, "staircase widths")
    return [[1 if c < widths[r] else 0 for c in range(n_cols)] for r in range(n_rows)]


def study_of(name):
    """M_PL_060_01 -> M_PL_060; M_PL_003 -> M_PL_003."""
    parts = name.split("_")
    if len(parts) == 4 and parts[3].isdigit():
        return "_".join(parts[:3])
    return name


# --------------------------------------------------------------------------
# receipt comparison helpers
# --------------------------------------------------------------------------

def compare_nodf(mine, receipt_networks):
    """Returns the list of (name, mine, theirs) that differ. Exact."""
    bad = []
    for name in sorted(mine):
        entry = receipt_networks.get(name)
        if not isinstance(entry, dict) or not isinstance(entry.get("nodf"), str):
            bad.append((name, mine[name], None))
            continue
        try:
            theirs = parse_fraction_text(entry["nodf"])
        except CheckError:
            bad.append((name, mine[name], None))
            continue
        if theirs != mine[name]:
            bad.append((name, mine[name], theirs))
    return bad


def compare_shapes(nets, receipt_networks):
    bad = []
    for name in sorted(nets):
        entry = receipt_networks.get(name)
        if not isinstance(entry, dict):
            bad.append((name, "absent from receipt"))
            continue
        for key in ("rows", "cols", "links"):
            theirs = entry.get(key)
            if isinstance(theirs, bool) or not isinstance(theirs, int) or theirs != nets[name][key]:
                bad.append((name, "%s mine=%d receipt=%r" % (key, nets[name][key], theirs)))
    return bad


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def run(draws, seed):
    t_start = time.perf_counter_ns()
    note("INFO", "check_003 clean-room verifier for PREREG-002; draws per network per null m=%d "
                 "(plan: 999); seed text %r; samplers seeded random.Random(seed|network|sampler)"
         % (draws, seed))

    def rng_for(name, sampler):
        return random.Random(seed + "|" + name + "|" + sampler)

    # ---------------------------------------------------------------- A
    note("SECTION", "A. provenance: SHA-256 of every file used, against the fetch manifest")
    manifest_raw = read_bytes(MANIFEST)
    manifest = json.loads(manifest_raw.decode("utf-8"), parse_constant=reject_constant)
    require(isinstance(manifest, dict) and isinstance(manifest.get("entries"), dict),
            "fetch manifest has no entries")
    by_file = {}
    for key, ent in manifest["entries"].items():
        if isinstance(ent, dict) and isinstance(ent.get("file"), str):
            by_file[ent["file"]] = ent

    def manifest_ok(rel, data):
        ent = by_file.get(rel)
        if ent is None:
            return False, "no manifest entry"
        if ent.get("sha256") != sha256_hex(data):
            return False, "sha256 differs"
        if ent.get("bytes") != len(data):
            return False, "byte count differs"
        return True, ""

    index_raw = read_bytes(INDEX)
    ok, why = manifest_ok("wol_network_info.csv", index_raw)
    check("A1 index file matches the manifest (sha256 and size)", ok,
          "sha256 " + sha256_hex(index_raw) + ((" " + why) if why else ""))
    index_names = parse_index(index_raw)
    require(len(set(index_names)) == len(index_names), "index has repeated names")
    wanted = [n for n in index_names if n.startswith("M_PL_") or n.startswith("M_SD_")]
    for n in wanted:
        require(NAME_RE.fullmatch(n) is not None, "unsafe network name in index: %r" % (n[:40],))

    raw_of = {}
    bad_hash = []
    for n in wanted:
        rel = "wol/" + n + ".json"
        data = read_bytes(os.path.join(DATA_DIR, "wol", n + ".json"))
        ok, why = manifest_ok(rel, data)
        if not ok:
            bad_hash.append(n + " (" + why + ")")
        raw_of[n] = data
    check("A2 all %d M_PL_/M_SD_ network files match the manifest (sha256 and size)" % len(wanted),
          not bad_hash, "mismatches: " + (", ".join(bad_hash[:8]) if bad_hash else "none"))

    # ---------------------------------------------------------------- B
    note("SECTION", "B. kept-network list by the plan's inclusion rule (with Amendment 1)")
    note("READING", "R1 rows = distinct species1, cols = distinct species2. "
                    "R2 names compared verbatim. R3 link = positive connection_strength. "
                    "R10 'no data' = file starts with the empty-set text.")
    nets = {}
    nodata = []
    skipped = {"size": [], "empty": [], "full": []}
    totals = {"records": 0, "nonpositive": 0, "malformed": 0, "foreign": 0,
              "duplicates": 0, "whitespace_or_case_collisions": 0}
    for n in wanted:
        status, net, info = parse_network(n, raw_of[n])
        for k in totals:
            totals[k] += info[k]
        if status == "nodata":
            nodata.append(n)
            continue
        verdict = inclusion(net)
        if verdict == "kept":
            nets[n] = net
        else:
            skipped[verdict].append(n)
    kept = sorted(nets)
    note("INFO", "index names %d; M_PL_/M_SD_ names %d; no data upstream %d %s; kept %d; "
                 "outside 5..60 on a side %d; empty %d; full %d"
         % (len(index_names), len(wanted), len(nodata), nodata, len(kept),
            len(skipped["size"]), len(skipped["empty"]), len(skipped["full"])))
    note("INFO", "records read %d; non-positive weights %d; malformed weights %d; records naming "
                 "another network %d; repeated species pairs %d; names that would merge under "
                 "white-space/case folding %d (so R2 cannot change any matrix when this is 0)"
         % (totals["records"], totals["nonpositive"], totals["malformed"], totals["foreign"],
            totals["duplicates"], totals["whitespace_or_case_collisions"]))
    check("B1 every record is well formed (no malformed weight, no foreign network name)",
          totals["malformed"] == 0 and totals["foreign"] == 0)
    check("B2 Amendment 1: exactly the five named umbrella entries carry the empty-set text",
          sorted(nodata) == ["M_PL_060", "M_PL_061", "M_PL_069", "M_PL_072", "M_PL_074"],
          "found " + ", ".join(sorted(nodata)))
    require(len(kept) > 0, "no network kept")

    # ---------------------------------------------------------------- C
    note("SECTION", "C. NODF as an exact rational (no factor of 100)")
    note("READING", "R4 denominator = C(rows,2)+C(cols,2). R5 pairs with an empty line score 0.")
    t0 = time.perf_counter_ns()
    nodf_obs = {}
    obs_scaled = {}
    route_bad = []
    for n in kept:
        net = nets[n]
        ref = nodf_reference(masks_to_matrix(net["masks"], net["cols"]))
        fast = nodf_fast(net["masks"], net["cols"])
        if ref != fast:
            route_bad.append(n)
        nodf_obs[n] = ref
        obs_scaled[n] = nodf_scaled(net["masks"], net["cols"])
    check("C1 two routes to NODF (plan's words on 0/1 lists; bit masks with a common "
          "denominator) agree exactly on all %d kept networks" % len(kept),
          not route_bad, "disagree: " + (", ".join(route_bad[:8]) if route_bad else "none")
          + "; %d ms" % ms_since(t0))
    rng = random.Random(seed + "|route-test")
    route_bad_rand = 0
    for _ in range(300):
        nr = rng.randrange(2, 13)
        nc = rng.randrange(2, 13)
        mat = [[rng.randrange(2) for _c in range(nc)] for _r in range(nr)]
        if nodf_reference(mat) != nodf_fast(matrix_to_masks(mat), nc):
            route_bad_rand += 1
    check("C2 the two routes agree on 300 random matrices (empty lines included)",
          route_bad_rand == 0, "disagreements %d" % route_bad_rand)
    lo_name = min(kept, key=lambda k: nodf_obs[k])
    hi_name = max(kept, key=lambda k: nodf_obs[k])
    note("INFO", "observed NODF range: min %s (%s), max %s (%s)"
         % (dec(nodf_obs[lo_name]), lo_name, dec(nodf_obs[hi_name]), hi_name))

    # ---------------------------------------------------------------- D (own numbers)
    note("SECTION", "D. null models N1 and N2, own implementation, own seeds")
    note("READING", "R6 N1 draw = uniform subset of cells. R7 curveball trade on two uniform rows, "
                    "idle trades count. R8 burn-in 10*T, draw k after (10+k)*T trades, "
                    "T = max(100, 5*rows). R9 60%%: 5*count >= 3*n; 15%%: 20*count <= 3*n.")
    mine = {}
    t0 = time.perf_counter_ns()
    for n in kept:
        net = nets[n]
        null1 = n1_draws(net["rows"], net["cols"], net["links"], draws, rng_for(n, "N1"))
        p_hi, p_lo = tails(obs_scaled[n], null1)
        mine[n] = {"N1": {"p_high": p_hi, "p_low": p_lo}}
    t_n1 = ms_since(t0)
    t0 = time.perf_counter_ns()
    for n in kept:
        net = nets[n]
        null2, differ = n2_curveball(net["masks"], net["cols"], draws, rng_for(n, "N2-curveball"))
        p_hi, p_lo = tails(obs_scaled[n], null2)
        mean, var = mean_var(null2)
        mine[n]["N2"] = {"p_high": p_hi, "p_low": p_lo, "differ": differ,
                         "lag1": lag1(null2), "mean": mean, "var": var}
    t_n2 = ms_since(t0)
    t0 = time.perf_counter_ns()
    for n in kept:
        net = nets[n]
        null3, differ, acc = n2_swap(net["masks"], net["cols"], draws, rng_for(n, "N2-swap"))
        p_hi, p_lo = tails(obs_scaled[n], null3)
        mean, var = mean_var(null3)
        mine[n]["SW"] = {"p_high": p_hi, "p_low": p_lo, "differ": differ,
                         "lag1": lag1(null3), "mean": mean, "var": var, "accept": acc}
    t_sw = ms_since(t0)
    note("INFO", "sampling time: N1 %d ms, N2 curveball %d ms, N2 swap chain %d ms"
         % (t_n1, t_n2, t_sw))

    n_kept = len(kept)

    def count(sampler, tail):
        return sum(1 for n in kept if mine[n][sampler][tail] <= ONE_20)

    my_w1 = count("N1", "p_high")
    my_w2 = count("N2", "p_high")
    my_w3 = count("N2", "p_low")
    sw_w2 = count("SW", "p_high")
    sw_w3 = count("SW", "p_low")
    note("INFO", "own counts of %d: W1 (N1 p_high<=1/20) %d -> %s; W2 (N2 p_high<=1/20) %d -> %s; "
                 "W3 (N2 p_low<=1/20) %d -> %s"
         % (n_kept, my_w1, score_at_least_60(my_w1, n_kept), my_w2,
            score_at_most_15(my_w2, n_kept), my_w3, score_at_most_15(my_w3, n_kept)))
    note("INFO", "own counts with the independent swap sampler: p_high<=1/20 %d -> %s; "
                 "p_low<=1/20 %d -> %s"
         % (sw_w2, score_at_most_15(sw_w2, n_kept), sw_w3, score_at_most_15(sw_w3, n_kept)))

    # ---------------------------------------------------------------- receipt
    note("SECTION", "R. comparison with the receipt (opened only now)")
    receipt_raw = read_bytes(RECEIPT)
    receipt = json.loads(receipt_raw.decode("utf-8"), parse_float=str,
                         parse_constant=reject_constant)
    require(isinstance(receipt, dict) and isinstance(receipt.get("payload"), dict),
            "receipt has no payload")
    payload = receipt["payload"]
    result = payload.get("result")
    require(isinstance(result, dict) and isinstance(result.get("networks"), dict)
            and isinstance(result.get("predictions"), dict), "receipt result is malformed")
    r_nets = result["networks"]
    r_pred = result["predictions"]

    plan_sha = sha256_hex(read_bytes(PLAN))
    check("R1 receipt names the plan file as it is on disk (sha256)",
          payload.get("plan_sha256") == plan_sha, "plan sha256 " + plan_sha)
    check("R2 receipt names the fetch manifest as it is on disk (sha256)",
          payload.get("fetch_manifest_sha256") == sha256_hex(manifest_raw),
          "manifest sha256 " + sha256_hex(manifest_raw))
    check("R3 receipt used the planned m = 999 draws", payload.get("draws") == 999,
          "receipt draws = %r" % (payload.get("draws"),))

    only_mine = sorted(set(kept) - set(r_nets))
    only_theirs = sorted(set(r_nets) - set(kept))
    check("R4 kept-network names: mine and the receipt's are the same set",
          not only_mine and not only_theirs,
          "mine %d, receipt %d; only mine %s; only receipt %s"
          % (len(kept), len(r_nets), only_mine[:8], only_theirs[:8]))
    check("R5 receipt counts: index names, kept, skipped, names with no data",
          result.get("index_names") == len(wanted) and result.get("kept") == len(kept)
          and result.get("skipped_by_size")
          == len(skipped["size"]) + len(skipped["empty"]) + len(skipped["full"])
          and result.get("names_with_no_data_upstream") == sorted(nodata),
          "receipt index_names=%r kept=%r skipped_by_size=%r; mine %d M_PL_/M_SD_ names, %d kept, "
          "%d outside size, %d empty, %d full"
          % (result.get("index_names"), result.get("kept"), result.get("skipped_by_size"),
             len(wanted), len(kept), len(skipped["size"]), len(skipped["empty"]),
             len(skipped["full"])))
    shape_bad = compare_shapes(nets, r_nets)
    check("R6 rows, cols and links of every kept network equal the receipt's",
          not shape_bad, "mismatches %d %s" % (len(shape_bad), shape_bad[:6]))
    nodf_bad = compare_nodf(nodf_obs, r_nets)
    check("R7 NODF of every kept network equals the receipt's fraction exactly",
          not nodf_bad, "mismatches %d of %d" % (len(nodf_bad), len(kept)))
    for (name, a, b) in nodf_bad[:20]:
        note("INFO", "NODF mismatch %s: mine %s, receipt %s"
             % (name, fr(a), "unreadable" if b is None else fr(b)))

    # the receipt's own p-values
    theirs = {}
    unreadable = []
    for n in sorted(r_nets):
        entry = r_nets[n]
        try:
            theirs[n] = {
                "N1": {"p_high": parse_fraction_text(entry["N1"]["p_high"]),
                       "p_low": parse_fraction_text(entry["N1"]["p_low"])},
                "N2": {"p_high": parse_fraction_text(entry["N2"]["p_high"]),
                       "p_low": parse_fraction_text(entry["N2"]["p_low"]),
                       "differ": entry["N2"].get("draws_differing_from_data")},
            }
        except (KeyError, TypeError, CheckError):
            unreadable.append(n)
    check("R8 every receipt network has readable p-values under N1 and N2",
          not unreadable, "unreadable %s" % unreadable[:6])
    r_names = sorted(theirs)
    r_n = len(r_names)

    def r_count(null_id, tail):
        return sum(1 for n in r_names if theirs[n][null_id][tail] <= ONE_20)

    rc = {"W1": r_count("N1", "p_high"), "W2": r_count("N2", "p_high"),
          "W3": r_count("N2", "p_low")}
    scorer = {"W1": score_at_least_60, "W2": score_at_most_15, "W3": score_at_most_15}
    internal_bad = []
    for w in ("W1", "W2", "W3"):
        ent = r_pred.get(w, {})
        if ent.get("count") != rc[w] or ent.get("networks") != r_n:
            internal_bad.append("%s count: receipt says %r of %r, its p-values give %d of %d"
                                % (w, ent.get("count"), ent.get("networks"), rc[w], r_n))
        if ent.get("score") != scorer[w](rc[w], r_n):
            internal_bad.append("%s score: receipt says %r, its count gives %s"
                                % (w, ent.get("score"), scorer[w](rc[w], r_n)))
        try:
            if parse_fraction_text(ent.get("share")) != Fraction(rc[w], r_n):
                internal_bad.append("%s share" % w)
            tail_theirs = parse_fraction_text(
                ent.get("chance_of_at_least_this_count_at_rate_1_in_20"))
            if tail_theirs != binom_tail_ge(r_n, rc[w], ONE_20):
                internal_bad.append("%s binomial tail" % w)
        except CheckError:
            internal_bad.append("%s unreadable fraction" % w)
    check("R9 receipt is internally consistent: W1-W3 counts, shares, scores and exact binomial "
          "tails follow from its own per-network p-values",
          not internal_bad, "; ".join(internal_bad) if internal_bad else
          "W1 %d, W2 %d, W3 %d of %d" % (rc["W1"], rc["W2"], rc["W3"], r_n))
    grid_bad = [n for n in r_names for null_id in ("N1", "N2") for tail in ("p_high", "p_low")
                if (theirs[n][null_id][tail] * 1000).denominator != 1
                or not (Fraction(1, 1000) <= theirs[n][null_id][tail] <= 1)]
    sum_bad = [n for n in r_names for null_id in ("N1", "N2")
               if theirs[n][null_id]["p_high"] + theirs[n][null_id]["p_low"] < Fraction(1001, 1000)]
    check("R10 receipt p-values lie on the grid k/1000, k = 1..1000, and p_high + p_low >= "
          "1001/1000 (ties count on both sides)", not grid_bad and not sum_bad,
          "off grid %d, sum too small %d" % (len(grid_bad), len(sum_bad)))

    # descriptive blocks of the receipt (unplanned in the plan; INFO only)
    first_of = {}
    for n in r_names:
        first_of.setdefault(study_of(n), n)
    firsts = sorted(first_of.values())
    note("INFO", "receipt's descriptive one-per-study block recomputed from its p-values with "
                 "study = name without a trailing _NN part, first = lowest name: studies %d, "
                 "N1 high %d, N2 high %d, N2 low %d (receipt block: %s)"
         % (len(firsts),
            sum(1 for n in firsts if theirs[n]["N1"]["p_high"] <= ONE_20),
            sum(1 for n in firsts if theirs[n]["N2"]["p_high"] <= ONE_20),
            sum(1 for n in firsts if theirs[n]["N2"]["p_low"] <= ONE_20),
            json.dumps({k: v for k, v in result.get("one_per_study_descriptive", {}).items()
                        if k != "note"}, sort_keys=True)))

    # ---------------------------------------------------------------- D (comparison)
    note("SECTION", "D. predictions W1-W3: own counts next to the receipt's")
    common = [n for n in kept if n in theirs]
    require(len(common) > 0, "no network in common with the receipt")
    comparisons = (("W1", "N1", "p_high", my_w1), ("W2", "N2", "p_high", my_w2),
                   ("W3", "N2", "p_low", my_w3))
    for (w, null_id, tail, my_count) in comparisons:
        my_score = scorer[w](my_count, n_kept)
        their_score = r_pred.get(w, {}).get("score")
        check("D-%s score agrees with the receipt (%s %s <= 1/20)" % (w, null_id, tail),
              my_score == their_score,
              "mine %d of %d -> %s; receipt %r of %r -> %r"
              % (my_count, n_kept, my_score, r_pred.get(w, {}).get("count"),
                 r_pred.get(w, {}).get("networks"), their_score))
        dis = [n for n in common
               if (mine[n][null_id][tail] <= ONE_20) != (theirs[n][null_id][tail] <= ONE_20)]
        note("INFO", "%s per-network classification disagreements (sampling noise near 1/20 "
                     "is expected): %d of %d" % (w, len(dis), len(common)))
        for n in dis:
            note("INFO", "  %s %s %s: mine %s (%s), receipt %s (%s)"
                 % (w, n, tail, fr(mine[n][null_id][tail]), dec(mine[n][null_id][tail], 3),
                    fr(theirs[n][null_id][tail]), dec(theirs[n][null_id][tail], 3)))

    # ---------------------------------------------------------------- E
    note("SECTION", "E. sampler-bias audit of the N2 curveball chain (focus: W3)")

    # E1 exact kernel on a small class
    cls_rows = (3, 2, 2, 1, 1)
    cls_cols = (3, 2, 2, 1, 1)
    states = enumerate_class(cls_rows, cls_cols)
    n_states = len(states)
    require(n_states > 20, "small class is too small")
    sums_ok, symmetric, connected, asym = kernel_report(states, False)
    check("E1 exact: one-trade curveball kernel (R7) on the %d matrices with row degrees %s and "
          "column degrees %s is stochastic, symmetric and connected, so its stationary law is "
          "uniform" % (n_states, list(cls_rows), list(cls_cols)),
          sums_ok and symmetric and connected,
          "rows sum to 1: %s; symmetric: %s; connected: %s" % (sums_ok, symmetric, connected))
    states_b = enumerate_class((4, 2, 2, 1), (2, 2, 2, 1, 1, 1))
    require(len(states_b) > 20, "second small class is too small")
    sums_b, symmetric_b, connected_b, _asym_b = kernel_report(states_b, False)
    check("E1b exact: the same holds on a non-square class, the %d matrices with row degrees "
          "[4, 2, 2, 1] and column degrees [2, 2, 2, 1, 1, 1]" % len(states_b),
          sums_b and symmetric_b and connected_b,
          "rows sum to 1: %s; symmetric: %s; connected: %s" % (sums_b, symmetric_b, connected_b))
    sums_ok2, symmetric2, connected2, asym2 = kernel_report(states, True)
    mustfail("E1x a curveball variant that counts only productive trades is caught as "
             "NOT symmetric by the same exact test",
             sums_ok2 and connected2 and not symmetric2,
             "asymmetric transitions %d" % asym2)
    movable_counts = []
    for s in states:
        cnt = 0
        for i in range(len(s)):
            for j in range(i + 1, len(s)):
                c = s[i] & s[j]
                if (s[i] ^ c) and (s[j] ^ c):
                    cnt += 1
        movable_counts.append(cnt)
    tot_mov = sum(movable_counts)
    # under the wrong variant pi(x) is proportional to movable_counts[x]: check exactly
    kern_wrong = {s: curveball_kernel(s, True) for s in states}
    stationary_ok = True
    for t_idx, t in enumerate(states):
        inflow = sum(Fraction(movable_counts[s_idx], tot_mov) * kern_wrong[s].get(t, Fraction(0))
                     for s_idx, s in enumerate(states))
        if inflow != Fraction(movable_counts[t_idx], tot_mov):
            stationary_ok = False
    scaled_of = {s: nodf_scaled(list(s), len(cls_cols)) for s in states}
    mean_uniform = Fraction(sum(scaled_of.values()), n_states)
    mean_wrong = sum(Fraction(movable_counts[i], tot_mov) * scaled_of[s]
                     for i, s in enumerate(states))
    pairs_small = BIG * pair_count(len(cls_rows), len(cls_cols))
    note("INFO", "E1 direction of that bias (exact, same small class): the productive-only "
                 "variant has stationary weight proportional to the number of non-nested row "
                 "pairs (verified exactly: %s); mean NODF under it %s against %s under the "
                 "uniform law. Its null is LESS nested, so it would inflate p_high hits (W2), "
                 "not p_low hits (W3)."
         % (stationary_ok, dec(mean_wrong / pairs_small), dec(mean_uniform / pairs_small)))

    # E2 sampled: code visits the class uniformly
    n_records = 100 * n_states
    df = n_states - 1
    bound = chi_bound(df)

    def visit_counts(runner, thin, tag):
        rng_local = random.Random(seed + "|uniformity|" + tag)
        rows = list(states[0])
        counts = {}
        if runner == "swap":
            edges = edge_list(rows, len(cls_cols))
            swap_run(rows, edges, 50 * thin, rng_local)
            for _ in range(n_records):
                swap_run(rows, edges, thin, rng_local)
                key = tuple(rows)
                counts[key] = counts.get(key, 0) + 1
        else:
            fn = curveball_run if runner == "curveball" else curveball_run_productive_only
            fn(rows, 50 * thin, rng_local)
            for _ in range(n_records):
                fn(rows, thin, rng_local)
                key = tuple(rows)
                counts[key] = counts.get(key, 0) + 1
        return counts

    state_set = set(states)
    cb_counts = visit_counts("curveball", 40, "curveball")
    sw_counts = visit_counts("swap", 80, "swap")
    wrong_counts = visit_counts("wrong", 40, "productive-only")
    chi_cb = chi_square_uniform(cb_counts, n_states)
    chi_sw = chi_square_uniform(sw_counts, n_states)
    chi_wrong = chi_square_uniform(wrong_counts, n_states)
    # directed test: the mean number of non-nested row pairs q, whose exact
    # mean and variance under the uniform law come from the enumeration
    q_of = dict(zip(states, movable_counts))
    q_mean = Fraction(tot_mov, n_states)
    q_var = Fraction(sum(v * v for v in movable_counts), n_states) - q_mean * q_mean

    def q_within(counts, n_se):
        total = sum(q_of[s] * c for s, c in counts.items() if s in q_of)
        dev = total - n_records * q_mean
        return dev * dev <= n_se * n_se * n_records * q_var, Fraction(total, n_records)

    cb_q_ok, cb_q = q_within(cb_counts, 5)
    sw_q_ok, sw_q = q_within(sw_counts, 5)
    wrong_q_ok, wrong_q = q_within(wrong_counts, 5)
    check("E2a sampled: this script's curveball code visits the %d-matrix class uniformly "
          "(%d records; chi-square <= %d for %d degrees of freedom; mean number of non-nested "
          "row pairs within 5 standard errors of its exact uniform value)"
          % (n_states, n_records, bound, df),
          set(cb_counts) <= state_set and chi_cb <= bound and cb_q_ok,
          "chi-square %s; states visited %d; mean pairs %s, exact %s"
          % (dec(chi_cb, 1), len(cb_counts), dec(cb_q, 4), dec(q_mean, 4)))
    check("E2b sampled: this script's swap code visits the same class uniformly (same two tests)",
          set(sw_counts) <= state_set and chi_sw <= bound and sw_q_ok,
          "chi-square %s; states visited %d; mean pairs %s, exact %s"
          % (dec(chi_sw, 1), len(sw_counts), dec(sw_q, 4), dec(q_mean, 4)))
    mustfail("E2x the directed test rejects the productive-only curveball variant",
             not wrong_q_ok,
             "mean pairs %s against exact uniform %s (its own exact stationary mean %s); "
             "chi-square %s against bound %d"
             % (dec(wrong_q, 4), dec(q_mean, 4),
                dec(Fraction(sum(v * v for v in movable_counts), tot_mov), 4),
                dec(chi_wrong, 1), bound))

    # E3 independent sampler on all kept networks
    check("E3a independent swap sampler: W2 score (p_high) agrees with the receipt",
          score_at_most_15(sw_w2, n_kept) == r_pred.get("W2", {}).get("score"),
          "swap sampler %d of %d -> %s; receipt %r -> %r"
          % (sw_w2, n_kept, score_at_most_15(sw_w2, n_kept), r_pred.get("W2", {}).get("count"),
             r_pred.get("W2", {}).get("score")))
    check("E3b independent swap sampler: W3 score (p_low) agrees with the receipt",
          score_at_most_15(sw_w3, n_kept) == r_pred.get("W3", {}).get("score"),
          "swap sampler %d of %d -> %s; own curveball %d; receipt %r -> %r"
          % (sw_w3, n_kept, score_at_most_15(sw_w3, n_kept), my_w3,
             r_pred.get("W3", {}).get("count"), r_pred.get("W3", {}).get("score")))
    for tail in ("p_high", "p_low"):
        dis_own = [n for n in kept
                   if (mine[n]["N2"][tail] <= ONE_20) != (mine[n]["SW"][tail] <= ONE_20)]
        dis_rec = [n for n in common
                   if (mine[n]["SW"][tail] <= ONE_20) != (theirs[n]["N2"][tail] <= ONE_20)]
        note("INFO", "E3 %s <= 1/20 classification: swap sampler vs own curveball differ on %d "
                     "networks %s; swap sampler vs receipt differ on %d networks %s"
             % (tail, len(dis_own), dis_own, len(dis_rec), dis_rec))

    # E5 diagnostics over all kept networks
    def inflate(entry):
        """AR(1) variance inflation (1+rho)/(1-rho) for a chain's mean."""
        rho = entry["lag1"]
        if rho is None or rho <= 0:
            return Fraction(1)
        require(rho < 1, "lag-1 autocorrelation of 1")
        return (1 + rho) / (1 - rho)

    def z_exceeds(n, limit, adjusted):
        a = mine[n]["N2"]
        b = mine[n]["SW"]
        diff = a["mean"] - b["mean"]
        if adjusted:
            se2 = (a["var"] * inflate(a) + b["var"] * inflate(b)) / draws
        else:
            se2 = (a["var"] + b["var"]) / draws
        return diff * diff > limit * limit * se2

    z3 = [n for n in kept if z_exceeds(n, 3, False)]
    z5 = [n for n in kept if z_exceeds(n, 5, False)]
    z3a = [n for n in kept if z_exceeds(n, 3, True)]
    lag_cb = [(mine[n]["N2"]["lag1"], n) for n in kept if mine[n]["N2"]["lag1"] is not None]
    lag_sw = [(mine[n]["SW"]["lag1"], n) for n in kept if mine[n]["SW"]["lag1"] is not None]
    frozen_cb = [n for n in kept if mine[n]["N2"]["differ"] == 0]
    sticky_cb = [n for n in kept if 20 * mine[n]["N2"]["differ"] < 19 * draws]
    sticky_rec = [n for n in common if isinstance(theirs[n]["N2"]["differ"], int)
                  and 20 * theirs[n]["N2"]["differ"] < 19 * 999]
    note("INFO", "E5 null mean NODF, curveball vs swap chain: |difference| > 3 standard errors "
                 "(naive, draws treated as independent) on %d of %d networks %s, > 5 on %d %s; "
                 "> 3 after an AR(1) correction from each chain's lag-1 autocorrelation on %d %s. "
                 "About %s of %d would exceed 3 by chance."
         % (len(z3), n_kept, z3, len(z5), z5, len(z3a), z3a,
            dec(Fraction(27, 10000) * n_kept, 1), n_kept))
    if lag_cb:
        worst = max(lag_cb)
        over = sum(1 for (v, _n) in lag_cb if v > Fraction(1, 5))
        note("INFO", "E5 lag-1 autocorrelation of the curveball NODF series (thinning T): max %s "
                     "(%s); networks above 0.2: %d of %d"
             % (dec(worst[0], 3), worst[1], over, len(lag_cb)))
    if lag_sw:
        worst = max(lag_sw)
        over = sum(1 for (v, _n) in lag_sw if v > Fraction(1, 5))
        low_acc = min(kept, key=lambda k: mine[k]["SW"]["accept"])
        note("INFO", "E5 lag-1 autocorrelation of the swap-chain NODF series: max %s (%s); "
                     "networks above 0.2: %d of %d; lowest share of accepted swaps %s (%s)"
             % (dec(worst[0], 3), worst[1], over, len(lag_sw),
                dec(mine[low_acc]["SW"]["accept"], 3), low_acc))
    note("INFO", "E5 near-frozen chains: curveball draws all equal to the data on %d networks %s; "
                 "fewer than 95%% of draws differ from the data on %d networks (own) %s and %d "
                 "(receipt) %s"
         % (len(frozen_cb), frozen_cb, len(sticky_cb), sticky_cb, len(sticky_rec), sticky_rec))

    # E6 the receipt's sampler against this script's two samplers, all networks
    def shift_test(rows_):
        """rows_ = (p_a, m_a, p_b, m_b) per network. Returns networks used,
        z^2 of the summed difference of the tail shares c/m, the dispersion
        chi-square / n, and the mean difference, with binomial variances
        from the pooled share (draws taken as independent, which
        understates the noise of an autocorrelated chain)."""
        tot_d = Fraction(0)
        tot_v = Fraction(0)
        chi = Fraction(0)
        used = 0
        for (pa, ma, pb, mb) in rows_:
            # back to counts: p = (1 + c) / (1 + m). The "+1" lifts p by about
            # 1/(m+1), which differs between runs with different m, so the
            # comparison is made on c/m.
            ca = pa * (ma + 1) - 1
            cb = pb * (mb + 1) - 1
            require(ca.denominator == 1 and cb.denominator == 1 and 0 <= ca <= ma
                    and 0 <= cb <= mb, "p-value is not (1+c)/(1+m)")
            pooled = (ca + cb) / (ma + mb)
            v = pooled * (1 - pooled) * (Fraction(1, ma) + Fraction(1, mb))
            if v == 0:
                continue
            d = ca / ma - cb / mb
            tot_d += d
            tot_v += v
            chi += d * d / v
            used += 1
        if used == 0:
            return 0, Fraction(0), Fraction(0), Fraction(0)
        return used, tot_d * tot_d / tot_v, chi / used, tot_d / used

    def z_text(z2):
        return dec(Fraction(isqrt((z2.numerator * 10000) // z2.denominator), 100), 2)

    shifts = (
        ("N2 p_low: receipt vs own curveball",
         [(theirs[n]["N2"]["p_low"], 999, mine[n]["N2"]["p_low"], draws) for n in common]),
        ("N2 p_low: receipt vs own swap chain",
         [(theirs[n]["N2"]["p_low"], 999, mine[n]["SW"]["p_low"], draws) for n in common]),
        ("N2 p_low: own curveball vs own swap chain",
         [(mine[n]["N2"]["p_low"], draws, mine[n]["SW"]["p_low"], draws) for n in common]),
        ("N1 p_high: receipt vs own N1",
         [(theirs[n]["N1"]["p_high"], 999, mine[n]["N1"]["p_high"], draws) for n in common]),
    )
    shift_ok = True
    for (label, rows_) in shifts:
        used, z2, disp, mean_d = shift_test(rows_)
        if z2 > 16:
            shift_ok = False
        note("INFO", "E6 %s: %d networks with a non-degenerate tail share; mean difference %s; "
                     "|z| of "
                     "the summed difference %s; dispersion (chi-square per network, 1 = pure "
                     "binomial noise) %s"
             % (label, used, dec(mean_d, 4), z_text(z2), dec(disp, 2)))
    check("E6 no systematic shift between the receipt's p-values and this script's samplers "
          "(|z| of the summed per-network difference at most 4 in each of the four comparisons "
          "above)", shift_ok)

    # E4 exactly valid test on the focus set
    focus = sorted(set(n for n in common if theirs[n]["N2"]["p_low"] <= ONE_20)
                   | set(n for n in kept if mine[n]["N2"]["p_low"] <= ONE_20)
                   | set(n for n in kept if mine[n]["SW"]["p_low"] <= ONE_20))
    receipt_low = [n for n in common if theirs[n]["N2"]["p_low"] <= ONE_20]
    bc_draws = draws
    t0 = time.perf_counter_ns()
    bc = {}
    for n in focus:
        net = nets[n]
        null4 = n2_besag_clifford(net["masks"], net["cols"], bc_draws,
                                  rng_for(n, "N2-besag-clifford"))
        bc[n] = tails(obs_scaled[n], null4)
    t_bc = ms_since(t0)
    bc_low = [n for n in focus if bc[n][1] <= ONE_20]
    bc_low_receipt = [n for n in receipt_low if n in bc and bc[n][1] <= ONE_20]
    note("INFO", "E4 focus set = networks with p_low <= 1/20 under any of receipt N2, own "
                 "curveball, own swap chain: %d networks; Besag-Clifford parallel test with "
                 "m = %d and K = %d*T trades per chain; %d ms"
         % (len(focus), bc_draws, BC_TRADES, t_bc))
    note("INFO", "E4 columns: name rows x cols links | p_low receipt N2 | own curveball | own swap "
                 "| Besag-Clifford | share of own curveball draws equal to the data")
    for n in focus:
        net = nets[n]
        rp = theirs[n]["N2"]["p_low"] if n in theirs else None
        note("INFO", "  %s %dx%d L=%d | %s | %s | %s | %s | %s"
             % (n, net["rows"], net["cols"], net["links"],
                "-" if rp is None else dec(rp, 3), dec(mine[n]["N2"]["p_low"], 3),
                dec(mine[n]["SW"]["p_low"], 3), dec(bc[n][1], 3),
                dec(Fraction(draws - mine[n]["N2"]["differ"], draws), 3)))
    chance_cap = largest_allowed(n_kept, ONE_20, Fraction(1, 100))
    check("E4a exactly valid (exchangeable) test: networks with p_low <= 1/20 are more than "
          "chance allows (more than %d of %d has probability below 1/100 when every network "
          "is a uniform draw from its degree class), so the excess of low-nestedness networks "
          "is not made by burn-in or thinning of the plan's chain" % (chance_cap, n_kept),
          len(bc_low) > chance_cap,
          "Besag-Clifford p_low <= 1/20 on %d networks (%d of the receipt's %d); exact chance "
          "of at least that many at rate 1/20: about 1 in 10^%d"
          % (len(bc_low), len(bc_low_receipt), len(receipt_low),
             len(str(int(1 / binom_tail_ge(n_kept, len(bc_low), ONE_20)))) - 1))
    check("E4b W3 scored from the exactly valid test alone agrees with the receipt "
          "(networks outside the focus set counted as not flagged)",
          score_at_most_15(len(bc_low), n_kept) == r_pred.get("W3", {}).get("score"),
          "Besag-Clifford count %d of %d -> %s; a miss needs more than %s; receipt %r -> %r"
          % (len(bc_low), n_kept, score_at_most_15(len(bc_low), n_kept),
             dec(Fraction(3 * n_kept, 20), 2), r_pred.get("W3", {}).get("count"),
             r_pred.get("W3", {}).get("score")))
    by_study = {}
    for n in receipt_low:
        by_study[study_of(n)] = by_study.get(study_of(n), 0) + 1
    multi = sorted((k, v) for k, v in by_study.items() if v > 1)
    near = [n for n in receipt_low if theirs[n]["N2"]["p_low"] > Fraction(3, 100)]
    just_above = [n for n in common if ONE_20 < theirs[n]["N2"]["p_low"] <= Fraction(7, 100)]
    note("INFO", "W3 margin: a miss needs count > %s, i.e. at least %d; receipt count %d. Of the "
                 "receipt's low networks %d have p_low in (0.03, 0.05] %s and %d more networks "
                 "sit just above in (0.05, 0.07] %s; these are the ones Monte Carlo noise can "
                 "move across 1/20."
         % (dec(Fraction(3 * r_n, 20), 2), (3 * r_n) // 20 + 1, len(receipt_low), len(near), near,
            len(just_above), just_above))
    note("INFO", "W3 dependence: the receipt's %d low networks come from %d studies; studies with "
                 "more than one: %s. Networks are treated as separate trials by the plan; "
                 "many are parts of one study." % (len(receipt_low), len(by_study), multi))

    # ---------------------------------------------------------------- F
    note("SECTION", "F. must-fail controls")
    # (a) known NODF values
    tri_ok = True
    for size in range(2, 13):
        tri = staircase(size, size, [size - r for r in range(size)])
        if nodf_reference(tri) != 1 or nodf_fast(matrix_to_masks(tri), size) != 1:
            tri_ok = False
    stair = staircase(12, 15, [15, 14, 12, 11, 9, 8, 6, 5, 4, 3, 2, 1])
    stair_val = nodf_reference(stair)
    best = {}
    for (nr, nc) in ((3, 3), (3, 4), (4, 4)):
        top = -1
        n_top = 0
        for code in range(1 << (nr * nc)):
            masks = [(code >> (r * nc)) & ((1 << nc) - 1) for r in range(nr)]
            v = nodf_scaled(masks, nc)
            if v > top:
                top = v
                n_top = 1
            elif v == top:
                n_top += 1
        best[(nr, nc)] = (Fraction(top, BIG * pair_count(nr, nc)), n_top)
    note("INFO", "F(a) derivation: a pair scores at most 1, and exactly 1 only when the "
                 "lower-degree line is a strict, non-empty subset of the other. NODF = 1 needs "
                 "that for every row pair and every column pair: rows form a strict chain "
                 "(distinct degrees), columns too. A nested matrix without empty lines has as "
                 "many distinct row degrees as distinct column degrees, so NODF = 1 exactly "
                 "when the matrix is square and is the triangular staircase up to reordering; "
                 "a non-square matrix stays below 1. Exhaustive maxima: 3x3 %s (%d matrices), "
                 "4x4 %s (%d matrices), 3x4 %s (%d matrices); 12x15 staircase with 12 distinct "
                 "widths %s."
         % (fr(best[(3, 3)][0]), best[(3, 3)][1], fr(best[(4, 4)][0]), best[(4, 4)][1],
            fr(best[(3, 4)][0]), best[(3, 4)][1], fr(stair_val)))
    mustfail("F-a1 triangular staircase n x n has NODF exactly 1 for n = 2..12; exhaustive "
             "search finds maximum 1 on 3x3 and 4x4, attained by (n!)^2 matrices, and a "
             "maximum below 1 on 3x4",
             tri_ok and best[(3, 3)] == (Fraction(1), 36) and best[(4, 4)] == (Fraction(1), 576)
             and best[(3, 4)][0] < 1 and stair_val < 1)
    checker = [[1 if (r + c) % 2 == 0 else 0 for c in range(10)] for r in range(8)]
    blocks = [[1 if (r < 3) == (c < 5) else 0 for c in range(9)] for r in range(7)]
    mustfail("F-a2 checkerboard 8x10 and block-diagonal 7x9 (blocks 3x5 and 4x4) have NODF "
             "exactly 0",
             nodf_reference(checker) == 0 and nodf_reference(blocks) == 0
             and nodf_fast(matrix_to_masks(checker), 10) == 0
             and nodf_fast(matrix_to_masks(blocks), 9) == 0)

    # (b) matrices drawn from the N2 null itself
    cal_m = min(draws, 99)
    reps = 4
    base = focus if focus else kept[:20]
    t0 = time.perf_counter_ns()
    flagged_low = 0
    flagged_high = 0
    n_cal = 0
    for n in base:
        net = nets[n]
        for rep in range(reps):
            rng_c = rng_for(n, "null-control-%d" % rep)
            rows = list(net["masks"])
            edges = edge_list(rows, net["cols"])
            swap_run(rows, edges, 500 * len(edges), rng_c)  # a null matrix, by the other sampler
            null5, _differ = n2_curveball(rows, net["cols"], cal_m, rng_c)
            p_hi, p_lo = tails(nodf_scaled(rows, net["cols"]), null5)
            n_cal += 1
            if p_lo <= ONE_20:
                flagged_low += 1
            if p_hi <= ONE_20:
                flagged_high += 1
    allowed = largest_allowed(n_cal, ONE_20, Fraction(1, 100))
    mustfail("F-b1 matrices drawn from the N2 null itself (degrees of the %d focus networks, "
             "%d each, made by the swap sampler, tested by the curveball pipeline with m = %d) "
             "are not flagged more than chance" % (len(base), reps, cal_m),
             flagged_low <= allowed and flagged_high <= allowed,
             "p_low <= 1/20 on %d and p_high <= 1/20 on %d of %d; more than %d has probability "
             "below 1/100 at rate 1/20; %d ms"
             % (flagged_low, flagged_high, n_cal, allowed, ms_since(t0)))
    # planted structures with a known direction
    def planted_two_modules(rng_p):
        nr, nc = 12, 16
        while True:
            mat = [[0] * nc for _ in range(nr)]
            for r in range(nr):
                for c in range(nc):
                    same = (r < nr // 2) == (c < nc // 2)
                    # within a module 3 cells in 5 are links; between modules 1 in 25
                    if rng_p.randrange(25) < (15 if same else 1):
                        mat[r][c] = 1
            if all(sum(row) > 0 for row in mat) and all(
                    sum(mat[r][c] for r in range(nr)) > 0 for c in range(nc)):
                return mat

    def planted_specialists_apart(rng_p):
        """Anti-nested by construction: 5 generalist rows x 6 generalist
        columns form a dense core (4 cells in 5); the 7 specialist rows link
        only to the 10 specialist columns, one link per specialist column,
        every specialist row at least once. A specialist never shares a
        partner with a generalist, the opposite of nestedness."""
        nr, nc, core_r, core_c = 12, 16, 5, 6
        while True:
            mat = [[0] * nc for _ in range(nr)]
            for r in range(core_r):
                for c in range(core_c):
                    if rng_p.randrange(5) < 4:
                        mat[r][c] = 1
            for c in range(core_c, nc):
                mat[core_r + rng_p.randrange(nr - core_r)][c] = 1
            if all(sum(row) > 0 for row in mat) and all(
                    sum(mat[r][c] for r in range(nr)) > 0 for c in range(nc)):
                return mat

    planted_n = 20
    planted = {}
    for (tag, maker) in (("two-modules", planted_two_modules),
                         ("specialists-apart", planted_specialists_apart)):
        low = 0
        high = 0
        for trial in range(planted_n):
            rng_p = random.Random(seed + "|planted-%s|%d" % (tag, trial))
            mat = maker(rng_p)
            masks = matrix_to_masks(mat)
            null6, _differ = n2_curveball(masks, len(mat[0]), cal_m, rng_p)
            p_hi, p_lo = tails(nodf_scaled(masks, len(mat[0])), null6)
            if p_lo <= ONE_20:
                low += 1
            if p_hi <= ONE_20:
                high += 1
        planted[tag] = (low, high)
    mustfail("F-b2 planted anti-nested 12x16 matrices (specialists linked only to specialists, "
             "generalists only to generalists) ARE flagged with p_low <= 1/20 under N2 "
             "(at least 18 of 20) and never with p_high <= 1/20",
             planted["specialists-apart"][0] >= 18 and planted["specialists-apart"][1] == 0,
             "p_low flagged %d, p_high flagged %d of %d"
             % (planted["specialists-apart"][0], planted["specialists-apart"][1], planted_n))
    note("INFO", "F-b2 side result, not a check: 20 random two-module 12x16 matrices with "
                 "even degrees (3 in 5 within a module, 1 in 25 between) gave p_low <= 1/20 on "
                 "%d and p_high <= 1/20 on %d with m = %d. Plain modules with even degrees are "
                 "not pushed in one direction by NODF under N2. This was the first design "
                 "tried for F-b2; it did not reach the bar set for it (15 of 20 low; it gave 2 "
                 "of 20 on its first run), so it is kept here as a result and a design with a "
                 "known direction replaced it."
         % (planted["two-modules"][0], planted["two-modules"][1], cal_m))

    # (c) tampering with the receipt is detected
    victim = kept[len(kept) // 2]
    tampered = {k: (dict(v) if isinstance(v, dict) else v) for k, v in r_nets.items()}
    true_val = nodf_obs[victim]
    nudged = true_val + Fraction(1, 10 ** 30)
    tampered[victim]["nodf"] = "%d/%d" % (nudged.numerator, nudged.denominator)
    bad_t = compare_nodf(nodf_obs, tampered)
    base_bad = len(nodf_bad)
    victim_was_bad = any(b[0] == victim for b in nodf_bad)
    mustfail("F-c1 a receipt NODF altered by 1/10^30 (%s) is detected by the exact comparison"
             % victim,
             any(b[0] == victim for b in bad_t)
             and len(bad_t) == base_bad + (0 if victim_was_bad else 1),
             "mismatches before %d, after %d" % (base_bad, len(bad_t)))
    tampered2 = {k: (dict(v) if isinstance(v, dict) else v) for k, v in r_nets.items()}
    if isinstance(tampered2.get(victim, {}).get("links"), int):
        tampered2[victim]["links"] += 1
    mustfail("F-c2 a receipt link count altered by 1 is detected",
             len(compare_shapes(nets, tampered2)) == len(shape_bad) + 1)
    flipped = bytearray(raw_of[victim])
    flipped[len(flipped) // 2] ^= 1
    ok_flip, _why = manifest_ok("wol/" + victim + ".json", bytes(flipped))
    mustfail("F-c3 one flipped bit in a network file is detected by the manifest check",
             not ok_flip)

    note("INFO", "total run time %d ms" % ms_since(t_start))


def main(argv):
    parser = argparse.ArgumentParser(description="check_003 clean-room verifier for PREREG-002")
    parser.add_argument("--draws", type=int, default=999,
                        help="null draws per network per null (plan: 999; default 999)")
    parser.add_argument("--seed", type=str, default="bi0-check-003",
                        help="seed text for this script's own random streams")
    args = parser.parse_args(argv)
    try:
        require(19 <= args.draws <= 100000, "--draws must be between 19 and 100000")
        run(args.draws, args.seed)
    except CheckError as exc:
        print("FAIL internal requirement :: " + str(exc))
        print("RESULT FAIL (stopped early)")
        return 2
    except (OSError, ValueError, KeyError, TypeError, IndexError, StopIteration) as exc:
        print("FAIL unexpected input :: %s: %s" % (type(exc).__name__, exc))
        print("RESULT FAIL (stopped early)")
        return 2
    if FAILS:
        print("RESULT FAIL (%d of %d checks failed)" % (len(FAILS), NCHECK[0]))
        for name in FAILS:
            print("  failed: " + name)
        return 2
    print("RESULT PASS (%d checks)" % NCHECK[0])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
