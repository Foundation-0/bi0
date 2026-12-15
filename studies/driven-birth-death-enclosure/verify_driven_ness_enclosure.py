"""Finite stationary cuts. All rates and probabilities are exact."""
from fractions import Fraction as F
from itertools import product
from math import prod, factorial
from pathlib import Path
import json


def check(condition, label):
    if not condition:
        raise ValueError(label)


def trees(size, edges):
    """One outgoing arc per nonroot. Reject every directed cycle."""
    sums = []
    for root in range(size):
        others = [i for i in range(size) if i != root]
        choices = [[(v, q) for u, v, q in edges if u == i and q] for i in others]
        total = F(0)
        for selection in product(*choices):
            parent = dict(zip(others, selection))
            for start in others:
                seen = set()
                while start != root and start not in seen:
                    seen.add(start)
                    start = parent[start][0]
                if start != root:
                    break
            else:
                total += prod(q for _, q in selection)
        sums.append(total)
    return sums


def linear(b, d, g, h, extra, candidate):
    """Separate generator assembly, residual and normalized Gauss-Jordan solve."""
    n = len(b)
    a = [[F(0) for _ in range(n+1)] for _ in range(n+1)]
    for i in range(n):
        a[i+1][i] += b[i]
        a[i][i+1] += d[i]
    a[0][n] += g
    a[n][0] += h
    for u, v, q in extra:
        a[v][u] += q
    for j in range(n+1):
        a[j][j] = -sum(row[j] for row in a)
    if any(sum(x*y for x, y in zip(row, candidate)) for row in a):
        raise ArithmeticError("stationarity residual")
    rows = [row + [F(0)] for row in a[:-1]] + [[F(1)]*(n+2)]
    for j in range(n+1):
        pivot = next(i for i in range(j, n+1) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n+1):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    if [row[-1] for row in rows] != candidate:
        raise ArithmeticError("independent solve")


def stationary(b, d, g, h, extra=()):
    n = len(b)
    edges = [(i, i+1, q) for i, q in enumerate(b)]
    edges += [(i+1, i, q) for i, q in enumerate(d)]
    t = trees(n+1, edges + [(n, 0, g), (0, n, h)] + list(extra))
    p = [x/sum(t) for x in t]
    check(min(p) > 0 and sum(p) == 1, "probability")
    linear(b, d, g, h, extra, p)
    return t, p, [x*p[i]-y*p[i+1] for i, (x, y) in enumerate(zip(b, d))]


def cuts(p, m, envelope, parameter, d, current):
    # Use exact prefix before k. Propagate upper bounds from m through N.
    n = len(d)
    def factor(i, j):
        if envelope == "poisson":
            return parameter**(j-i)*factorial(i)/factorial(j)
        return parameter**(j-i)
    major = p[:m] + [p[m]*factor(m, j) - current*sum(
        factor(i+1, j)/d[i] for i in range(m, j)) for j in range(m, n+1)]
    check(all(x <= y for x, y in zip(p, major)), "pointwise envelope")
    result = []
    for k in range(1, n+1):
        first = max(m, k)
        base = sum(p[k:first])
        upper_mass = base + p[m]*sum(factor(m, j) for j in range(first, n+1))
        correction = current*sum(factor(i+1, j)/d[i]
                                 for j in range(first, n+1) for i in range(m, j))
        bound = upper_mass-correction
        prefix = sum(p[:k])
        lo = p[k]/(prefix+p[k])
        hi = bound/(prefix+bound)
        tail = sum(p[k:])
        check(lo <= tail <= hi <= 1, "flux cut")
        check(bound == sum(major[k:]), "unrolled correction")
        tilted = min(sum(x*z**j for j, x in enumerate(major))/z**k
                     for z in map(F, range(1, 2*n+2)))
        check(tail <= tilted, "Chernoff")
        result.append(dict(k=k, chernoff_upper=min(F(1), tilted), lower=lo, tail=tail, upper=hi, correction=correction))
    return result


def ring(b, d, m, mode, a):
    n = len(b)
    check(n == len(d) >= 2 and min(b+d) > 0 and 0 <= m < n, "domain")
    check(a > 0 and (mode == "poisson" or mode == "geometric" and a < 1), "scale")
    w = [F(1)]
    for i in range(n):
        ratio = b[i]/d[i]
        if i >= m:
            check(ratio <= (a/(i+1) if mode == "poisson" else a), "envelope")
        w.append(w[-1]*ratio)
    eq = [x/sum(w) for x in w]
    ref = cuts(eq, m, mode, a, d, F(0))
    runs = []
    balance = prod(b)/prod(d)
    for g, h in [(0, 0), (1, 0), (3, 0), (0, 1), (0, 3),
                 (1, balance), (2, balance), (1, 2*balance)]:
        g, h = F(g), F(h)
        t, p, currents = stationary(b, d, g, h)
        delta = g*prod(b)-h*prod(d)
        j = g*p[-1]-h*p[0]
        check(j*sum(t) == delta and all(x == j for x in currents), "cycle")
        check(j or p == eq, "balanced law")
        for i in range(n):
            check(p[i+1] == b[i]/d[i]*p[i]-j/d[i], "recurrence")
            check(not j or (b[i]/d[i]-p[i+1]/p[i])*j > 0, "ratio sign")
        bounds = cuts(p, m, mode, a, d, j)
        breaks = []
        for row, old in zip(bounds, ref):
            check(not j or (old["tail"]-row["tail"])*j > 0, "tail sign")
            if j > 0:
                check(row["upper"] < old["upper"], "tightened cut")
            if row["tail"] > old["upper"]:
                breaks.append(row["k"])
        affinity = g*balance/h if h else ("+infinity" if g else "undefined")
        runs.append(dict(gamma=g, delta=h, cycle_difference=delta, exp_A=affinity,
                         trees=t, pi=p, J=j, cuts=bounds, broken_cuts=breaks))
    for i in range(n):
        tails = [runs[z]["cuts"][i]["tail"] for z in (2, 1, 0, 3, 4)]
        check(all(x < y for x, y in zip(tails, tails[1:])), "drive monotonicity")
    check(runs[3]["broken_cuts"], "reverse witness")
    return dict(birth=b, death=d, weights=w, m=m, mode=mode, scale=a, runs=runs)


def main():
    rings = [ring([F(1)]*n, list(map(F, range(1, n+1))), 0, "poisson", F(1))
             for n in (2, 3, 6)]
    rings += [ring(list(map(F, [2, 1, 1, 1])), list(map(F, [1, 3, 4, 3])),
                   1, "geometric", F(1, 2)),
              ring([F(2, 3)]*5, list(map(F, range(1, 6))), 1, "poisson", F(3, 4))]
    extra = [(2, 0, F(2)), (1, 3, F(1))]
    t, p, currents = stationary([F(1)]*3, [F(1)]*3, F(0), F(0), extra)
    check(min(currents) < 0 < max(currents), "two cycles")
    cert = dict(all_checks_passed=True, rings=rings,
                two_cycles=dict(unit_path=True, chords=extra, trees=t, pi=p, currents=currents))
    path = Path(__file__).with_name("DRIVEN_NESS_ENCLOSURE_CERT.json")
    path.write_text(json.dumps(cert, default=str, sort_keys=True, indent=2)+"\n", encoding="utf8")
    print("all_checks_passed: true")


if __name__ == "__main__":
    main()
