"""Exact witness evaluation, independent identities and single-site mutations."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


class Violation(ValueError):
    """A mathematical check failed."""


def require(ok, name):
    if not ok:
        raise Violation(name)


SITES = (
    "protected", "clutter", "uniform", "reference", "curvature", "square",
    "majority", "hebb", "overlap", "baseline", "penalty", "update", "score", "margin",
    "slow", "spindle", "ripple", "slot", "gate", "burst",
    "wake", "clearance", "denominator", "awake",
    "pushthrough", "dream_num", "dream_den", "ridge_regime",
)


class Operator:
    """Index zero selects the specified operator. Change one expression per trial."""

    def __init__(self, site=None, variant=0):
        self.site = site
        self.variant = variant

    def __call__(self, site, correct, first, second, third, fourth):
        if self.site == site:
            return (correct, first, second, third, fourth)[self.variant]
        return correct


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def shy(op):
    t, u, h = (2, -1, 0, 0), (0, 0, 8, -5), (2, 3, 0, 0)
    w = [x + y for x, y in zip(t, u)]
    require(dot(t, u) == 0 and all(z * y == 0 for z, y in zip(h, u)), "nullspace")

    def norm(v):
        return sum(op("square", x*x, x, abs(x), x*x*x, -x*x) for x in v)

    for a, b in ((3, 4), (1, 2), (2, 5)):
        for k in (1, 3):
            A, B = a**k, b**k

            def scale(x, y):
                return (op("protected", B*x, A*x, x, -B*x, 0)
                        + op("clutter", A*y, B*y, y, -A*y, 0))

            def loss(v):
                total = 0
                for x, y, coeff in zip(v, w, h):
                    z = x - op("reference", B*y, A*y, y, -B*y, 0)
                    total += op("curvature", coeff*z*z, z*z, coeff*z, -coeff*z*z, 0)
                return total

            scaled = [scale(x, y) for x, y in zip(t, u)]
            uniform = [op("uniform", A*x, B*x, x, -A*x, 0) for x in w]
            missing = [scale(t[0], 0), scale(0, t[1]), *scaled[2:]]
            costs = [loss(v) for v in (scaled, uniform, missing)]
            require(costs == [0, 11*(A-B)**2, 3*(A-B)**2], "calibration")
            original, after = B*B*norm(w), norm(scaled)
            require(original - after == (B*B - A*A)*dot(u, u) > 0, "energy drop")
            require(after == B*B*dot(t, t) + A*A*dot(u, u), "Pythagoras")
            peak = max(map(abs, scaled))
            require(peak < B*max(map(abs, w)), "clutter peak")
            for x, y, z in zip(t, u, scaled):
                require(Fraction(z, B) == x + Fraction(a, b)**k*y, "iteration")
            yield [a, b, k, *costs, original, after, peak]


def rem(op):
    for n in (4, 8):
        a = [1]*n
        b = [1, -1]*(n//2)
        c = [1, 1, -1, -1]*(n//4)
        pats = (a, b, c)
        orth = [x*y for x, y in zip(b, c)]
        votes = [sum(col) for col in zip(*pats)]
        s = [op("majority", 1 if z > 0 else -1, z, -z, 1, -1) for z in votes]
        require(dot(s, s) == n and all(2*dot(s, v) == n for v in pats), "overlaps")

        def field(x, u, p, q):
            overlap = sum(op("overlap", i*j, i+j, i-j, i, -i*j) for i, j in zip(u, x))
            out = []
            for i, bit in enumerate(u):
                base = 0
                for v in pats:
                    d, z = dot(v, x), v[i]
                    base += op("hebb", d*z, d+z, d-z, d, -d*z)
                old = op("baseline", q*base, p*base, base, -q*base, 0)
                penalty = op("penalty", p*overlap*bit, q*overlap*bit,
                             overlap*bit, p*overlap, p*bit)
                out.append(op("update", old-penalty, old+penalty, penalty-old, old, -penalty))
            return out

        # Flip one bit. At n = 8 the positive overlap is 6, distinct from n/2.
        probe = [*a[:-1], -1]
        overlap = dot(probe, a)
        for p, q in ((n-1, overlap), (n, overlap), (n+1, overlap)):
            y = field(a, probe, p, q)
            require(y[:-1] == [q*n-p*overlap]*(n-1) and y[-1] == q*n+p*overlap,
                    "general overlap boundary")

        for p, q in ((1, 3), (1, 2), (2, 3), (1, 1), (3, 2), (2, 1), (5, 2)):
            require(all(field(v, orth, p, q) == [q*n*x for x in v] for v in pats),
                    "orthogonal preservation")
            gain = -dot(orth, field(orth, orth, p, q))
            require(gain == p*n*n, "orthogonal energy")
            scores, minima = [], []
            for v in (*pats, s):
                y = field(v, s, p, q)
                score = sum(op("score", i*j, i+j, i-j, j*j, -i*j) for i, j in zip(v, y))
                margins = [op("margin", i*j, j, -j, i, abs(j)) for i, j in zip(v, y)]
                for i, margin in enumerate(margins):
                    rhs = q*s[i]*votes[i]-2*p if v is s else 2*q-p*v[i]*s[i]
                    require(2*margin == n*rhs, "local field")
                require(score == sum(margins), "score")
                scores.append(score)
                minima.append(min(margins))
            gap = Fraction(scores[0] - scores[3], 2*q)
            require(gap == Fraction((q+3*p)*n*n, 8*q), "energy gap")
            require(all(2*m == n*(2*q-p) for m in minima[:3]), "overdose")
            require(2*minima[3] == n*(q-2*p), "majority threshold")
            yield [n, p, q, gain, scores[0], scores[3], *minima, gap.numerator, gap.denominator]


def pac(op):
    for r in (2, 3, 4, 6, 8):
        for cycles in (1, 3):
            half = r*r
            T = 2*cycles*half
            signals = [[], [], []]
            bursts = [[] for _ in range(r)]
            for t in range(T):
                phase = t % (2*half)
                up = phase < half
                j = t % half // r
                slow = op("slow", 1 if up else -1, 1, -1, int(up), 1 if phase <= half else -1)
                mid = op("spindle", (-1)**(t//r % 2), 1, -1, (-1)**(t % 2), (-1)**(j % 2))
                fast = op("ripple", (-1)**(t % 2), 1, -1, (-1)**(t % 2 + 1), t % 2)
                slot = op("slot", j, t % r, (j+1) % r, phase//r, 0)
                require((slow, mid, fast) == (1-2*(phase//half), 1-2*(t//r % 2),
                                               1-2*(t % 2)), "wave clocks")
                require(slot == (t//r) % r, "slot clock")
                for signal, value in zip(signals, (slow, mid, fast)):
                    signal.append(value)
                for b in range(r):
                    gate = op("gate", int(up and slot == b), int(up), int(slot == b),
                              int(up or slot == b), int(up and slot != b))
                    burst = op("burst", gate*fast, gate, fast, gate*mid, -gate*fast)
                    require(burst == (fast if b*r <= phase < (b+1)*r else 0), "support")
                    bursts[b].append(burst)
            dc = list(map(sum, signals))
            cross = [dot(signals[i], signals[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
            if r % 2 == 0:
                require(not any(dc + cross + list(map(sum, bursts))), "Walsh balance")
            for i, x in enumerate(bursts):
                for j, y in enumerate(bursts):
                    require(dot(x, y) == (r*cycles if i == j else 0), "burst Gram matrix")
            yield [r, cycles, T, *dc, *cross, dot(bursts[0], bursts[0]),
                   dot(bursts[0], bursts[1]), sum(bursts[0])]


def gly(op):
    for p, q, d in ((1, 2, 3), (2, 5, 6), (3, 4, 2)):
        ceiling = Fraction(p*d, q-p)
        for x in (0, int(ceiling), 11):
            num, den, awake = x, 1, x
            for k in range(7):
                actual = Fraction(num, den)
                require(den == q**k and actual == ceiling + Fraction(p, q)**k*(x-ceiling),
                        "closed form")
                require(awake == x+k*d, "linear orbit")
                if x == 0:
                    require(0 <= actual < ceiling and actual+d < Fraction(q*d, q-p), "ceiling")
                    if k == p+1:
                        require(awake > ceiling, "unbounded wake")
                yield [p, q, d, x, k, num, den, awake]
                load = op("wake", d*den, d, d+den, den, -d*den)
                nxt = op("clearance", p*(num+load), p*num+load, q*(num+load),
                         p*num-load, p*load)
                if x == 0:
                    require(nxt > q*num, "strict growth")
                num = nxt
                den = op("denominator", den*q, den*p, den+q, q, den*(q-p))
                awake = op("awake", awake+d, awake-d, d, awake*d, awake+1)


def dreaming(op):
    n = 4
    gbar = ((1, 1, 1, 1), (1, 1, 1, -1))
    kmat = [[dot(gbar[i], gbar[j]) for j in range(2)] for i in range(2)]
    gmat = [[sum(gbar[r][i] * gbar[r][j] for r in range(2)) for j in range(n)] for i in range(n)]
    sup_v, sub_v, null_v, gen_v = (2, 2, 2, 0), (0, 0, 0, 2), (1, -1, 0, 0), (1, 2, -1, 3)

    def mat_vec(m, v):
        return [dot(r, v) for r in m]

    require(mat_vec(gmat, sup_v) == [6 * x for x in sup_v], "super eigen")
    require(mat_vec(gmat, sub_v) == [2 * x for x in sub_v], "sub eigen")
    require(mat_vec(gmat, null_v) == [0] * n, "null eigen")

    prev_sup, prev_sub, prev_kappa = None, None, None
    for tn, td in ((1, 2), (1, 1), (2, 1), (4, 1)):
        for x in (sup_v, sub_v, null_v, gen_v):
            gx = mat_vec(gmat, x)
            lhs = mat_vec(gbar, [n * td * x[i] + tn * gx[i] for i in range(n)])
            y = mat_vec(gbar, x)
            ky = mat_vec(kmat, y)
            rhs = [op("pushthrough", n * td * y[i] + tn * ky[i],
                      n * tn * y[i] + td * ky[i], n * td * y[i] - tn * ky[i],
                      n * td * y[i], tn * ky[i]) for i in range(2)]
            require(lhs == rhs, "pushthrough")

        a00, a01 = n * td + tn * kmat[0][0], tn * kmat[0][1]
        det_ap = a00 * a00 - a01 * a01
        require(det_ap == (n * td + 6 * tn) * (n * td + 2 * tn) > 0, "resolvent det")
        scale = n * (td + tn)
        for x in (sup_v, sub_v, null_v, gen_v):
            y = mat_vec(gbar, x)
            z0 = a00 * y[0] - a01 * y[1]
            z1 = -a01 * y[0] + a00 * y[1]
            w = [scale * (gbar[0][i] * z0 + gbar[1][i] * z1) for i in range(n)]
            gw = mat_vec(gmat, w)
            gx = mat_vec(gmat, x)
            for i in range(n):
                require(n * td * w[i] + tn * gw[i] == det_ap * scale * gx[i], "woodbury resolvent")
            if x is sup_v:
                for i in range(n):
                    require(w[i] * (n * td + 6 * tn) == det_ap * scale * 6 * x[i], "dream sup action")
            elif x is sub_v:
                for i in range(n):
                    require(w[i] * (n * td + 2 * tn) == det_ap * scale * 2 * x[i], "dream sub action")
            elif x is null_v:
                require(w == [0] * n, "dream null action")

        t_frac = Fraction(tn, td)
        a_frac = Fraction(n, 1) / t_frac
        phis = {}
        for lam in (0, 2, 4, 6):
            num = op("dream_num", n * (td + tn) * lam, n * (td - tn) * lam,
                     (td + tn) * lam, n * tn * lam, n * td * lam)
            den = op("dream_den", n * td + tn * lam, n * tn + td * lam,
                     n * td - tn * lam, n * td, tn * lam)
            require(den > 0, "dream den pos")
            phi = Fraction(num, den)
            ridge_raw = op("ridge_regime", tn * lam, td * lam, n * td,
                           tn * lam + n * td, (tn + td) * lam)
            ridge = Fraction(ridge_raw, den)
            require(ridge == Fraction(lam, 1) / (lam + a_frac), "tikhonov schur")
            require(phi == (n * (1 + t_frac) / t_frac) * ridge, "dream tikhonov equiv")
            require(phi - n == Fraction(n * td * (lam - n), den), "distance contraction")
            if lam == 0:
                require(phi == 0 and ridge == 0, "nullspace mode")
            elif lam == n:
                require(phi == n, "orthogonal fixed point")
            elif lam > n:
                require(n < phi < lam, "super contraction")
            else:
                require(lam < phi < n, "sub lift")
            if tn * lam == n * td:
                require(ridge == Fraction(1, 2), "crossover")
            elif tn * lam > n * td:
                k = (tn * lam) // (n * td)
                require(ridge >= Fraction(k, k + 1), "rem whitening regime")
            elif lam > 0:
                k = (n * td) // (tn * lam)
                require(ridge <= Fraction(1, k + 1), "shy contraction regime")
            phis[lam] = (num, den, phi, ridge)

        require(phis[0][2] < phis[2][2] < phis[4][2] < phis[6][2], "monotone lambda")
        kappa = phis[6][2] / phis[2][2]
        require(kappa < Fraction(6, 2), "whitening ratio")
        if prev_sup is not None:
            require(phis[6][2] < prev_sup and phis[2][2] > prev_sub and kappa < prev_kappa,
                    "monotone depth")
        prev_sup, prev_sub, prev_kappa = phis[6][2], phis[2][2], kappa

        for lam in (0, 2, 4, 6):
            num, den, phi, ridge = phis[lam]
            yield [n, tn, td, lam, num, den,
                   phi.numerator, phi.denominator,
                   ridge.numerator, ridge.denominator,
                   kappa.numerator, kappa.denominator]


def evaluate(op):
    return {name: list(check(op)) for name, check in
            (("shy", shy), ("rem", rem), ("pac", pac),
             ("glymphatic", gly), ("dreaming", dreaming))}


def certificate():
    rows = evaluate(Operator())
    killed = 0
    for site in SITES:
        for variant in range(1, 5):
            try:
                evaluate(Operator(site, variant))
            except Violation:
                killed += 1
            else:
                raise RuntimeError(f"surviving mutation {site}/{variant}")
    return dict(all_pass=True, mutants_killed=killed, mutants_total=4*len(SITES), **rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    result = certificate()
    data = json.dumps(result, separators=(",", ":")).replace("],[", "],\n[")
    args.out.write_bytes((data + "\n").encode("ascii"))
    print(f"Exact checks passed, {result['mutants_killed']}/{result['mutants_total']} killed")


if __name__ == "__main__":
    main()
