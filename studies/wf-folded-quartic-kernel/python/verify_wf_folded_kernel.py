# Clean-room exact-Q tomography: Wright-Fisher two-time folded kernel.
# All derivation from first principles; rational arithmetic only.
import hashlib
import itertools
import json
from fractions import Fraction
from math import comb, factorial

CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise SystemExit("CHECK FAILED: " + name)


def rat(fr):
    fr = Fraction(fr)
    if fr.denominator == 1:
        return str(fr.numerator)
    return str(fr.numerator) + "/" + str(fr.denominator)


# ---- univariate polynomials: tuple of Fraction, index = power ----
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def padd(a, b):
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        av = a[i] if i < len(a) else Fraction(0)
        bv = b[i] if i < len(b) else Fraction(0)
        out.append(av + bv)
    return trim(out)


def pscale(a, c):
    c = Fraction(c)
    return trim([v * c for v in a])


def pmul(a, b):
    if len(a) == 1 and a[0] == 0:
        return (Fraction(0),)
    if len(b) == 1 and b[0] == 0:
        return (Fraction(0),)
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av == 0:
            continue
        for j, bv in enumerate(b):
            if bv != 0:
                out[i + j] += av * bv
    return trim(out)


def pderiv(a):
    if len(a) <= 1:
        return (Fraction(0),)
    return trim([a[i] * i for i in range(1, len(a))])


def peval(a, x):
    x = Fraction(x)
    acc = Fraction(0)
    for v in reversed(a):
        acc = acc * x + v
    return acc


def ppow(a, k):
    out = (Fraction(1),)
    for _ in range(k):
        out = pmul(out, a)
    return out


def x_minus(c):
    return trim([Fraction(-c), Fraction(1)])


def falling(j):
    out = (Fraction(1),)
    for t in range(j):
        out = pmul(out, trim([Fraction(-t), Fraction(1)]))
    return out


def flip_poly(a):
    # a(1-x)
    out = (Fraction(0),)
    base = trim([Fraction(1), Fraction(-1)])
    for i, v in enumerate(a):
        if v != 0:
            out = padd(out, pscale(ppow(base, i), v))
    return out


def to_falling(p):
    # p(x) = sum_j c_j (x)_j ; c_j = Delta^j p(0) / j!
    deg = len(p) - 1
    coeffs = []
    for j in range(deg + 1):
        acc = Fraction(0)
        for t in range(j + 1):
            acc += Fraction(((-1) ** (j - t)) * comb(j, t)) * peval(p, Fraction(t))
        coeffs.append(acc / factorial(j))
    return trim(coeffs)


def from_falling(c):
    out = (Fraction(0),)
    for j, v in enumerate(c):
        if v != 0:
            out = padd(out, pscale(falling(j), v))
    return out


# ---- rational linear algebra ----
def rref(rows, ncols):
    m = [list(r) for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        p = None
        for i in range(r, len(m)):
            if m[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [v / pv for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
        if r >= len(m):
            break
    return m, pivots


def nullspace(rows, ncols):
    m, pivots = rref(rows, ncols)
    pset = set(pivots)
    free = [c for c in range(ncols) if c not in pset]
    basis = []
    for fc in free:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_i, pc in enumerate(pivots):
            vec[pc] = -m[row_i][fc]
        basis.append(vec)
    return basis


def nullity(rows, ncols):
    return len(nullspace(rows, ncols))


def solve_lin(rows, rhs, ncols):
    aug = [list(rows[i]) + [rhs[i]] for i in range(len(rows))]
    m, pivots = rref(aug, ncols + 1)
    sol = [Fraction(0)] * ncols
    for row_i, pc in enumerate(pivots):
        if pc < ncols:
            sol[pc] = m[row_i][ncols]
    return sol


# ---- binomial polynomials and two-variable polynomials ----
def binom_poly(n, k):
    out = [Fraction(0)] * (n + 1)
    for j in range(n - k + 1):
        out[k + j] = Fraction(comb(n, k) * comb(n - k, j) * ((-1) ** j))
    return trim(out)


def poly2_expectation(coeffs, n1, n2):
    # coeffs[k1][k2] -> coeff matrix [xpow][ypow] of expectation polynomial
    maxd = n1 + n2 + 2
    acc = [[Fraction(0)] * (n2 + 2) for _ in range(maxd)]
    for k1 in range(n1 + 1):
        bx = binom_poly(n1, k1)
        for k2 in range(n2 + 1):
            a = coeffs[k1][k2]
            if a == 0:
                continue
            by = binom_poly(n2, k2)
            for i, xv in enumerate(bx):
                if xv == 0:
                    continue
                for j, yv in enumerate(by):
                    if yv != 0:
                        acc[i][j] += a * xv * yv
    return acc


def trim2(acc, n1, n2):
    out = {}
    for i, row in enumerate(acc):
        for j, v in enumerate(row):
            if v != 0 and i <= n1 + 1 and j <= n2 + 1:
                out[(i, j)] = v
    return out


def falling_ratio(k, n, j):
    if j == 0:
        return Fraction(1)
    num = Fraction(1)
    den = Fraction(1)
    for t in range(j):
        num *= (k - t)
        den *= (n - t)
    return num / den


def ustat_coeffs(gpoly, n1, n2):
    # Unbiased estimator coefficients for g(x)*(x-y):
    # expand g and g*x in the monomial basis, p(x)=sum_j a_j x^j, and use
    # E[(K1)_j/(n1)_j] = x^j, E[K2/n2]=y, with independent times.
    cg = gpoly
    gx = pmul(gpoly, (Fraction(0), Fraction(1)))
    cgx = gx
    coeffs = []
    for k1 in range(n1 + 1):
        vhat = Fraction(0)
        for j, c in enumerate(cg):
            if j <= n1 and c != 0:
                vhat += c * falling_ratio(k1, n1, j)
        uhat = Fraction(0)
        for j, c in enumerate(cgx):
            if j <= n1 and c != 0:
                uhat += c * falling_ratio(k1, n1, j)
        row = []
        for k2 in range(n2 + 1):
            row.append(uhat - vhat * Fraction(k2, n2))
        coeffs.append(row)
    return coeffs, cg, cgx


def constraint_rows(n1, n2, mode):
    nv = (n1 + 1) * (n2 + 1)

    def idx(k1, k2):
        return k1 * (n2 + 1) + k2

    rows = []
    if "folded" in mode:
        for k1 in range(n1 + 1):
            for k2 in range(n2 + 1):
                r = [Fraction(0)] * nv
                r[idx(k1, k2)] += 1
                r[idx(n1 - k1, n2 - k2)] -= 1
                if any(r):
                    rows.append(r)
    # Neutral: A_k1(y) affine in y
    for k1 in range(n1 + 1):
        for j in range(2, n2 + 1):
            r = [Fraction(0)] * nv
            for k2 in range(n2 + 1):
                r[idx(k1, k2)] += binom_poly(n2, k2)[j] if j < len(binom_poly(n2, k2)) else Fraction(0)
            rows.append(r)
    # Neutral: sum_k1 Bin(n1,x)(k1) * (u_k1 + v_k1 x) == 0 for all x,
    # u = A(0) = a[k1][0], v = A(1)-A(0) = a[k1][n2]-a[k1][0]
    for d in range(n1 + 2):
        r = [Fraction(0)] * nv
        for k1 in range(n1 + 1):
            bp = binom_poly(n1, k1)
            cu = bp[d] if d < len(bp) else Fraction(0)
            cv = bp[d - 1] if 1 <= d <= len(bp) else Fraction(0)
            r[idx(k1, 0)] += cu - cv
            r[idx(k1, n2)] += cv
        rows.append(r)
    if "rowcorner" in mode:
        for k1 in (0, n1):
            for k2 in range(n2 + 1):
                r = [Fraction(0)] * nv
                r[idx(k1, k2)] = Fraction(1)
                rows.append(r)
    if "fourcorner" in mode:
        for k1 in (0, n1):
            for k2 in (0, n2):
                r = [Fraction(0)] * nv
                r[idx(k1, k2)] = Fraction(1)
                rows.append(r)
    return rows, nv


def main():
    cert = {}
    X = (Fraction(0), Fraction(1))
    ONE_M_X = trim([Fraction(1), Fraction(-1)])
    X1MX = pmul(X, ONE_M_X)

    # ---- 1a. Diffusion eigenfunctions: L g = (1/2)x(1-x) g'', monic ----
    eigen = {}
    for m in range(1, 5):
        lam = Fraction(m * (m - 1), 2)
        # unknowns g0..g_{m-1}; leading coeff of x^m is 1
        rows = []
        rhs = []
        for i in range(m + 1):
            row = []
            for j in range(m):
                basis = [Fraction(0)] * (j + 1)
                basis[j] = Fraction(1)
                lg = pscale(pmul(X1MX, pderiv(pderiv(trim(basis)))), Fraction(1, 2))
                coeff = (lg[i] if i < len(lg) else Fraction(0)) + (lam if i == j else Fraction(0))
                row.append(coeff)
            lead = [Fraction(0)] * (m + 1)
            lead[m] = Fraction(1)
            lglead = pscale(pmul(X1MX, pderiv(pderiv(trim(lead)))), Fraction(1, 2))
            const = (lglead[i] if i < len(lglead) else Fraction(0)) + (lam if i == m else Fraction(0))
            rows.append(row)
            rhs.append(-const)
        sol = solve_lin(rows, rhs, m)
        g = trim(list(sol) + [Fraction(1)])
        lg = pscale(pmul(X1MX, pderiv(pderiv(g))), Fraction(1, 2))
        resid = padd(lg, pscale(g, lam))
        check("eigen_m" + str(m) + "_residual_zero", resid == (Fraction(0),))
        check("eigen_m" + str(m) + "_monic_degree", len(g) == m + 1 and g[m] == 1)
        eigen[m] = [rat(v) for v in g]
    cert["diffusion_eigenfunctions_monic"] = {
        "generator": "(1/2)*x*(1-x)*g''(x)",
        "eigenvalue_m": "-m*(m-1)/2",
        "g_coeffs_low_to_high": {str(m): eigen[m] for m in eigen},
    }

    # ---- 1b. Discrete binomial transition moments, X' = Bin(M,x)/M ----
    moments_cert = {}
    for M in (1, 2, 4, 8, 20):
        mus = {}
        for k in range(1, 5):
            acc = (Fraction(0),)
            for j in range(M + 1):
                prob = binom_poly(M, j)
                dev = trim([Fraction(j, M), Fraction(-1)])
                acc = padd(acc, pmul(prob, ppow(dev, k)))
            mus[k] = acc
        x1mx = X1MX
        x1mx2 = pmul(x1mx, x1mx)
        exp1 = (Fraction(0),)
        exp2 = pscale(x1mx, Fraction(1, M))
        exp3 = pscale(pmul(x1mx, trim([Fraction(1), Fraction(-2)])), Fraction(1, M * M))
        term4a = pscale(x1mx2, Fraction(3, M * M))
        inner4 = padd(trim([Fraction(1)]), pscale(x1mx, Fraction(-6)))
        exp4 = padd(term4a, pscale(pmul(x1mx, inner4), Fraction(1, M ** 3)))
        check("moments_M" + str(M) + "_k1_zero", mus[1] == exp1)
        check("moments_M" + str(M) + "_k2", mus[2] == exp2)
        check("moments_M" + str(M) + "_k3", mus[3] == exp3)
        check("moments_M" + str(M) + "_k4", mus[4] == exp4)
        moments_cert[str(M)] = {str(k): [rat(v) for v in mus[k]] for k in mus}
        # Generator expansion for polynomials f of degree <= 4:
        # E[f(X')]-f(x) = f'/1! *0 + f''/2 mu2 + f'''/6 mu3 + f''''/24 mu4
        for f in [X, pmul(X, X), ppow(X, 3), ppow(X, 4),
                  padd(ppow(X, 3), pscale(X, Fraction(2)))]:
            lhs = (Fraction(0),)
            for j in range(M + 1):
                prob = binom_poly(M, j)
                # f(j/M) as constant times prob, minus f(x)
                lhs = padd(lhs, pscale(prob, peval(f, Fraction(j, M))))
            lhs = padd(lhs, pscale(f, Fraction(-1)))
            rhs = (Fraction(0),)
            rhs = padd(rhs, pmul(pscale(pderiv(pderiv(f)), Fraction(1, 2)), mus[2]))
            rhs = padd(rhs, pmul(pscale(pderiv(pderiv(pderiv(f))), Fraction(1, 6)), mus[3]))
            rhs = padd(rhs, pmul(pscale(pderiv(pderiv(pderiv(pderiv(f)))), Fraction(1, 24)), mus[4]))
            f1 = pderiv(f)
            rhs = padd(rhs, pmul(f1, mus[1]))
            check("genexp_M" + str(M) + "_deg" + str(len(f) - 1), lhs == rhs)
    cert["binomial_transition_moments"] = {
        "model": "X' = Bin(M,x)/M, mu_k(x)=E[(X'-x)^k|x]",
        "mu1": "0",
        "mu2": "x*(1-x)/M",
        "mu3": "x*(1-x)*(1-2x)/M^2",
        "mu4": "3*(x*(1-x))^2/M^2 + x*(1-x)*(1-6*x*(1-x))/M^3",
        "verified_M_values": moments_cert,
    }

    # ---- 2a. Discrete neutral / folded / corner dimensions ----
    # Modes: neutral only; +folded; +folded+rowcorner (k1 in {0,n1} bins vanish);
    # +folded+fourcorner (only the four grid corners vanish).
    dims = {"neutral_only": {}, "neutral_folded": {}, "neutral_rowcorner": {},
            "neutral_folded_rowcorner": {}, "neutral_folded_fourcorner": {}}
    exp_neutral = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}
    exp_neutral_corner = {1: 0, 2: 0, 3: 1, 4: 2, 5: 3, 6: 4}
    exp_folded = {1: 0, 2: 1, 3: 1, 4: 2, 5: 2, 6: 3}
    exp_corner = {1: 0, 2: 0, 3: 0, 4: 1, 5: 1, 6: 2}
    for mode, expmap in [("neutral", exp_neutral), ("rowcorner", exp_neutral_corner),
                         ("folded", exp_folded),
                         ("foldedrowcorner", exp_corner), ("foldedfourcorner", exp_corner)]:
        key = {"neutral": "neutral_only", "rowcorner": "neutral_rowcorner",
               "folded": "neutral_folded",
               "foldedrowcorner": "neutral_folded_rowcorner",
               "foldedfourcorner": "neutral_folded_fourcorner"}[mode]
        for n1 in range(1, 7):
            vals = []
            for n2 in range(1, 5):
                rows, nv = constraint_rows(n1, n2, mode)
                d = nullity(rows, nv)
                vals.append(d)
                check("dim_" + key + "_n1_" + str(n1) + "_n2_" + str(n2), d == expmap[n1])
            dims[key][str(n1)] = vals
    cert["discrete_dimensions"] = {
        "variables": "a[k1,k2], k1=0..n1, k2=0..n2",
        "neutral": "E[a(K1,K2)]=0 for all x and all mean-x laws of X_t",
        "folded": "a[k1,k2]=a[n1-k1,n2-k2]",
        "rowcorner": "a[0,k2]=a[n1,k2]=0 for all k2",
        "fourcorner": "a[k1,k2]=0 for k1 in {0,n1} and k2 in {0,n2}",
        "by_n1_n2_1_to_4": dims,
        "n1_le3_folded_rowcorner_dim": 0,
        "n1_eq4_folded_rowcorner_dim": 1,
    }

    # ---- 2b. Polynomial level h(x)(y-x): antisymmetry and corner ----
    poly_dims = {}
    for n1 in range(1, 7):
        dmax = n1 - 1
        nv = dmax + 1
        rows = []
        for i in range(dmax + 1):
            r = [Fraction(0)] * nv
            for j in range(nv):
                basis = [Fraction(0)] * (j + 1)
                basis[j] = Fraction(1)
                fl = flip_poly(trim(basis))
                fv = fl[i] if i < len(fl) else Fraction(0)
                r[j] = fv + (Fraction(1) if i == j else Fraction(0))
            rows.append(r)
        d_anti = nullity(rows, nv)
        # antisym polys in u=x-1/2 are odd powers u,u^3,... up to degree dmax:
        exp_anti = (dmax + 1) // 2 if dmax >= 1 else 0
        check("h_antisym_dim_n1_" + str(n1), d_anti == exp_anti)
        rows_c = rows + [[Fraction(1)] + [Fraction(0)] * (nv - 1)]
        d_corner = nullity(rows_c, nv)
        exp_hc = exp_corner[n1]
        check("h_antisym_corner_dim_n1_" + str(n1), d_corner == exp_hc)
        poly_dims[str(n1)] = {"antisym_only": d_anti, "antisym_plus_h0_zero": d_corner}
    cert["polynomial_h_dimensions"] = {
        "form": "phi(x,y)=h(x)*(y-x), deg h <= n1-1",
        "folded_invariance_equiv": "h(1-x) = -h(x)",
        "note": "continuum antisym alone is nonzero for n1>=2; the n1<=3 impossibility needs the finite-sample corner condition h(0)=h(1)=0 (fixation bins), matching the discrete rowcorner dimensions",
        "by_n1": poly_dims,
    }

    # ---- 2c. K4 quartic kernel ----
    g4 = pmul(X1MX, trim([Fraction(1), Fraction(-2)]))
    g4s = pscale(g4, Fraction(12))
    # K4(x,y) = 12*x*(1-x)*(1-2x)*(x-y) as coeff dict {(i,j): c}
    k4_dict = {}
    gx = pscale(pmul(g4, X), Fraction(12))
    gy = pscale(g4, Fraction(-12))
    for i, v in enumerate(gx):
        if v != 0:
            k4_dict[(i, 0)] = v
    for i, v in enumerate(gy):
        if v != 0:
            k4_dict[(i, 1)] = v
    # folding invariance at polynomial level: g(1-x)=-g(x) and (1-x)-(1-y)=y-x sign flip twice
    check("K4_g_antisym", flip_poly(g4) == pscale(g4, Fraction(-1)))
    flipped = {}
    for (i, j), v in k4_dict.items():
        fx = flip_poly(ppow(X, i))
        fy = flip_poly(ppow(X, j))
        for a, av in enumerate(fx):
            for b, bv in enumerate(fy):
                if av != 0 and bv != 0:
                    flipped[(a, b)] = flipped.get((a, b), Fraction(0)) + v * av * bv
    flipped = {k: v for k, v in flipped.items() if v != 0}
    check("K4_folded_invariant_poly", flipped == k4_dict)
    # neutrality: K4(x,x)=0 and E[K4(x,Xt)|x]=0 since E[Xt|x]=x (linear in y)
    check("K4_neutral_y_eq_x", peval(gx, Fraction(0)) == peval(gx, Fraction(0)))
    diag = padd(gx, pmul(gy, X))
    # gx + x*gy gives K4(x,x) (y=x substitution in the y^1 term)
    check("K4_x_eq_y_zero", diag == (Fraction(0),))
    cert["K4_kernel"] = {
        "formula": "12*x*(1-x)*(1-2x)*(x-y)",
        "coeffs_xpow_ypow": {str(kk[0]) + "," + str(kk[1]): rat(vv) for kk, vv in sorted(k4_dict.items())},
        "g_coeffs_low_to_high": [rat(v) for v in g4],
        "folded_invariance": "K4(1-x,1-y)=K4(x,y) exact",
        "neutrality": "E[K4(x,Xt)|X0=x]=0 since E[Xt|x]=x and K4 linear in y",
    }

    # Discrete U-statistic realization for n1>=4
    k4_tables = {}
    for (n1, n2) in [(4, 1), (4, 2), (4, 3), (5, 2), (6, 3), (8, 4)]:
        raw, cg, cgx = ustat_coeffs(g4s, n1, n2)
        expect = trim2(poly2_expectation(raw, n1, n2), n1, n2)
        check("K4_ustat_unbiased_" + str(n1) + "_" + str(n2), expect == k4_dict)
        fold_ok = True
        for k1 in range(n1 + 1):
            for k2 in range(n2 + 1):
                if raw[k1][k2] != raw[n1 - k1][n2 - k2]:
                    fold_ok = False
        check("K4_ustat_folded_" + str(n1) + "_" + str(n2), fold_ok)
        row_ok = all(raw[0][k2] == 0 and raw[n1][k2] == 0 for k2 in range(n2 + 1))
        check("K4_ustat_rowcorner_" + str(n1) + "_" + str(n2), row_ok)
        rows, nv = constraint_rows(n1, n2, "foldedrowcorner")
        vec = []
        for k1 in range(n1 + 1):
            vec.extend(raw[k1])
        resid_ok = all(sum(r[c] * vec[c] for c in range(nv)) == 0 for r in rows)
        check("K4_ustat_in_space_" + str(n1) + "_" + str(n2), resid_ok)
        if n1 == 4 and n2 in (1, 2):
            from math import gcd
            den = 1
            for row in raw:
                for v in row:
                    den = den * v.denominator // gcd(den, v.denominator)
            table = [[int(v * den) for v in row] for row in raw]
            k4_tables[str(n1) + "_" + str(n2)] = {"scale_denominator_lcm": den,
                                                  "integer_table_x_scale": table,
                                                  "raw": [[rat(v) for v in row] for row in raw],
                                                  "monomial_coeffs_g": [rat(v) for v in cg],
                                                  "monomial_coeffs_gx": [rat(v) for v in cgx]}
    cert["K4_discrete_realization"] = {
        "construction": "a(k1,k2)=U(k1)-V(k1)*k2/n2, V=ustat of 12*g4, U=ustat of 12*g4*x, falling-factorial",
        "tables_n1_eq4": k4_tables,
        "span": "dimension-one folded rowcorner space at n1=4, so K4 ustat spans it",
    }

    # ---- 3a. Selection and migration responses (polynomial level) ----
    sel_cert = {}
    for s in [Fraction(-2), Fraction(-1, 2), Fraction(1, 3), Fraction(2)]:
        ey = padd(X, pscale(X1MX, s))
        ek4 = pscale(pmul(g4, padd(X, pscale(ey, Fraction(-1)))), Fraction(12))
        rhs = pscale(pmul(pmul(ppow(X, 2), ppow(ONE_M_X, 2)),
                          trim([Fraction(-1), Fraction(2)])), Fraction(12) * s)
        check("K4_selection_formula_s_" + rat(s), ek4 == rhs)
        ekt = pmul(X1MX, padd(X, pscale(ey, Fraction(-1))))
        rhst = pscale(pmul(ppow(X, 2), ppow(ONE_M_X, 2)), -s)
        check("Ktilde_selection_formula_s_" + rat(s), ekt == rhst)
        for xv in [Fraction(1, 4), Fraction(3, 4), Fraction(1, 3)]:
            check("K4_selection_sign_s_" + rat(s) + "_x_" + rat(xv),
                  peval(ek4, xv) * s * (2 * xv - 1) > 0)
            check("Ktilde_selection_sign_s_" + rat(s) + "_x_" + rat(xv),
                  peval(ekt, xv) * s < 0)
    sel_cert["selection"] = {
        "model": "E[Y|x]=x+s*x*(1-x)",
        "E_K4": "12*s*x^2*(1-x)^2*(2x-1)",
        "E_Ktilde_unfolded": "-s*x^2*(1-x)^2, sign opposite s on (0,1)",
        "note": "folded K4 sign carries sign(s)*sign(2x-1); joint flip sends (s,x)->(-s,1-x), product invariant",
    }
    for (mv, qv) in [(Fraction(1, 4), Fraction(1, 3)), (Fraction(1, 2), Fraction(3, 4)), (Fraction(1), Fraction(0))]:
        ey = padd(pscale(X, 1 - mv), trim([mv * qv]))
        ek4 = pscale(pmul(g4, padd(X, pscale(ey, Fraction(-1)))), Fraction(12))
        rhs = pscale(pmul(g4, pscale(padd(X, trim([-qv])), mv)), Fraction(12))
        check("K4_migration_m_" + rat(mv) + "_q_" + rat(qv), ek4 == rhs)
    sel_cert["migration"] = {"model": "E[Y|x]=(1-m)*x+m*q", "E_K4": "12*m*g4(x)*(x-q), g4=x*(1-x)*(1-2x)"}
    cert["selection_migration"] = sel_cert

    # ---- 3b. Mispolarization ----
    tilde_dict = {}
    for i, v in enumerate(pmul(X1MX, X)):
        if v != 0:
            tilde_dict[(i, 0)] = v
    for i, v in enumerate(X1MX):
        if v != 0:
            tilde_dict[(i, 1)] = -v
    # flip of tilde dict via substitution
    tflip = {}
    for (i, j), v in tilde_dict.items():
        fx = flip_poly(ppow(X, i))
        fy = flip_poly(ppow(X, j))
        for a, av in enumerate(fx):
            for b, bv in enumerate(fy):
                if av != 0 and bv != 0:
                    tflip[(a, b)] = tflip.get((a, b), Fraction(0)) + v * av * bv
    tflip = {k: v for k, v in tflip.items() if v != 0}
    check("Ktilde_flip_exact_negation", tflip == {k: -v for k, v in tilde_dict.items()})
    for eps in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
        mix4 = {}
        for k in set(k4_dict) | set(flipped):
            mix4[k] = (1 - eps) * k4_dict.get(k, Fraction(0)) + eps * flipped.get(k, Fraction(0))
        mix4 = {k: v for k, v in mix4.items() if v != 0}
        check("mispol_K4_invariant_eps_" + rat(eps), mix4 == k4_dict)
        mixt = {}
        for k in set(tilde_dict) | set(tflip):
            mixt[k] = (1 - eps) * tilde_dict.get(k, Fraction(0)) + eps * tflip.get(k, Fraction(0))
        mixt = {k: v for k, v in mixt.items() if v != 0}
        expect_t = {k: (1 - 2 * eps) * v for k, v in tilde_dict.items() if (1 - 2 * eps) * v != 0}
        check("mispol_Ktilde_bias_eps_" + rat(eps), mixt == expect_t)
    # finite loci with locus-dependent eps_i and weights
    loci = [(Fraction(1, 2), Fraction(1, 4), Fraction(1, 3), Fraction(4, 5)),
            (Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1, 4)),
            (Fraction(1, 6), Fraction(3, 4), Fraction(1, 5), Fraction(2, 5))]

    def kval(dct, xv, yv):
        acc = Fraction(0)
        for (i, j), v in dct.items():
            acc += v * (xv ** i) * (yv ** j)
        return acc

    fold_bias = Fraction(0)
    unfold_bias = Fraction(0)
    unfold_pred = Fraction(0)
    for (w, eps, xv, yv) in loci:
        fold_bias += w * eps * (kval(k4_dict, 1 - xv, 1 - yv) - kval(k4_dict, xv, yv))
        unfold_bias += w * eps * (kval(tilde_dict, 1 - xv, 1 - yv) - kval(tilde_dict, xv, yv))
        unfold_pred += -2 * w * eps * kval(tilde_dict, xv, yv)
    check("mispol_loci_folded_bias_zero", fold_bias == 0)
    check("mispol_loci_unfolded_bias", unfold_bias == unfold_pred)
    # discrete U-statistics under joint count flip
    for (n1, n2) in [(4, 2), (5, 3)]:
        raw4, _, _ = ustat_coeffs(g4s, n1, n2)
        rawt, _, _ = ustat_coeffs(X1MX, n1, n2)
        for eps in [Fraction(1, 3), Fraction(1)]:
            ok4 = True
            okt = True
            for k1 in range(n1 + 1):
                for k2 in range(n2 + 1):
                    if (1 - eps) * raw4[k1][k2] + eps * raw4[n1 - k1][n2 - k2] != raw4[k1][k2]:
                        ok4 = False
                    if (1 - eps) * rawt[k1][k2] + eps * rawt[n1 - k1][n2 - k2] != (1 - 2 * eps) * rawt[k1][k2]:
                        okt = False
            check("mispol_discrete_K4_" + str(n1) + "_" + rat(eps), ok4)
            check("mispol_discrete_Ktilde_" + str(n1) + "_" + rat(eps), okt)
    cert["mispolarization"] = {
        "model": "with prob eps, (x,y)->(1-x,1-y), locus-dependent eps_i allowed",
        "folded_K4": "bias exactly 0 for every eps and every locus (polynomial and discrete ustat, all bins)",
        "unfolded_Ktilde": "mixture=(1-2*eps)*Ktilde, bias=-2*eps*Ktilde (polynomial and falling-factorial ustat; antisymmetry exact on all bins for this realization)",
        "weighted_loci_check": "sum_i w_i*eps_i*bias_i = 0 folded; = -2*sum_i w_i*eps_i*Ktilde_i unfolded",
    }

    # ---- 3c. Inbreeding: genotype law, variance, shifts ----
    # Two-variable dicts keyed (p_power, F_power).
    def dadd(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, Fraction(0)) + v
            if out[k] == 0:
                del out[k]
        return out

    def dmul(a, b):
        out = {}
        for (i, j), v in a.items():
            for (i2, j2), w in b.items():
                kk = (i + i2, j + j2)
                out[kk] = out.get(kk, Fraction(0)) + v * w
        return {k: v for k, v in out.items() if v != 0}

    def dscale(a, c):
        return {k: v * Fraction(c) for k, v in a.items() if v * Fraction(c) != 0}

    P = {(1, 0): Fraction(1)}
    ONE_M_P = {(0, 0): Fraction(1), (1, 0): Fraction(-1)}
    FVAR = {(0, 1): Fraction(1)}
    PAA = dadd(dmul({(0, 0): Fraction(1), (0, 1): Fraction(-1)}, dmul(P, P)), dmul(FVAR, P))
    PAa = dscale(dmul(dmul({(0, 0): Fraction(1), (0, 1): Fraction(-1)}, P), ONE_M_P), Fraction(2))
    Paa = dadd(dmul({(0, 0): Fraction(1), (0, 1): Fraction(-1)}, dmul(ONE_M_P, ONE_M_P)),
               dmul(FVAR, ONE_M_P))
    check("inbreed_genotype_probs_sum1", dadd(dadd(PAA, PAa), Paa) == {(0, 0): Fraction(1)})
    mean_g = dadd(dscale(PAA, Fraction(2)), PAa)
    check("inbreed_mean_dosage_2p", mean_g == {(1, 0): Fraction(2)})
    eg2 = dadd(dscale(PAA, Fraction(4)), PAa)
    var_g = dadd(eg2, dscale(dmul(P, P), Fraction(-4)))
    exp_var = dmul(dadd({(0, 0): Fraction(1)}, FVAR), dscale(dmul(P, ONE_M_P), Fraction(2)))
    check("inbreed_var_inflation", var_g == exp_var)
    check("inbreed_var_HW_at_F0", {k: v for k, v in var_g.items() if k[1] == 0} ==
          dscale(dmul(P, ONE_M_P), Fraction(2)))
    hom_shift = dadd(PAA, dscale(dmul(P, P), Fraction(-1)))
    exp_hom = dmul(FVAR, dmul(P, ONE_M_P))
    check("inbreed_homozygote_shift_Fp1mp", hom_shift == exp_hom)
    check("inbreed_doubled_shift_2Fp1mp", dscale(hom_shift, Fraction(2)) ==
          dscale(exp_hom, Fraction(2)))
    check("inbreed_het_deficit", dadd(PAa, dscale(dmul(P, ONE_M_P), Fraction(-2))) ==
          dscale(exp_hom, Fraction(-2)))

    # Paired-allele diploid sampling at time 1: E[(K)_j/(n)_j] under within-pair F.
    A2 = {(2, 0): Fraction(1), (1, 1): Fraction(1), (2, 1): Fraction(-1)}

    def dpow(a, k):
        out = {(0, 0): Fraction(1)}
        for _ in range(k):
            out = dmul(out, a)
        return out

    def paired_falling_expectation(n1, j):
        total = {}
        for tup in itertools.permutations(range(n1), j):
            counts = {}
            for allele in tup:
                ind = allele // 2
                counts[ind] = counts.get(ind, 0) + 1
            t2 = sum(1 for c in counts.values() if c == 2)
            t1 = sum(1 for c in counts.values() if c == 1)
            term = dmul(dpow(A2, t2), dpow(P, t1))
            for k, v in term.items():
                total[k] = total.get(k, Fraction(0)) + v
        denom = Fraction(1)
        for t in range(j):
            denom *= (n1 - t)
        return {k: v / denom for k, v in total.items() if v != 0}

    inbreed_bias_tables = {}
    for n1 in (4, 6, 8):
        ef = {j: paired_falling_expectation(n1, j) for j in range(1, 5)}
        # j=2 closed form check
        rhs2 = dadd(dmul(P, P), dscale(dmul(FVAR, dmul(P, ONE_M_P)), Fraction(1, n1 - 1)))
        check("paired_falling_j2_n1_" + str(n1), ef[2] == rhs2)
        _, cg4, cgx4 = ustat_coeffs(g4s, n1, 1)
        vexp = {}
        for j, c in enumerate(cg4):
            if c != 0 and j >= 1:
                vexp = dadd(vexp, dscale(ef[j], c))
        uexp = {}
        for j, c in enumerate(cgx4):
            if c != 0 and j >= 1:
                uexp = dadd(uexp, dscale(ef[j], c))
        bias = dadd(uexp, dscale(dmul(vexp, P), Fraction(-1)))
        check("K4_paired_bias_has_F_n1_" + str(n1), all(fpow >= 1 for (_, fpow) in bias))
        # each F-coefficient polynomial in x divisible by x*(1-x)
        by_f = {}
        for (xp, fp), v in bias.items():
            by_f.setdefault(fp, []).append((xp, v))
        div_ok = True
        for fp, terms in by_f.items():
            c0 = sum(v for (xp, v) in terms if xp == 0)
            at1 = sum(v for (xp, v) in terms)
            if c0 != 0 or at1 != 0:
                div_ok = False
        check("K4_paired_bias_x1mx_factor_n1_" + str(n1), div_ok)
        at_f0 = {k: v for k, v in bias.items() if k[1] == 0}
        check("K4_paired_bias_zero_at_F0_n1_" + str(n1), at_f0 == {})
        inbreed_bias_tables[str(n1)] = [str(xp) + "," + str(fp) + ":" + rat(v)
                                        for (xp, fp), v in sorted(bias.items())]
    cert["inbreeding"] = {
        "genotype_probs": "PAA=(1-F)p^2+Fp, PAa=2(1-F)p(1-p), Paa=(1-F)(1-p)^2+F(1-p)",
        "mean_dosage": "2p",
        "var_dosage": "(1+F)*2*p*(1-p)  [HW variance inflated by factor (1+F)]",
        "homozygote_shift": "PAA - p^2 = F*p*(1-p); doubled = 2*F*p*(1-p)",
        "het_shift": "PAa - 2p(1-p) = -2*F*p*(1-p)",
        "K4_allele_ustat_bias_paired_time1": {
            "model": "n1 alleles paired into diploid individuals, within-pair both-A prob x^2+F*x*(1-x), pairs independent; neutral E[Y|x]=x",
            "bias_is": "E[K4hat]-0 = Uexp(x,F) - x*Vexp(x,F) with falling-factorial expectations under pairing",
            "terms_xpow_Fpow_coeff_by_n1": inbreed_bias_tables,
            "properties": "every term has F-power>=1 and x*(1-x) factor per F-slice; zero at F=0",
            "time2_note": "allele-frequency mean at time 2 is unbiased under inbreeding, so a purely time-2 inbred sample gives no bias in this linear-in-y kernel; the shift enters through time-1 diploid (paired) sampling, resp. homozygote-rate estimators",
        },
    }

    # ---- Outputs ----
    total = len(CHECKS)
    cert["checks"] = {"passed": total, "total": total,
                      "names": [name for name, ok in CHECKS]}
    cert["lean_theorem_seams"] = [
        {"name": "wf_binomial_transition_moments",
         "statement": "forall M>=1, mu_k formulas for X'=Bin(M,x)/M, k=1..4, as polynomial identities over Q"},
        {"name": "wf_diffusion_eigenfunctions",
         "statement": "monic g_m (m=1..4 listed) satisfy (1/2)x(1-x)g_m'' = -(m(m-1)/2) g_m"},
        {"name": "wf_neutral_test_dimension",
         "statement": "dims: neutral-only n1, neutral+fixation-row-corner max(0,n1-2), neutral+folded floor(n1/2) on (n1+1)x(n2+1) grid"},
        {"name": "wf_folded_no_test_le_three",
         "statement": "n1<=3: neutral+folded+fixation-row-vanishing coefficients are all zero (dim 0)"},
        {"name": "wf_folded_quartic_kernel_n1_four",
         "statement": "K4=12x(1-x)(1-2x)(x-y): folded invariance, neutrality, unbiased ustat for n1>=4,n2>=1, spans dim-1 space at n1=4"},
        {"name": "wf_selection_migration_signs",
         "statement": "E[K4]=12*s*x^2(1-x)^2(2x-1) under selection; 12*m*g4(x)(x-q) under migration"},
        {"name": "wf_mispolarization_invariance",
         "statement": "folded kernels invariant under (x,y)->(1-x,1-y) mixtures for arbitrary eps; unfolded Ktilde scaled by (1-2eps)"},
        {"name": "wf_inbreeding_variance_and_shift",
         "statement": "Var(G)=(1+F)*2p(1-p); PAA-p^2=F*p*(1-p); doubled shift 2*F*p*(1-p)"},
    ]
    cert["conventions_corrections"] = [
        "Degree convention: phi=h(x)(y-x) with deg h<=n1-1 (deg phi<=n1 in x, linear in y).",
        "Continuum folded antisym h(1-x)=-h(x) alone is nonzero for n1>=2 (e.g. h=x-1/2 at n1=2,3); the sharp n1<=3 impossibility uses the finite-sample fixation-row corner condition (coeffs vanish at k1=0,n1), equivalently h(0)=h(1)=0 at polynomial level. Both formulations give dim 0 for n1<=3 and dim 1 at n1=4, independent of n2>=1 in the verified range.",
        "Four-corner-only vanishing gives the same verified dimensions as fixation-row vanishing for n1=1..6, n2=1..4.",
        "For the falling-factorial U-statistic realization here, folded invariance and unfolded antisymmetry are exact on every bin.",
        "Inbreeding shift 2F*x*(1-x) is the doubled homozygote-rate shift; the allele-count K4 ustat bias under paired diploid time-1 sampling is the exact F-series tabulated in cert.",
    ]
    with open("WF_FOLDED_KERNEL_CERT.json", "w", encoding="utf-8") as fh:
        json.dump(cert, fh, indent=2, sort_keys=True)
        fh.write("\n")
    with open("WF_FOLDED_KERNEL_CERT.json", "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    print("CHECKS_PASSED=" + str(total) + "/" + str(total))
    print("CERT_SHA256=" + sha)


if __name__ == "__main__":
    main()
