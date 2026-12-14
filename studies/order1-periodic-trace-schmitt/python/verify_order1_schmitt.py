#!/usr/bin/env python3
"""Exact integer certificate oracle for Order-1 periodic-trace Schmitt-PAC
equivalences, forward-difference unipotent lifts, Lagrange rank moments,
Presburger-census gauges, and Nair/Chebyshev factorial sieves.

Uses pure exact integer arithmetic only (no floating point, no bare assert,
no true-division operator, no exponentiation operator).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def pow_nat(base: int, exp: int) -> int:
    require(exp >= 0, "negative exponent in pow_nat")
    acc = 1
    for _ in range(exp):
        acc = acc * base
    return acc


def pow_int(base: int, exp: int) -> int:
    require(exp >= 0, "negative exponent in pow_int")
    acc = 1
    for _ in range(exp):
        acc = acc * base
    return acc


def fact(n: int) -> int:
    require(n >= 0, "negative argument to fact")
    acc = 1
    for k in range(1, n + 1):
        acc = acc * k
    return acc


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    r = k if k <= n - k else n - k
    num = 1
    den = 1
    for j in range(1, r + 1):
        num = num * (n - r + j)
        den = den * j
    require(num % den == 0, "non-exact binomial division")
    return num // den


def alt_sign(k: int) -> int:
    return 1 if (k % 2 == 0) else -1


def nat_dist(x: int, y: int) -> int:
    return (x - y) if x >= y else (y - x)


def nat_gcd(a: int, b: int) -> int:
    x = a
    y = b
    while y > 0:
        r = x % y
        x = y
        y = r
    return x


def nat_egcd(a: int, b: int) -> tuple[int, int, int]:
    """Return (g, u, v) with u * a + v * b == g == nat_gcd(a, b)."""
    if b == 0:
        return (a, 1, 0)
    g, u1, v1 = nat_egcd(b, a % b)
    q = a // b
    return (g, v1, u1 - v1 * q)


def nat_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    g = nat_gcd(a, b)
    return (a // g) * b


def lcm_range(lo: int, hi: int) -> int:
    if lo > hi:
        return 1
    acc = 1
    for k in range(lo, hi + 1):
        acc = nat_lcm(acc, k)
    return acc


# ---------------------------------------------------------------------------
# Part A: Schmitt-PAC hysteresis automaton, chatter, equivalence, periodicity
# ---------------------------------------------------------------------------

def valid_params(p: tuple[int, int, int]) -> bool:
    theta_low, theta_high, dwell = p
    return (theta_low < theta_high) and (dwell >= 1)


def schmitt_step(p: tuple[int, int, int], state: tuple[bool, int], x: int) -> tuple[bool, int]:
    theta_low, theta_high, dwell = p
    mode, cooldown = state
    if cooldown > 0:
        return (mode, cooldown - 1)
    if not mode:
        if x >= theta_high:
            return (True, dwell - 1)
        return (False, 0)
    if x <= theta_low:
        return (False, dwell - 1)
    return (True, 0)


def schmitt_switched(p: tuple[int, int, int], state: tuple[bool, int], x: int) -> bool:
    theta_low, theta_high, _dwell = p
    mode, cooldown = state
    if cooldown > 0:
        return False
    if not mode:
        return x >= theta_high
    return x <= theta_low


def schmitt_run(
    p: tuple[int, int, int],
    init_state: tuple[bool, int],
    stream: list[int],
) -> tuple[tuple[bool, int], list[bool], list[int]]:
    s = init_state
    outs: list[bool] = []
    switch_times: list[int] = []
    for idx, x in enumerate(stream):
        if schmitt_switched(p, s, x):
            switch_times.append(idx)
        s = schmitt_step(p, s, x)
        outs.append(s[0])
    return (s, outs, switch_times)


def chatter_witness(p: tuple[int, int, int], horizon: int) -> list[int]:
    theta_low, theta_high, dwell = p
    out: list[int] = []
    next_high = True
    cooldown = 0
    for _ in range(horizon):
        if cooldown == 0:
            out.append(theta_high if next_high else theta_low)
            next_high = not next_high
            cooldown = dwell - 1
        else:
            out.append(theta_low if next_high else theta_high)
            cooldown = cooldown - 1
    return out


def canonical_cycle(p: tuple[int, int, int]) -> list[int]:
    theta_low, theta_high, dwell = p
    return ([theta_high] * dwell) + ([theta_low] * dwell)


def find_separator(p1: tuple[int, int, int], p2: tuple[int, int, int]) -> list[int] | None:
    lo1, hi1, d1 = p1
    lo2, hi2, d2 = p2
    if hi1 < hi2:
        return [hi1]
    if hi2 < hi1:
        return [hi2]
    lo_min = lo1 if lo1 <= lo2 else lo2
    if d1 < d2:
        return ([hi1] * d1) + [lo_min]
    if d2 < d1:
        return ([hi2] * d2) + [lo_min]
    if lo1 < lo2:
        return ([hi1] * d1) + [lo2]
    if lo2 < lo1:
        return ([hi1] * d1) + [lo1]
    return None


def canonical_witnesses(p1: tuple[int, int, int], p2: tuple[int, int, int]) -> list[list[int]]:
    lo1, hi1, d1 = p1
    lo2, hi2, d2 = p2
    lo_min = lo1 if lo1 <= lo2 else lo2
    return [
        [hi1],
        [hi2],
        ([hi1] * d1) + [lo_min],
        ([hi2] * d2) + [lo_min],
        ([hi1] * d1) + [lo2],
        ([hi1] * d1) + [lo1],
    ]


def verify_dwell_safety(switch_times: list[int], dwell: int) -> None:
    for i in range(len(switch_times)):
        for j in range(i + 1, len(switch_times)):
            require(
                switch_times[j] - switch_times[i] >= dwell,
                "dwell separation violated",
            )


def verify_schmitt_chatter() -> list[list[int]]:
    param_grid = [
        (-2, 3, 1),
        (-1, 2, 2),
        (0, 1, 1),
        (0, 4, 3),
        (-5, 5, 4),
        (1, 7, 5),
    ]
    horizons = [1, 2, 5, 11, 20]
    rows: list[list[int]] = []
    init_state = (False, 0)

    for p in param_grid:
        require(valid_params(p), "invalid Schmitt parameters")
        lo, hi, dwell = p
        mid = lo + ((hi - lo) // 2)
        for horizon in horizons:
            witness = chatter_witness(p, horizon)
            require(len(witness) == horizon, "chatter witness length mismatch")
            final_state, outs, sw = schmitt_run(p, init_state, witness)
            require(len(outs) == horizon, "output trace length mismatch")
            require(final_state[1] < dwell, "cooldown out of range")
            verify_dwell_safety(sw, dwell)

            expected_max = (horizon + dwell - 1) // dwell
            require(len(sw) == expected_max, "chatter witness not tight")
            require(len(sw) * dwell <= horizon + dwell - 1, "chatter bound violated")

            # Verify adversarial non-witness streams respect upper bound and dwell safety.
            adv_streams = [
                [hi if (i % 2 == 0) else lo for i in range(horizon)],
                [hi if (i % 3 == 0) else mid for i in range(horizon)],
                [hi] * horizon,
                [lo] * horizon,
                [lo - 1 if (i % 4 == 3) else hi + 1 for i in range(horizon)],
                [mid if (i % 2 == 1) else (hi if (i % 4 == 0) else lo) for i in range(horizon)],
            ]
            max_adv = 0
            for stream in adv_streams:
                adv_final, adv_outs, adv_sw = schmitt_run(p, init_state, stream)
                require(len(adv_outs) == horizon, "adversarial output length mismatch")
                require(adv_final[1] < dwell, "adversarial cooldown out of range")
                verify_dwell_safety(adv_sw, dwell)
                require(len(adv_sw) <= expected_max, "adversarial chatter bound exceeded")
                if len(adv_sw) > max_adv:
                    max_adv = len(adv_sw)

            count_true = sum(1 for b in outs if b)
            rows.append([
                lo,
                hi,
                dwell,
                horizon,
                len(sw),
                expected_max,
                count_true,
                1 if final_state[0] else 0,
                final_state[1],
                max_adv,
            ])
    return rows


def verify_schmitt_equivalence() -> list[list[int]]:
    param_grid = [
        (0, 1, 1),
        (0, 2, 1),
        (0, 1, 2),
        (0, 2, 2),
        (-1, 2, 2),
        (0, 3, 3),
        (-2, 3, 2),
        (1, 4, 3),
    ]
    init_state = (False, 0)
    rows: list[list[int]] = []

    for p1 in param_grid:
        require(valid_params(p1), "invalid p1")
        lo1, hi1, d1 = p1
        max_sep_len = 0
        distinguished_others = 0
        for p2 in param_grid:
            require(valid_params(p2), "invalid p2")
            d_min = d1 if d1 <= p2[2] else p2[2]
            sep = find_separator(p1, p2)
            witnesses = canonical_witnesses(p1, p2)
            if p1 == p2:
                require(sep is None, "identical parameters produced separator")
                for w in witnesses:
                    _, o1, _ = schmitt_run(p1, init_state, w)
                    _, o2, _ = schmitt_run(p2, init_state, w)
                    require(o1 == o2, "identical parameters diverged on canonical witness")
            else:
                require(sep is not None, "distinct parameters missing separator")
                if sep is None:
                    raise RuntimeError("unreachable")
                require(len(sep) <= d_min + 1, "separator exceeds min-dwell + 1 bound")
                _, o1, _ = schmitt_run(p1, init_state, sep)
                _, o2, _ = schmitt_run(p2, init_state, sep)
                require(o1 != o2, "separator failed to distinguish traces")
                require(sep in witnesses, "separator absent from canonical witness suite")
                distinguished_others = distinguished_others + 1
                if len(sep) > max_sep_len:
                    max_sep_len = len(sep)

        # State-minimization dichotomy and reachability/synchronization checks.
        reachable: list[tuple[bool, int]] = []
        for m in (False, True):
            for c in range(d1):
                reachable.append((m, c))
        # Verify reachability of every state from (False, 0).
        for m, c in reachable:
            if not m and c == 0:
                reach_word: list[int] = []
            elif m:
                reach_word = [hi1] * (d1 - c)
            else:
                reach_word = ([hi1] * d1) + ([lo1] * (d1 - c))
            st_reached, _, _ = schmitt_run(p1, init_state, reach_word)
            require(st_reached == (m, c), "reachable state witness failed")

        # Verify synchronizing reset words of length 2*D - 1.
        sync_len = 2 * d1 - 1
        reset_low = [lo1] * sync_len
        reset_high = [hi1] * sync_len
        for st in reachable:
            st_lo, _, _ = schmitt_run(p1, st, reset_low)
            st_hi, _, _ = schmitt_run(p1, st, reset_high)
            require(st_lo == (False, 0), "reset_low failed to synchronize state")
            require(st_hi == (True, 0), "reset_high failed to synchronize state")

        # Verify deadband invariance when deadband is non-empty (hi - lo >= 2).
        deadband_width = hi1 - lo1 - 1
        if deadband_width >= 1:
            db_word = [lo1 + 1 + (i % deadband_width) for i in range(4)]
            for m in (False, True):
                st_db, outs_db, sw_db = schmitt_run(p1, (m, 0), db_word)
                require(st_db == (m, 0), "deadband word altered unlocked state")
                require(len(sw_db) == 0, "deadband word triggered switch")
                require(outs_db == [m] * 4, "deadband output mismatch")

        # State minimization: stateless collapse iff (hi == lo + 1 and dwell == 1),
        # otherwise all 2*D reachable states are pairwise distinguishable.
        if hi1 == lo1 + 1 and d1 == 1:
            for x in range(lo1 - 2, hi1 + 3):
                s_f = schmitt_step(p1, (False, 0), x)
                s_t = schmitt_step(p1, (True, 0), x)
                require(s_f == s_t, "stateless threshold automaton failed collapse")
                require(s_f[0] == (x >= hi1), "stateless threshold output mismatch")
            minimal_states = 1
        else:
            probe_words: list[list[int]] = [
                [lo1, hi1],
                [hi1, lo1],
            ]
            for k in range(1, d1 + 2):
                probe_words.append([lo1] * k)
                probe_words.append([hi1] * k)
            if deadband_width >= 1:
                probe_words.append([lo1 + 1])
            for i in range(len(reachable)):
                for j in range(i + 1, len(reachable)):
                    separated = False
                    for pw in probe_words:
                        _, oi, _ = schmitt_run(p1, reachable[i], pw)
                        _, oj, _ = schmitt_run(p1, reachable[j], pw)
                        if oi != oj:
                            separated = True
                            break
                    require(separated, "distinct reachable states were not separated")
            minimal_states = 2 * d1

        rows.append([
            lo1,
            hi1,
            d1,
            minimal_states,
            sync_len,
            distinguished_others,
            max_sep_len,
            deadband_width,
        ])
    return rows


def presburger_key(cap: int, mod: int, a: int) -> int:
    if a < cap:
        return a
    return cap + (a % mod)


def presburger_alike(cap: int, mod: int, a: int, b: int) -> bool:
    if a < cap or b < cap:
        return a == b
    return (a % mod) == (b % mod)


def verify_schmitt_periodic() -> list[list[int]]:
    param_grid = [
        (-1, 2, 1),
        (0, 3, 2),
        (-2, 4, 3),
        (1, 5, 4),
    ]
    reps = [1, 2, 3, 5]
    init_state = (False, 0)
    rows: list[list[int]] = []

    for p in param_grid:
        lo, hi, dwell = p
        cyc = canonical_cycle(p)
        require(len(cyc) == 2 * dwell, "canonical cycle length mismatch")
        st_cyc, outs_cyc, sw_cyc = schmitt_run(p, init_state, cyc)
        require(st_cyc == init_state, "canonical cycle did not return to init")
        require(len(sw_cyc) == 2, "canonical cycle switch count mismatch")

        for k in reps:
            rep_word = cyc * k
            st_k, outs_k, sw_k = schmitt_run(p, init_state, rep_word)
            require(st_k == init_state, "repeated cycle did not return to init")
            require(outs_k == outs_cyc * k, "repeated cycle outputs not periodic")
            require(len(sw_k) == 2 * k, "repeated cycle switch scaling failed")
            period = 2 * dwell
            for i in range(len(outs_k) - period):
                require(outs_k[i + period] == outs_k[i], "periodic index shift failed")

            # Verify Presburger transfer for (cap=4, mod=3) between k and k + 3 when k >= 4.
            if k >= 4:
                _, _, sw_shifted = schmitt_run(p, init_state, cyc * (k + 3))
                require(
                    presburger_alike(4, 3, k, k + 3),
                    "Presburger premise failed",
                )
                require(
                    presburger_alike(4, 3, len(sw_k), len(sw_shifted)),
                    "Presburger switch transfer failed",
                )

            count_true = sum(1 for b in outs_k if b)
            rows.append([
                lo,
                hi,
                dwell,
                k,
                len(rep_word),
                len(sw_k),
                count_true,
                presburger_key(4, 3, len(sw_k)),
            ])
    return rows


# ---------------------------------------------------------------------------
# Part B.1: Forward differences, Newton-Gregory truncation, unipotent lifts
# ---------------------------------------------------------------------------

def eval_poly(coeffs: list[int], x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = c + x * acc
    return acc


def fwd_diff_iter(order: int, vals: list[int], start: int) -> int:
    """Exact k-th forward difference (Delta^k f)(start) via binomial formula."""
    acc = 0
    for j in range(order + 1):
        sign = alt_sign(order - j)
        acc = acc + sign * binom(order, j) * vals[start + j]
    return acc


def fall_pow(n: int, k: int) -> int:
    acc = 1
    for j in range(k):
        acc = acc * (n - j)
    return acc


def geom_sum(x: int, h: int) -> int:
    acc = 0
    cur = 1
    for _ in range(h):
        acc = acc + cur
        cur = cur * x
    return acc


def unipotent_lift(x: int, h: int) -> int:
    return 1 - pow_int(1 - pow_int(x, h), h)


def verify_unipotent_diffs() -> tuple[list[list[int]], list[list[int]]]:
    polys = [
        [7],
        [3, -2],
        [1, -4, 5],
        [-2, 3, -1, 2],
        [5, -1, 2, -3, 1],
    ]
    diff_rows: list[list[int]] = []
    for cs in polys:
        length = len(cs)
        deg = length - 1
        vals = [eval_poly(cs, n) for n in range(16)]
        for n in range(6):
            vanish = fwd_diff_iter(length, vals, n)
            require(vanish == 0, "forward difference did not vanish at degree + 1")
            lead = fwd_diff_iter(deg, vals, n)
            require(lead == cs[deg] * fact(deg), "leading forward difference mismatch")
        # Verify Newton-Gregory unipotent-corner truncation for n = 0..10.
        diffs_at_zero = [fwd_diff_iter(k, vals, 0) for k in range(length)]
        newton_at_7 = 0
        for n in range(11):
            ng = 0
            for k in range(length):
                ng = ng + binom(n, k) * diffs_at_zero[k]
            require(ng == vals[n], "Newton-Gregory recovery mismatch")
            if n == 7:
                newton_at_7 = ng

        # Verify falling factorial differences and binomial identity for degree = deg.
        fp_vals = [fall_pow(n, deg) for n in range(12)]
        for n in range(12):
            require(
                fp_vals[n] == fact(deg) * binom(n, deg),
                "falling-factorial binomial identity mismatch",
            )
        require(fwd_diff_iter(deg, fp_vals, 0) == fact(deg), "falling-factorial self diff mismatch")
        require(fwd_diff_iter(length, fp_vals, 0) == 0, "falling-factorial vanish mismatch")

        diff_rows.append([
            deg,
            cs[deg],
            diffs_at_zero[deg],
            fwd_diff_iter(length, vals, 0),
            vals[7],
            newton_at_7,
        ])

    lift_cases = [
        (2, 1),
        (2, 2),
        (2, 3),
        (-2, 2),
        (3, 2),
        (3, 3),
        (-3, 2),
        (4, 2),
    ]
    lift_rows: list[list[int]] = []
    for x, h in lift_cases:
        u = unipotent_lift(x, h)
        residual = u * (1 - u)
        base_pow = pow_int(x * (1 - x), h)
        cofactor = geom_sum(1 - pow_int(x, h), h) * pow_int(geom_sum(x, h), h)
        require(residual == base_pow * cofactor, "unipotent lift amplification identity failed")
        for mod_m in (2, 3, 5, 7):
            if (x * (1 - x)) % mod_m == 0:
                require((u - x) % mod_m == 0, "unipotent lift congruence mod m failed")
                require(residual % pow_int(mod_m, h) == 0, "unipotent lift mod m^h failed")
        lift_rows.append([x, h, u, residual, base_pow, cofactor])

    return (diff_rows, lift_rows)


# ---------------------------------------------------------------------------
# Part B.2: Cleared-denominator Lagrange interpolation and rank-moment recovery
# ---------------------------------------------------------------------------

def poly_add(a: list[int], b: list[int]) -> list[int]:
    n = len(a) if len(a) >= len(b) else len(b)
    out: list[int] = []
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out.append(va + vb)
    return out


def poly_scale(c: int, a: list[int]) -> list[int]:
    return [c * v for v in a]


def poly_mul_linear(cs: list[int], root: int) -> list[int]:
    return poly_add([0] + cs, poly_scale(-root, cs))


def lagrange_coeffs(length: int, target_m: int) -> list[int]:
    cs = [1]
    for j in range(length):
        if j != target_m:
            cs = poly_mul_linear(cs, j)
    return cs


def rank_moment(k: int, bs: list[bool]) -> int:
    acc = 0
    for i, b in enumerate(bs):
        if b:
            acc = acc + pow_int(i, k)
    return acc


def poly_trace_sum(cs: list[int], bs: list[bool]) -> int:
    acc = 0
    for i, b in enumerate(bs):
        if b:
            acc = acc + eval_poly(cs, i)
    return acc


def verify_lagrange_moments() -> list[list[int]]:
    cases = [
        ((-1, 2, 1), [0, 3, 1, -2, 2]),
        ((0, 3, 2), [3, 0, -1, -2, 4, 1]),
        ((-2, 2, 2), [2, -3, -3, 1, 3, 0, 3]),
        ((0, 4, 3), [5, 2, 1, 0, -1, 4, 4, 4]),
    ]
    init_state = (False, 0)
    rows: list[list[int]] = []

    for p, stream in cases:
        _, bs, _ = schmitt_run(p, init_state, stream)
        length = len(bs)
        moments = [rank_moment(k, bs) for k in range(length)]
        count_true = sum(1 for b in bs if b)
        require(moments[0] == count_true, "zeroth rank moment mismatch")

        bits_mask = 0
        for m in range(length):
            cs = lagrange_coeffs(length, m)
            require(len(cs) == length, "Lagrange coefficient length mismatch")
            denom = alt_sign(length - 1 - m) * fact(m) * fact(length - 1 - m)
            for j in range(length):
                ev = eval_poly(cs, j)
                expected_ev = denom if j == m else 0
                require(ev == expected_ev, "Lagrange cleared Kronecker indicator failed")

            linear_comb = 0
            for k in range(length):
                linear_comb = linear_comb + cs[k] * moments[k]
            tsum = poly_trace_sum(cs, bs)
            require(linear_comb == tsum, "polyTraceSum linear moment identity failed")
            expected_bit_val = denom if bs[m] else 0
            require(linear_comb == expected_bit_val, "rank moment bit recovery failed")
            if bs[m]:
                bits_mask = bits_mask + pow_nat(2, m)

        rows.append([
            length,
            count_true,
            moments[0],
            moments[1],
            moments[2],
            moments[3],
            bits_mask,
            1,
        ])

    # Verify cleared-denominator Lagrange factorial interpolation on f(i) = 2*i^2 - 3*i + 5, L = 6.
    interp_l = 6
    f_vals = [2 * i * i - 3 * i + 5 for i in range(interp_l)]
    fact_lm1 = fact(interp_l - 1)
    for k in range(interp_l):
        lhs = fact_lm1 * f_vals[k]
        rhs = 0
        for m in range(interp_l):
            cs = lagrange_coeffs(interp_l, m)
            weight = alt_sign(interp_l - 1 - m) * binom(interp_l - 1, m)
            rhs = rhs + weight * f_vals[m] * eval_poly(cs, k)
        require(lhs == rhs, "Lagrange factorial interpolation failed")

    return rows


# ---------------------------------------------------------------------------
# Part B.3: Presburger-census (cap, mod) gauge invariance
# ---------------------------------------------------------------------------

def verify_presburger_census() -> list[list[int]]:
    gauges = [
        (0, 3),
        (3, 4),
        (4, 5),
        (5, 6),
    ]
    rows: list[list[int]] = []
    for cap, mod in gauges:
        keys_seen: set[int] = set()
        for a in range(cap + mod + 10):
            key_a = presburger_key(cap, mod, a)
            require(key_a < cap + mod, "presburger_key exceeded cap + mod")
            keys_seen.add(key_a)
        require(len(keys_seen) == cap + mod, "presburger_key not surjective")

        pairs_checked = 0
        alike_pairs = 0
        for a in range(25):
            ka = presburger_key(cap, mod, a)
            for b in range(25):
                kb = presburger_key(cap, mod, b)
                pa = presburger_alike(cap, mod, a, b)
                require(pa == (ka == kb), "PresburgerAlike key bijection failed")
                pairs_checked = pairs_checked + 1
                if pa:
                    alike_pairs = alike_pairs + 1

        # Verify addition congruence, constant multiplication, and divisor coarsening.
        add_checks = 0
        mul_checks = 0
        for a1 in range(13):
            for b1 in range(13):
                if not presburger_alike(cap, mod, a1, b1):
                    continue
                for c in range(5):
                    require(
                        presburger_alike(cap, mod, c * a1, c * b1),
                        "Presburger multiplication congruence failed",
                    )
                    mul_checks = mul_checks + 1
                for d in range(1, mod + 1):
                    if mod % d == 0:
                        require(
                            presburger_alike(cap, d, a1, b1),
                            "Presburger divisor coarsening failed",
                        )
                for a2 in range(13):
                    for b2 in range(13):
                        if presburger_alike(cap, mod, a2, b2):
                            require(
                                presburger_alike(cap, mod, a1 + a2, b1 + b2),
                                "Presburger addition congruence failed",
                            )
                            add_checks = add_checks + 1

        rows.append([
            cap,
            mod,
            len(keys_seen),
            pairs_checked,
            alike_pairs,
            add_checks,
            mul_checks,
        ])
    return rows


# ---------------------------------------------------------------------------
# Part B.4: Constructive gcd/lcm, Bezout, and Nair/Chebyshev factorial sieve
# ---------------------------------------------------------------------------

def beta_sum(a: int, b: int, m_val: int) -> int:
    acc = 0
    for j in range(b + 1):
        denom = a + j + 1
        require(m_val % denom == 0, "beta_sum divisor check failed")
        acc = acc + alt_sign(j) * binom(b, j) * (m_val // denom)
    return acc


def find_sieve_modulus(e: int, x: int, y: int) -> int | None:
    for q in range(e + 1, 2 * e + 2):
        if (x % q) != (y % q):
            return q
    return None


def verify_factorial_sieve() -> list[list[int]]:
    rows: list[list[int]] = []
    for e in range(10):
        four_pow = pow_nat(4, e)
        central = (2 * e + 1) * binom(2 * e, e)
        fe = fact(e)
        lhs_fact = four_pow * fe * fe
        rhs_fact = fact(2 * e + 1)
        require(four_pow <= central, "central binomial scaled lower bound failed")
        require(lhs_fact <= rhs_fact, "factorial sieve lower bound failed")

        lcm_half = lcm_range(e + 1, 2 * e + 1)
        lcm_full = lcm_range(1, 2 * e + 1)
        require(lcm_half == lcm_full, "half-range lcm equality failed")
        require(lcm_half >= four_pow, "Nair lcm >= 4^e lower bound failed")
        require(lcm_half % central == 0, "Nair central divisibility failed")

        bsum = beta_sum(e, e, lcm_half)
        require(central * bsum == lcm_half, "Nair cleared beta identity failed")

        # Verify Bezout identity on (e + 1, 2 * e + 1) and (2 * e + 1, lcm_half).
        g1, u1, v1 = nat_egcd(e + 1, 2 * e + 1)
        require(u1 * (e + 1) + v1 * (2 * e + 1) == g1, "Bezout identity 1 failed")
        require((e + 1) % g1 == 0 and (2 * e + 1) % g1 == 0, "gcd divisibility 1 failed")
        g2, u2, v2 = nat_egcd(2 * e + 1, lcm_half)
        require(u2 * (2 * e + 1) + v2 * lcm_half == g2, "Bezout identity 2 failed")
        require(g2 == 2 * e + 1, "2e+1 must divide lcm_half")

        # Constructive separating modulus witness.
        if e == 0:
            q_none = find_sieve_modulus(0, 5, 5)
            require(q_none is None, "equal numbers produced sieve separator")
            witness_q = 0
        else:
            x1 = 1000000 + e
            y1 = x1 + (four_pow - 1)
            require(nat_dist(x1, y1) < four_pow, "sieve witness distance bound failed")
            q1 = find_sieve_modulus(e, x1, y1)
            require(q1 is not None, "sieve separator missing for witness 1")
            if q1 is None:
                raise RuntimeError("unreachable")
            require(e + 1 <= q1 <= 2 * e + 1, "sieve separator out of bounds")
            require((x1 % q1) != (y1 % q1), "sieve separator failed residue separation")

            x2 = 17
            y2 = 17 + (four_pow // 2)
            q2 = find_sieve_modulus(e, x2, y2)
            require(q2 is not None, "sieve separator missing for witness 2")
            if q2 is None:
                raise RuntimeError("unreachable")
            require(e + 1 <= q2 <= 2 * e + 1, "sieve separator 2 out of bounds")
            require((x2 % q2) != (y2 % q2), "sieve separator 2 failed residue separation")
            witness_q = q1

        rows.append([
            e,
            four_pow,
            central,
            lcm_half,
            bsum,
            lhs_fact,
            rhs_fact,
            witness_q,
        ])
    return rows


def format_matrix(rows: list[list[int]]) -> str:
    rendered_rows = ["    [" + ",".join(str(v) for v in row) + "]" for row in rows]
    return "[\n" + ",\n".join(rendered_rows) + "\n  ]"


def render_certificate(cert: dict[str, object]) -> str:
    keys = [
        "factorial_sieve",
        "lagrange_moments",
        "presburger_census",
        "schmitt_chatter",
        "schmitt_equivalence",
        "schmitt_periodic",
        "unipotent_diffs",
        "unipotent_lifts",
    ]
    lines: list[str] = ["{"]
    lines.append('  "all_pass": true,')
    for k in keys:
        if k == "schmitt_chatter":
            lines.append('  "schema": "order1-periodic-trace-schmitt-v1",')
        matrix = cert[k]
        require(isinstance(matrix, list), "expected matrix list")
        if not isinstance(matrix, list):
            raise RuntimeError("unreachable")
        comma = "," if k != keys[-1] else ""
        lines.append(f'  "{k}": {format_matrix(matrix)}{comma}')
    lines.append("}")
    text = "\n".join(lines) + "\n"
    parsed = json.loads(text)
    require(parsed == cert, "rendered JSON round-trip mismatch")
    return text


def build_certificate() -> dict[str, object]:
    diff_rows, lift_rows = verify_unipotent_diffs()
    return {
        "all_pass": True,
        "factorial_sieve": verify_factorial_sieve(),
        "lagrange_moments": verify_lagrange_moments(),
        "presburger_census": verify_presburger_census(),
        "schema": "order1-periodic-trace-schmitt-v1",
        "schmitt_chatter": verify_schmitt_chatter(),
        "schmitt_equivalence": verify_schmitt_equivalence(),
        "schmitt_periodic": verify_schmitt_periodic(),
        "unipotent_diffs": diff_rows,
        "unipotent_lifts": lift_rows,
    }


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Emit exact integer certificate for Order-1 Schmitt-PAC and factorial sieve."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output path for certificate JSON (defaults to stdout).",
    )
    args = parser.parse_args(argv)
    cert = build_certificate()
    rendered = render_certificate(cert)
    if args.out is not None:
        args.out.write_text(rendered, encoding="utf-8")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
