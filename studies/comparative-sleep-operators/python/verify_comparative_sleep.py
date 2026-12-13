#!/usr/bin/env python3
"""Exact rational verifier and 100-mutant suite for comparative sleep operators.

Evaluates all five theorem families (variational WT-NREM, USWS block-alternating
consolidation & sparse MoE co-activation, cadence/duty-cycle/resolvent gap,
hysteretic Schmitt switching & bond-Laplacian Foster leverage, and active-replay
necessity) using exact integer and Fraction arithmetic with zero floats and zero
bare assertions.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Callable


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def fpair(x: Fraction | int) -> list[int]:
    q = Fraction(x)
    return [q.numerator, q.denominator]


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m = len(a)
    k = len(a[0])
    n = len(b[0])
    return [
        [sum(a[i][t] * b[t][j] for t in range(k)) for j in range(n)]
        for i in range(m)
    ]


def mat_add_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale_int(s: int, a: list[list[int]]) -> list[list[int]]:
    return [[s * v for v in row] for row in a]


def mat_trans_int(a: list[list[int]]) -> list[list[int]]:
    m = len(a)
    n = len(a[0])
    return [[a[i][j] for i in range(m)] for j in range(n)]


def mat_id_int(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_trace_int(a: list[list[int]]) -> int:
    return sum(a[i][i] for i in range(len(a)))


def mat_vec_int(a: list[list[int]], v: list[int]) -> list[int]:
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def dot_int(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def quad_int(h: list[list[int]], v: list[int]) -> int:
    return dot_int(v, mat_vec_int(h, v))


def mat_trace_quad_int(h: list[list[int]], x: list[list[int]]) -> int:
    return sum(quad_int(h, row) for row in x)


def frob_sq_int(x: list[list[int]]) -> int:
    return sum(v * v for row in x for v in row)


def comm_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return mat_sub_int(mat_mul_int(a, b), mat_mul_int(b, a))


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(a)
    k = len(a[0])
    n = len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_sub_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_add_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale_q(s: Fraction, a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[s * v for v in row] for row in a]


def quad_q(h: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    n = len(v)
    return sum(
        (v[i] * h[i][j] * v[j] for i in range(n) for j in range(n)),
        Fraction(0),
    )


def mat_trace_quad_q(h: list[list[Fraction]], x: list[list[Fraction]]) -> Fraction:
    return sum((quad_q(h, row) for row in x), Fraction(0))


def frob_sq_q(x: list[list[Fraction]]) -> Fraction:
    return sum((v * v for row in x for v in row), Fraction(0))


def to_qmat(a: list[list[int]], den: int = 1) -> list[list[Fraction]]:
    return [[Fraction(v, den) for v in row] for row in a]


# ---------------------------------------------------------------------------
# Section 1: Variational WT-NREM
# ---------------------------------------------------------------------------

WT_H = [[2, 1], [1, 2]]
WT_W = [[2, 1], [-1, 4]]
WT_WSTAR_NUM = [[22, 13], [-5, 40]]
WT_WSTAR_DEN = 15
WT_D = [[1, -1], [0, 1]]
WT_AN, WT_AD = 3, 2
WT_GN, WT_GD = 1, 3


def wt_cleared_obj_q(
    h: list[list[Fraction]],
    w: list[list[Fraction]],
    x: list[list[Fraction]],
    an: int,
    ad: int,
    gn: int,
    gd: int,
) -> Fraction:
    diff_w = mat_sub_q(x, w)
    diff_g = mat_sub_q(mat_scale_q(Fraction(gd), x), mat_scale_q(Fraction(gn), w))
    return Fraction(ad * gd * gd) * mat_trace_quad_q(h, diff_w) + Fraction(an) * frob_sq_q(diff_g)


def wt_normal_eq_holds(
    h: list[list[int]],
    w_scaled: list[list[int]],
    wstar_scaled: list[list[int]],
    an: int,
    ad: int,
    gn: int,
    gd: int,
) -> bool:
    n = len(h)
    eye = mat_id_int(n)
    lhs = mat_mul_int(
        mat_scale_int(gd, wstar_scaled),
        mat_add_int(mat_scale_int(ad, h), mat_scale_int(an, eye)),
    )
    rhs = mat_mul_int(
        w_scaled,
        mat_add_int(mat_scale_int(ad * gd, h), mat_scale_int(an * gn, eye)),
    )
    return lhs == rhs


def wt_mode_eval(lam: Fraction, a: Fraction, gamma: Fraction) -> dict[str, Any]:
    f_val = (lam + gamma * a) / (lam + a)
    dist = lam * (Fraction(1) - f_val) ** 2
    dist_closed = (Fraction(1) - gamma) ** 2 * a * a * lam / ((lam + a) ** 2)
    require(dist == dist_closed, "WT mode distortion identity failed")
    ceiling = (Fraction(1) - gamma) ** 2 * a / 4
    residual = ceiling - dist
    res_closed = (Fraction(1) - gamma) ** 2 * a * (lam - a) ** 2 / (4 * (lam + a) ** 2)
    require(residual == res_closed, "WT ceiling residual identity failed")
    require(residual >= 0, "WT ceiling violated")
    l_min = lam * (Fraction(1) - f_val) ** 2 + a * (f_val - gamma) ** 2
    l_min_closed = (Fraction(1) - gamma) ** 2 * a * lam / (lam + a)
    require(l_min == l_min_closed, "WT minimum objective identity failed")
    return {
        "lambda": fpair(lam),
        "f": fpair(f_val),
        "distortion": fpair(dist),
        "ceiling": fpair(ceiling),
        "ceiling_residual": fpair(residual),
        "l_min": fpair(l_min),
        "equality_at_a": bool(residual == 0 and lam == a),
    }


def verify_family4b() -> tuple[dict[str, Any], list[dict[str, Any]]]:
    hq = to_qmat(WT_H)
    wq = to_qmat(WT_W)
    wsq = to_qmat(WT_WSTAR_NUM, WT_WSTAR_DEN)
    dq = to_qmat(WT_D)
    w_pert = mat_add_q(wsq, dq)

    normal_ok = wt_normal_eq_holds(
        WT_H,
        mat_scale_int(WT_WSTAR_DEN, WT_W),
        WT_WSTAR_NUM,
        WT_AN,
        WT_AD,
        WT_GN,
        WT_GD,
    )
    require(normal_ok, "WT normal equation witness failed")

    q_h_d = mat_trace_quad_int(WT_H, WT_D)
    frob_d = frob_sq_int(WT_D)
    require(q_h_d == 4 and frob_d == 3, "WT perturbation norms mismatch")

    l_w = wt_cleared_obj_q(hq, wq, wq, WT_AN, WT_AD, WT_GN, WT_GD)
    l_ws = wt_cleared_obj_q(hq, wq, wsq, WT_AN, WT_AD, WT_GN, WT_GD)
    l_wp = wt_cleared_obj_q(hq, wq, w_pert, WT_AN, WT_AD, WT_GN, WT_GD)
    excess_diff = l_wp - l_ws
    excess_quad = Fraction(WT_GD * WT_GD * (WT_AD * q_h_d + WT_AN * frob_d))
    require(l_w == Fraction(264), "L(W) mismatch")
    require(l_ws == Fraction(672, 5), "L(W_*) mismatch")
    require(l_wp == Fraction(1437, 5), "L(W_* + D) mismatch")
    require(excess_diff == excess_quad == Fraction(153), "WT excess mismatch")

    # Supplementary control: gamma = 1 yields zero ceiling and zero distortion
    a_q = Fraction(WT_AN, WT_AD)
    g_q = Fraction(WT_GN, WT_GD)
    ctrl_g1 = wt_mode_eval(Fraction(3), a_q, Fraction(1))
    require(ctrl_g1["distortion"] == [0, 1] and ctrl_g1["ceiling_residual"] == [0, 1], "gamma=1 control failed")

    modes = [
        wt_mode_eval(Fraction(0), a_q, g_q),
        wt_mode_eval(Fraction(3, 2), a_q, g_q),
        wt_mode_eval(Fraction(3), a_q, g_q),
    ]
    require(modes[0]["f"] == [1, 3] and modes[0]["ceiling_residual"] == [1, 6], "lam=0 mode mismatch")
    require(modes[1]["equality_at_a"] is True and modes[1]["distortion"] == [1, 6], "lam=3/2 mode mismatch")
    require(modes[2]["distortion"] == [4, 27] and modes[2]["ceiling_residual"] == [1, 54], "lam=3 mode mismatch")

    wt_var = {
        "normal_eq_ok": normal_ok,
        "q_h_d": q_h_d,
        "frob_sq_d": frob_d,
        "l_w": fpair(l_w),
        "l_w_star": fpair(l_ws),
        "l_w_perturbed": fpair(l_wp),
        "excess_from_diff": fpair(excess_diff),
        "excess_from_quad": fpair(excess_quad),
        "strict_minimizer_ok": bool(excess_diff > 0 and l_ws < l_w),
    }
    return wt_var, modes


# ---------------------------------------------------------------------------
# Section 2: USWS & Sparse Top-k MoE Co-Activation
# ---------------------------------------------------------------------------

USWS_SCALAR_A, USWS_SCALAR_B, USWS_SCALAR_C = 2, -1, 3
USWS_A = [[3, 1], [1, 3]]
USWS_B = [[1, 1], [-1, 1]]
USWS_C = [[3, 0], [0, 2]]
USWS_AINV_NUM = [[3, -1], [-1, 3]]
USWS_AINV_DEN = 8
USWS_Y = [1, -2]
USWS_Z = [0, 4]
USWS_D = 4


def usws_scalar_quad(a: int, b: int, c: int, x: Fraction, y: Fraction) -> Fraction:
    return Fraction(a) * x * x + Fraction(2 * b) * x * y + Fraction(c) * y * y


def usws_gs_step(a: int, b: int, c: int, y: Fraction) -> tuple[Fraction, Fraction]:
    x_next = Fraction(-b, a) * y
    y_next = Fraction(-b, c) * x_next
    return x_next, y_next


def moe_pair_density(k: int, e: int) -> Fraction:
    require(2 <= k <= e, "MoE parameters must satisfy 2 <= k <= E")
    return Fraction(k * (k - 1), e * (e - 1))


def verify_family5() -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    a, b, c = USWS_SCALAR_A, USWS_SCALAR_B, USWS_SCALAR_C
    det = a * c - b * b
    require(a > 0 and c > 0 and det > 0, "Scalar USWS Hessian not SPD")
    schur = Fraction(det, a)
    rho = Fraction(b * b, a * c)
    alpha = 1
    rho_damped = Fraction(b * b, (a + alpha) * (c + alpha))
    damping_gap = rho - rho_damped
    damping_formula = Fraction(b * b * alpha * (a + c + alpha), a * c * (a + alpha) * (c + alpha))
    require(damping_gap == damping_formula == Fraction(1, 12), "USWS damping identity failed")

    # Control b = 0: zero improvement
    require(Fraction(0, a * c) == Fraction(0, (a + alpha) * (c + alpha)), "b=0 control failed")

    x0, y0 = Fraction(2), Fraction(6)
    q0 = usws_scalar_quad(a, b, c, x0, y0)
    x1, y1 = usws_gs_step(a, b, c, y0)
    q1 = usws_scalar_quad(a, b, c, x1, y1)
    x2, y2 = usws_gs_step(a, b, c, y1)
    q2 = usws_scalar_quad(a, b, c, x2, y2)

    require((x0, y0, q0) == (Fraction(2), Fraction(6), Fraction(92)), "Cycle 0 mismatch")
    require((x1, y1, q1) == (Fraction(3), Fraction(1), Fraction(15)), "Cycle 1 mismatch")
    require((x2, y2, q2) == (Fraction(1, 2), Fraction(1, 6), Fraction(5, 12)), "Cycle 2 mismatch")

    drop01_ok = (q0 - q1) == Fraction(a) * (x0 - x1) ** 2 + Fraction(c) * (y0 - y1) ** 2
    drop12_ok = (q1 - q2) == Fraction(a) * (x1 - x2) ** 2 + Fraction(c) * (y1 - y2) ** 2
    ratio12_ok = q2 == rho * rho * q1
    ratio01_diff = q1 != rho * rho * q0
    require(drop01_ok and drop12_ok and ratio12_ok and ratio01_diff, "USWS energy relations failed")

    decay_k = 3
    p_num, q_den = b * b, a * c
    decay_m = decay_k * p_num + 1
    rho_pow_m = rho ** decay_m
    decay_ok = decay_k * (p_num ** decay_m) < (q_den ** decay_m)
    require(decay_m == 4 and rho_pow_m == Fraction(1, 1296) and decay_ok, "USWS geometric decay failed")
    # Control p = 0: 0^1 = 0 < 1/K
    require(decay_k * (0 ** 1) < (q_den ** 1), "p=0 decay control failed")

    usws_scalar = {
        "det": det,
        "schur": fpair(schur),
        "rho": fpair(rho),
        "rho_damped": fpair(rho_damped),
        "damping_gap": fpair(damping_gap),
        "cycles": [
            [fpair(x0), fpair(y0), fpair(q0)],
            [fpair(x1), fpair(y1), fpair(q1)],
            [fpair(x2), fpair(y2), fpair(q2)],
        ],
        "energy_drop_01_ok": drop01_ok,
        "energy_drop_12_ok": drop12_ok,
        "ratio_12_equals_rho_sq": ratio12_ok,
        "ratio_01_differs_from_rho_sq": ratio01_diff,
        "decay_k": decay_k,
        "decay_m": decay_m,
        "rho_pow_m": fpair(rho_pow_m),
        "decay_below_inv_k": decay_ok,
    }

    # 4x4 block USWS witness
    require(
        mat_mul_int(USWS_A, USWS_AINV_NUM) == mat_scale_int(USWS_AINV_DEN, mat_id_int(2)),
        "Block A inverse certificate failed",
    )
    a_inv_q = to_qmat(USWS_AINV_NUM, USWS_AINV_DEN)
    b_q = to_qmat(USWS_B)
    bt_q = to_qmat(mat_trans_int(USWS_B))
    c_q = to_qmat(USWS_C)
    c_inv_q = [[Fraction(1, 3), Fraction(0)], [Fraction(0), Fraction(1, 2)]]
    s_q = mat_sub_q(c_q, mat_mul_q(bt_q, mat_mul_q(a_inv_q, b_q)))
    require(s_q == [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3, 2)]], "Block Schur mismatch")

    j_mat = mat_mul_q(a_inv_q, mat_mul_q(b_q, mat_mul_q(c_inv_q, bt_q)))
    require(
        j_mat == [[Fraction(7, 24), Fraction(-1, 24)], [Fraction(-1, 24), Fraction(7, 24)]],
        "Block iteration matrix J mismatch",
    )
    v1 = [Fraction(1), Fraction(-1)]
    v2 = [Fraction(1), Fraction(1)]
    jv1 = [sum((j_mat[i][t] * v1[t] for t in range(2)), Fraction(0)) for i in range(2)]
    jv2 = [sum((j_mat[i][t] * v2[t] for t in range(2)), Fraction(0)) for i in range(2)]
    eig1 = Fraction(1, 3)
    eig2 = Fraction(1, 4)
    require(jv1 == [eig1 * x for x in v1] and jv2 == [eig2 * x for x in v2], "Block J eigenpairs failed")

    # Cleared Schur vector identity A*z = -d*B*y
    az = mat_vec_int(USWS_A, USWS_Z)
    neg_dby = [-USWS_D * v for v in mat_vec_int(USWS_B, USWS_Y)]
    az_ok = az == neg_dby
    dy = [USWS_D * v for v in USWS_Y]
    block_q = quad_int(USWS_A, USWS_Z) + 2 * dot_int(USWS_Z, mat_vec_int(USWS_B, dy)) + quad_int(USWS_C, dy)
    schur_rhs = USWS_D * USWS_D * quad_int(USWS_C, USWS_Y) + USWS_D * dot_int(USWS_Z, mat_vec_int(USWS_B, USWS_Y))
    schur_id_ok = (block_q == schur_rhs == 128) and (
        Fraction(block_q) == Fraction(USWS_D * USWS_D) * quad_q(s_q, [Fraction(v) for v in USWS_Y])
    )
    require(az_ok and schur_id_ok, "Cleared block Schur witness failed")

    usws_block = {
        "schur": [[fpair(v) for v in row] for row in s_q],
        "j_mat": [[fpair(v) for v in row] for row in j_mat],
        "eig_1": fpair(eig1),
        "eig_2": fpair(eig2),
        "spectral_radius": fpair(eig1),
        "az_eq_neg_dby": az_ok,
        "block_quad": block_q,
        "schur_identity_ok": schur_id_ok,
    }

    # Sparse top-k MoE pairwise co-activation density
    p_8_256 = moe_pair_density(8, 256)
    p_8_128 = moe_pair_density(8, 128)
    p_2_2 = moe_pair_density(2, 2)
    p_8_8 = moe_pair_density(8, 8)
    dk = moe_pair_density(9, 128) - p_8_128
    de = p_8_128 - moe_pair_density(8, 129)
    require(p_8_256 == Fraction(7, 8160) and p_8_256 < Fraction(86, 100000), "P(8,256) failed")
    require(p_8_128 == Fraction(7, 2032) and p_8_128 < Fraction(345, 100000), "P(8,128) failed")
    require(p_2_2 == Fraction(1) and p_8_8 == Fraction(1), "Boundary MoE density failed")
    require(dk == Fraction(2 * 8, 128 * 127) and dk > 0, "MoE k-monotonicity failed")
    require(de == Fraction(2 * 8 * 7, 128 * 127 * 129) and de > 0, "MoE E-monotonicity failed")

    moe = {
        "p_8_256": fpair(p_8_256),
        "lt_86e5": bool(p_8_256 < Fraction(86, 100000)),
        "p_8_128": fpair(p_8_128),
        "lt_345e5": bool(p_8_128 < Fraction(345, 100000)),
        "p_2_2": fpair(p_2_2),
        "p_8_8": fpair(p_8_8),
        "delta_k_8_128": fpair(dk),
        "delta_e_8_128": fpair(de),
        "monotone_ok": bool(dk > 0 and de > 0),
    }
    return usws_scalar, usws_block, moe


# ---------------------------------------------------------------------------
# Section 3: Microsleep Cadence, Duty Cycle, & Resolvent Gap
# ---------------------------------------------------------------------------

RES2_HBLK = [[2, 0], [0, 3]]
RES2_HOFF = [[0, -1], [-1, 0]]
RES2_R = [[4, 0], [0, 3]]
RES2_D1 = 12
RES2_S = [[4, 1], [1, 3]]
RES2_D2 = 11

RES4_HBLK = [
    [3, 1, 0, 0],
    [1, 3, 0, 0],
    [0, 0, 3, 0],
    [0, 0, 0, 2],
]
RES4_HOFF = [
    [0, 0, 1, 1],
    [0, 0, -1, 1],
    [1, -1, 0, 0],
    [1, 1, 0, 0],
]
RES4_R = [
    [16, -4, 0, 0],
    [-4, 16, 0, 0],
    [0, 0, 15, 0],
    [0, 0, 0, 20],
]
RES4_D1 = 60
RES4_S = [
    [41, -11, -13, -10],
    [-11, 41, 13, -10],
    [-13, 13, 39, 0],
    [-10, -10, 0, 50],
]
RES4_D2 = 130


def cadence_obj(alpha: Fraction, beta: Fraction, t: Fraction) -> Fraction:
    return alpha * t + beta / t


def duty_obj(u: Fraction, c: Fraction, kappa: Fraction, eta: Fraction) -> Fraction:
    return u * (Fraction(1) - eta) / (c * eta) + kappa * eta


def verify_resolvent_case(
    h_blk: list[list[int]],
    h_off: list[list[int]],
    r_mat: list[list[int]],
    d1: int,
    s_mat: list[list[int]],
    d2: int,
    a: int,
    gamma: Fraction,
) -> dict[str, Any]:
    n = len(h_blk)
    eye = mat_id_int(n)
    u_mat = mat_add_int(h_blk, mat_scale_int(a, eye))
    v_mat = mat_add_int(u_mat, h_off)

    inv_ok = (
        mat_mul_int(u_mat, r_mat) == mat_scale_int(d1, eye)
        and mat_mul_int(r_mat, u_mat) == mat_scale_int(d1, eye)
        and mat_mul_int(v_mat, s_mat) == mat_scale_int(d2, eye)
        and mat_mul_int(s_mat, v_mat) == mat_scale_int(d2, eye)
    )
    gap_lhs = mat_sub_int(mat_scale_int(d2, r_mat), mat_scale_int(d1, s_mat))
    gap_rhs = mat_mul_int(mat_mul_int(r_mat, h_off), s_mat)
    res_ok = gap_lhs == gap_rhs

    comm_h = comm_int(h_blk, h_off)
    comm_rs = comm_int(r_mat, s_mat)
    comm_lhs = mat_mul_int(mat_mul_int(comm_h, r_mat), s_mat)
    comm_rhs = mat_mul_int(mat_mul_int(u_mat, v_mat), comm_rs)
    comm_ok = comm_lhs == comm_rhs

    # WT operator difference F_blk - F_tot = -(1-gamma)*a*(R*H_off*S)/(d1*d2)
    rq = to_qmat(r_mat, d1)
    sq = to_qmat(s_mat, d2)
    iq = to_qmat(eye)
    c_wt = (Fraction(1) - gamma) * Fraction(a)
    f_blk = mat_sub_q(iq, mat_scale_q(c_wt, rq))
    f_tot = mat_sub_q(iq, mat_scale_q(c_wt, sq))
    wt_diff = mat_sub_q(f_blk, f_tot)
    wt_rhs = mat_scale_q(-c_wt, to_qmat(gap_rhs, d1 * d2))
    wt_ok = wt_diff == wt_rhs

    require(inv_ok and res_ok and comm_ok and wt_ok, "Resolvent witness failed")
    return {
        "inv_certs_ok": inv_ok,
        "resolvent_id_ok": res_ok,
        "comm_id_ok": comm_ok,
        "wt_gap_id_ok": wt_ok,
        "gap_mat": gap_lhs,
        "comm_h": comm_h,
        "comm_rs": comm_rs,
    }


def verify_family6() -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]:
    # 6a. Microsleep cadence
    alpha, beta = Fraction(2), Fraction(18)
    t_star, t_test = Fraction(3), Fraction(2)
    require(alpha * t_star * t_star == beta, "Cadence stationarity failed")
    j_star = cadence_obj(alpha, beta, t_star)
    j_test = cadence_obj(alpha, beta, t_test)
    excess = j_test - j_star
    excess_formula = alpha * (t_test - t_star) ** 2 / t_test
    res_cleared = (2 * 2 * 2 + 18) ** 2 - 4 * 2 * 18 * (2 * 2)
    require(j_star == Fraction(12) and j_test == Fraction(13), "Cadence values mismatch")
    require(excess == excess_formula == Fraction(1) and res_cleared == 100, "Cadence excess mismatch")
    cadence = {
        "alpha": 2,
        "beta": 18,
        "t_star": fpair(t_star),
        "t_test": fpair(t_test),
        "j_star": fpair(j_star),
        "j_test": fpair(j_test),
        "excess": fpair(excess),
        "excess_formula": fpair(excess_formula),
        "amgm_residual_cleared": res_cleared,
        "strict_opt_ok": bool(excess > 0),
    }

    # 6b. Compute-constrained duty cycle
    c_q, k_q = Fraction(3), Fraction(4)
    u_int = Fraction(3)
    eta_s_int, eta_t_int = Fraction(1, 2), Fraction(1, 4)
    require(c_q * k_q * eta_s_int * eta_s_int == u_int, "Duty interior stationarity failed")
    dj_s_int = duty_obj(u_int, c_q, k_q, eta_s_int)
    dj_t_int = duty_obj(u_int, c_q, k_q, eta_t_int)
    d_ex_int = dj_t_int - dj_s_int
    d_ex_int_f = k_q * (eta_t_int - eta_s_int) ** 2 / eta_t_int
    sqfree_int = (c_q * eta_t_int * dj_t_int + u_int * eta_t_int) ** 2 - 4 * c_q * k_q * u_int * eta_t_int * eta_t_int
    require(dj_s_int == Fraction(3) and dj_t_int == Fraction(4), "Duty interior values mismatch")
    require(d_ex_int == d_ex_int_f == Fraction(1) and sqfree_int == Fraction(81, 16), "Duty interior excess mismatch")

    u_eq = Fraction(12)
    dj_s_eq = duty_obj(u_eq, c_q, k_q, Fraction(1))
    dj_t_eq = duty_obj(u_eq, c_q, k_q, Fraction(1, 2))
    d_ex_eq = dj_t_eq - dj_s_eq
    require(dj_s_eq == Fraction(4) and dj_t_eq == Fraction(6) and d_ex_eq == Fraction(2), "Duty boundary eq mismatch")

    u_sat = Fraction(15)
    dj_s_sat = duty_obj(u_sat, c_q, k_q, Fraction(1))
    dj_t_sat = duty_obj(u_sat, c_q, k_q, Fraction(1, 2))
    d_ex_sat = dj_t_sat - dj_s_sat
    require(dj_s_sat == Fraction(4) and dj_t_sat == Fraction(7) and d_ex_sat == Fraction(3), "Duty saturated mismatch")

    # Monotonicity checks
    # Interior: kappa 4 -> 16 drops eta_* from 1/2 to 1/4, J* rises from 3 to 7
    j_k16 = duty_obj(u_int, c_q, Fraction(16), Fraction(1, 4))
    int_mono_ok = (Fraction(1, 4) < Fraction(1, 2)) and (j_k16 > dj_s_int)
    # Plateau: u=15, c=3, kappa 4 -> 5 keeps eta_* = 1, J* rises 4 -> 5
    plat_ok = (min(Fraction(1), Fraction(15, 12)) == Fraction(1)) and (min(Fraction(1), Fraction(15, 15)) == Fraction(1)) and (duty_obj(u_sat, c_q, Fraction(5), Fraction(1)) > dj_s_sat)
    require(int_mono_ok and plat_ok, "Duty monotonicity checks failed")

    duty = {
        "interior": {
            "u": 3,
            "c": 3,
            "kappa": 4,
            "eta_star": fpair(eta_s_int),
            "eta_test": fpair(eta_t_int),
            "j_star": fpair(dj_s_int),
            "j_test": fpair(dj_t_int),
            "excess": fpair(d_ex_int),
            "sqfree_residual": fpair(sqfree_int),
        },
        "boundary_eq": {
            "u": 12,
            "c": 3,
            "kappa": 4,
            "eta_star": [1, 1],
            "eta_test": [1, 2],
            "j_star": fpair(dj_s_eq),
            "j_test": fpair(dj_t_eq),
            "excess": fpair(d_ex_eq),
        },
        "boundary_sat": {
            "u": 15,
            "c": 3,
            "kappa": 4,
            "eta_star": [1, 1],
            "eta_test": [1, 2],
            "j_star": fpair(dj_s_sat),
            "j_test": fpair(dj_t_sat),
            "excess": fpair(d_ex_sat),
        },
        "interior_kappa_strict_dec_ok": int_mono_ok,
        "plateau_flat_opt_inc_ok": plat_ok,
    }

    # 6c. Resolvent 2x2 + commuting nonzero control + Resolvent 4x4
    gamma_q = Fraction(1, 3)
    r2 = verify_resolvent_case(RES2_HBLK, RES2_HOFF, RES2_R, RES2_D1, RES2_S, RES2_D2, 1, gamma_q)
    require(r2["gap_mat"] == [[-4, -12], [-12, -3]], "2x2 gap mismatch")
    require(r2["comm_rs"] == [[0, 1], [-1, 0]], "2x2 comm_rs mismatch")

    # Commuting nonzero off-block control: H_blk = 2I, H_off = [[0,1],[1,0]], a=1
    c_blk = [[2, 0], [0, 2]]
    c_off = [[0, 1], [1, 0]]
    c_r = [[1, 0], [0, 1]]
    c_s = [[3, -1], [-1, 3]]
    rc = verify_resolvent_case(c_blk, c_off, c_r, 3, c_s, 8, 1, gamma_q)
    comm_ctrl_ok = (rc["comm_h"] == [[0, 0], [0, 0]] and rc["comm_rs"] == [[0, 0], [0, 0]] and rc["gap_mat"] != [[0, 0], [0, 0]])
    require(comm_ctrl_ok, "Commuting nonzero coupling control failed")
    r2["commuting_nonzero_gap_ok"] = comm_ctrl_ok

    r4_full = verify_resolvent_case(RES4_HBLK, RES4_HOFF, RES4_R, RES4_D1, RES4_S, RES4_D2, 1, gamma_q)
    comm_h_ab = [[r4_full["comm_h"][i][j] for j in (2, 3)] for i in (0, 1)]
    comm_rs_ab = [[r4_full["comm_rs"][i][j] for j in (2, 3)] for i in (0, 1)]
    require(comm_h_ab == [[-1, 2], [1, 2]] and comm_rs_ab == [[-65, 80], [65, 80]], "4x4 commutator blocks mismatch")
    r4 = {
        "inv_certs_ok": r4_full["inv_certs_ok"],
        "resolvent_id_ok": r4_full["resolvent_id_ok"],
        "comm_id_ok": r4_full["comm_id_ok"],
        "wt_gap_id_ok": r4_full["wt_gap_id_ok"],
        "comm_h_ab": comm_h_ab,
        "comm_rs_ab": comm_rs_ab,
    }
    return cadence, duty, r2, r4


# ---------------------------------------------------------------------------
# Section 4: Drosophila Schmitt Switch & Cnidarian Bond-Laplacian Leverage
# ---------------------------------------------------------------------------

BOND_B = [
    [1, -1, 0],
    [0, 1, -1],
    [0, 0, 1],
    [-1, 0, 0],
    [1, 0, -1],
]
BOND_K = [2, 3, 1, 2, 4]
BOND_R = [
    [31, 28, 26],
    [28, 48, 32],
    [26, 32, 36],
]
BOND_D = 88


def ceil_div_pos(gap: int, step: int) -> int:
    require(gap > 0 and step > 0, "ceil_div_pos requires positive arguments")
    return (gap + step - 1) // step


def schmitt_step(theta_low: int, theta_high: int, asleep: bool, s: int) -> bool:
    if not asleep:
        return s >= theta_high
    return not (s <= theta_low)


def schmitt_run(theta_low: int, theta_high: int, init_asleep: bool, seq: list[int]) -> tuple[list[bool], int, int]:
    states = [init_asleep]
    triggers = 0
    flips = 0
    st = init_asleep
    for s in seq:
        nxt = schmitt_step(theta_low, theta_high, st, s)
        if (not st) and nxt:
            triggers += 1
        if nxt != st:
            flips += 1
        states.append(nxt)
        st = nxt
    return states, triggers, flips


def single_run(theta: int, init_asleep: bool, seq: list[int]) -> tuple[list[bool], int]:
    states = [init_asleep]
    flips = 0
    st = init_asleep
    for s in seq:
        nxt = s >= theta
        if nxt != st:
            flips += 1
        states.append(nxt)
        st = nxt
    return states, flips


def diag_mat(vec: list[int]) -> list[list[int]]:
    n = len(vec)
    return [[vec[i] if i == j else 0 for j in range(n)] for i in range(n)]


def bond_eval(b_mat: list[list[int]], k_vec: list[int], r_mat: list[list[int]], d: int) -> tuple[list[list[int]], list[list[int]], list[list[int]]]:
    bt = mat_trans_int(b_mat)
    k_mat = diag_mat(k_vec)
    l_mat = mat_mul_int(bt, mat_mul_int(k_mat, b_mat))
    p_mat = mat_mul_int(mat_mul_int(k_mat, b_mat), mat_mul_int(r_mat, bt))
    m = len(k_vec)
    sens = [
        [(d * p_mat[i][i] if i == j else 0) - p_mat[i][j] * p_mat[j][i] for j in range(m)]
        for i in range(m)
    ]
    return l_mat, p_mat, sens


def verify_family7() -> tuple[dict[str, Any], dict[str, Any]]:
    l_thr, h_thr, d_step = 3, 8, 2
    k_dwell = ceil_div_pos(h_thr - l_thr, d_step)
    exact_div_k = ceil_div_pos(8 - 2, 2)
    require(k_dwell == 3 and exact_div_k == 3, "Ceiling dwell calculation mismatch")
    require((k_dwell - 1) * d_step < h_thr - l_thr <= k_dwell * d_step, "Ceiling dwell inequality failed")

    zw_states, zw_trigs, zw_flips = schmitt_run(l_thr, h_thr, False, [7, 7, 7, 7])
    require(all(not s for s in zw_states) and zw_trigs == 0 and zw_flips == 0, "Zero-waste witness failed")

    sl_states, sl_trigs, sl_flips = schmitt_run(l_thr, h_thr, False, [8, 6, 4, 3])
    require(sl_states == [False, True, True, True, False] and sl_trigs == 1 and sl_flips == 2, "Sleep ramp witness failed")

    aw_states, aw_trigs, aw_flips = schmitt_run(l_thr, h_thr, True, [3, 5, 7, 8])
    require(aw_states == [True, False, False, False, True] and aw_trigs == 1 and aw_flips == 2, "Awake ramp witness failed")

    osc = [8, 7, 8, 7, 8, 7, 8, 7]
    _, s_osc_flips = single_run(h_thr, False, osc)
    _, h_osc_trigs, h_osc_flips = schmitt_run(l_thr, h_thr, False, osc)
    require(s_osc_flips == 8 and h_osc_trigs == 1 and h_osc_flips == 1, "Oscillating chatter witness failed")

    schmitt = {
        "theta_low": l_thr,
        "theta_high": h_thr,
        "delta_max": d_step,
        "k_dwell": k_dwell,
        "exact_div_k": exact_div_k,
        "zero_waste_triggers": zw_trigs,
        "zero_waste_flips": zw_flips,
        "sleep_ramp_stay_steps": 3,
        "sleep_ramp_exits_at_step": 4,
        "awake_ramp_stay_steps": 3,
        "awake_ramp_enters_at_step": 4,
        "single_osc_flips": s_osc_flips,
        "schmitt_osc_flips": h_osc_flips,
    }

    # 4b. Bond-Laplacian Foster leverage (prior art: Elmeligy, Pashine & Schwarz, arXiv:2611.22070)
    l_mat, p_mat, sens = bond_eval(BOND_B, BOND_K, BOND_R, BOND_D)
    eye_r = mat_id_int(3)
    inv_ok = (
        mat_mul_int(l_mat, BOND_R) == mat_scale_int(BOND_D, eye_r)
        and mat_mul_int(BOND_R, l_mat) == mat_scale_int(BOND_D, eye_r)
    )
    idem_ok = mat_mul_int(p_mat, p_mat) == mat_scale_int(BOND_D, p_mat)
    foster_num = [p_mat[i][i] for i in range(5)]
    foster_sum = Fraction(sum(foster_num), BOND_D)
    row_sums_zero = all(sum(row) == 0 for row in sens)
    symm_ok = all(sens[i][j] == sens[j][i] for i in range(5) for j in range(5))
    offdiag_nonpos = all(sens[i][j] <= 0 for i in range(5) for j in range(5) if i != j)

    x_probe = [1, -2, 3, -1, 2]
    lhs_e = 2 * quad_int(sens, x_probe)
    rhs_e = sum(
        p_mat[i][j] * p_mat[j][i] * (x_probe[i] - x_probe[j]) ** 2
        for i in range(5)
        for j in range(5)
    )
    energy_ok = (lhs_e == rhs_e) and (lhs_e >= 0)

    require(inv_ok and idem_ok and row_sums_zero and symm_ok and offdiag_nonpos and energy_ok, "Diamond bond witness failed")
    require(foster_num == [46, 60, 36, 62, 60] and foster_sum == Fraction(3), "Diamond Foster leverage mismatch")
    require(sens[0] == [1932, -1176, -72, -36, -648], "Diamond sensitivity row 0 mismatch")

    # Single bridge control: B=[[1]], k=[5], R=[[1]], d=5
    bl, bp, bs = bond_eval([[1]], [5], [[1]], 5)
    require(bl == [[5]] and bp == [[5]] and bs == [[0]], "Bridge control failed")

    bond = {
        "inv_cert_ok": inv_ok,
        "idempotent_ok": idem_ok,
        "row_sums_zero_ok": row_sums_zero,
        "symm_ok": symm_ok,
        "offdiag_nonpos_ok": offdiag_nonpos,
        "energy_id_ok": energy_ok,
        "foster_num": foster_num,
        "foster_den": BOND_D,
        "foster_sum": fpair(foster_sum),
        "sens_row0": sens[0],
        "bridge_foster": fpair(Fraction(bp[0][0], 5)),
        "bridge_sens": bs[0][0],
    }
    return schmitt, bond


# ---------------------------------------------------------------------------
# Section 5: Torpor Anti-Example — Active-Replay Necessity Barrier
# ---------------------------------------------------------------------------

TORP_H = [[1, 1], [1, 1]]
TORP_T = [1, 1]
TORP_U = [2, -2]
TORP_W = [3, -1]
TORP_MAT_W = [[1, 1], [2, 2]]


def solve_wt_2d_q(h_mat: list[list[int]], v: list[int], a: Fraction, gamma: Fraction) -> list[Fraction]:
    m00 = Fraction(h_mat[0][0]) + a
    m01 = Fraction(h_mat[0][1])
    m10 = Fraction(h_mat[1][0])
    m11 = Fraction(h_mat[1][1]) + a
    det = m00 * m11 - m01 * m10
    require(det != 0, "Singular 2x2 WT system")
    r0 = (Fraction(h_mat[0][0]) + gamma * a) * v[0] + Fraction(h_mat[0][1]) * v[1]
    r1 = Fraction(h_mat[1][0]) * v[0] + (Fraction(h_mat[1][1]) + gamma * a) * v[1]
    x0 = (m11 * r0 - m01 * r1) / det
    x1 = (-m10 * r0 + m00 * r1) / det
    require(m00 * x0 + m01 * x1 == r0 and m10 * x0 + m11 * x1 == r1, "2x2 WT solve residual")
    return [x0, x1]


def torpor_barrier_holds(
    h_true: list[list[int]],
    h_probed: list[list[int]],
    t_vec: list[int],
    u_vec: list[int],
    a: Fraction,
    gamma: Fraction,
) -> bool:
    hq = to_qmat(h_true)
    tq = [Fraction(v) for v in t_vec]
    uq = [Fraction(v) for v in u_vec]
    u_pass = solve_wt_2d_q(h_probed, u_vec, a, Fraction(1))
    t_blind = solve_wt_2d_q([[0, 0], [0, 0]], t_vec, a, gamma)
    u_act = solve_wt_2d_q(h_probed, u_vec, a, gamma)
    t_act = solve_wt_2d_q(h_probed, t_vec, a, gamma)
    u_norm = sum((v * v for v in uq), Fraction(0))
    pass_clear = u_norm - sum((v * v for v in u_pass), Fraction(0))
    act_clear = u_norm - sum((v * v for v in u_act), Fraction(0))
    blind_dist = quad_q(hq, [t_blind[i] - tq[i] for i in range(2)])
    act_dist = quad_q(hq, [t_act[i] - tq[i] for i in range(2)])
    return pass_clear == 0 and blind_dist > 0 and act_clear > 0 and act_dist < blind_dist


def torpor_matrix_blind_pos(
    h_true: list[list[int]],
    w_mat: list[list[int]],
    a: Fraction,
    gamma: Fraction,
) -> bool:
    hq = to_qmat(h_true)
    total = Fraction(0)
    for row in w_mat:
        w_blind = solve_wt_2d_q([[0, 0], [0, 0]], row, a, gamma)
        total += quad_q(hq, [w_blind[i] - Fraction(row[i]) for i in range(2)])
    return total > 0


def verify_family8() -> dict[str, Any]:
    hq = to_qmat(TORP_H)
    wq = [Fraction(v) for v in TORP_W]
    tq = [Fraction(v) for v in TORP_T]
    uq = [Fraction(v) for v in TORP_U]
    a = Fraction(3, 2)
    gamma = Fraction(1, 3)

    require(mat_vec_int(TORP_H, TORP_T) == [2 * v for v in TORP_T], "Torpor eigenmode t failed")
    require(mat_vec_int(TORP_H, TORP_U) == [0, 0], "Torpor nullspace u failed")
    q_t = quad_int(TORP_H, TORP_T)
    nsq_u = dot_int(TORP_U, TORP_U)
    require(q_t == 4 and nsq_u == 8, "Torpor quadratic/norm values mismatch")

    # Passive freeze (gamma = 1): W_pass = W
    w_pass = list(wq)
    pass_dist = quad_q(hq, [w_pass[i] - wq[i] for i in range(2)])
    pass_null_drop = Fraction(nsq_u) - sum((v * v for v in uq), Fraction(0))
    require(pass_dist == 0 and pass_null_drop == 0, "Passive freeze mismatch")

    # Blind shrinkage (H_probed = 0): W_blind = gamma * W
    w_blind = [gamma * v for v in wq]
    blind_dist = quad_q(hq, [w_blind[i] - wq[i] for i in range(2)])
    require(blind_dist == (Fraction(1) - gamma) ** 2 * Fraction(q_t) == Fraction(16, 9), "Blind shrinkage penalty mismatch")

    # Active covariance projection (H_probed = H_true):
    # F_WT(2) = (2 + 1/2)/(2 + 3/2) = 5/7; F_WT(0) = 1/3
    lam = Fraction(2)
    f_act = (lam + gamma * a) / (lam + a)
    require(f_act == Fraction(5, 7), "Active positive-mode transfer mismatch")
    w_act = [f_act * tq[i] + gamma * uq[i] for i in range(2)]
    require(w_act == [Fraction(29, 21), Fraction(1, 21)], "Active output vector mismatch")
    act_dist = quad_q(hq, [w_act[i] - wq[i] for i in range(2)])
    require(act_dist == Fraction(16, 49), "Active waking distortion mismatch")

    # Verify integer WT normal equation for scaled active witness
    wt_act_ok = wt_normal_eq_holds(TORP_H, [[63, -21]], [[29, 1]], 3, 2, 1, 3)
    require(wt_act_ok, "Active WT normal equation failed")

    dist_gap = blind_dist - act_dist
    unit_gap = (Fraction(1) - gamma) ** 2 * lam * lam * (lam + 2 * a) / ((lam + a) ** 2)
    require(dist_gap == Fraction(640, 441) and unit_gap == Fraction(320, 441), "Distortion gap mismatch")
    require(dist_gap == unit_gap * Fraction(2), "Amplitude scaling of unit gap failed")

    null_drop = (Fraction(1) - gamma * gamma) * Fraction(nsq_u)
    null_drop_cleared = (3 * 3 - 1 * 1) * nsq_u
    require(null_drop == Fraction(64, 9) and null_drop_cleared == 64, "Nullspace drop mismatch")

    # 2-row matrix analogue
    mat_e = mat_trace_quad_int(TORP_H, TORP_MAT_W)
    mat_blind_dist = (Fraction(1) - gamma) ** 2 * Fraction(mat_e)
    mat_act_dist = (Fraction(1) - f_act) ** 2 * Fraction(mat_e)
    require(mat_e == 20 and mat_blind_dist == Fraction(80, 9) and mat_act_dist == Fraction(80, 49), "Matrix torpor witness failed")
    require(torpor_barrier_holds(TORP_H, TORP_H, TORP_T, TORP_U, a, gamma), "Baseline torpor barrier failed")
    require(torpor_matrix_blind_pos(TORP_H, TORP_MAT_W, a, gamma), "Baseline torpor matrix blind penalty failed")

    return {
        "q_t": q_t,
        "norm_sq_u": nsq_u,
        "passive_dist": fpair(pass_dist),
        "passive_null_drop": fpair(pass_null_drop),
        "blind_dist": fpair(blind_dist),
        "active_dist": fpair(act_dist),
        "dist_gap": fpair(dist_gap),
        "unit_mode_gap": fpair(unit_gap),
        "active_transfer": fpair(f_act),
        "null_drop_cleared": null_drop_cleared,
        "null_drop": fpair(null_drop),
        "matrix_true_energy": mat_e,
        "matrix_blind_dist": fpair(mat_blind_dist),
        "matrix_active_dist": fpair(mat_act_dist),
        "barrier_ok": bool(wt_act_ok and pass_null_drop == 0 and blind_dist > act_dist and null_drop > 0),
    }


# ---------------------------------------------------------------------------
# 100 Distinct Single-Site Mutants (20 Categories x 5)
# ---------------------------------------------------------------------------

def build_mutants() -> list[tuple[str, str, str, Callable[[], bool]]]:
    """Return 100 single-site mutations; each callable returns True iff the mutant
    is KILLED (i.e. violates an independent reference invariant/witness check)."""
    hq = to_qmat(WT_H)
    wq = to_qmat(WT_W)
    wsq = to_qmat(WT_WSTAR_NUM, WT_WSTAR_DEN)
    dq = to_qmat(WT_D)
    w_pert = mat_add_q(wsq, dq)
    w15 = mat_scale_int(WT_WSTAR_DEN, WT_W)
    eye2 = mat_id_int(2)
    a_q = Fraction(3, 2)
    g_q = Fraction(1, 3)

    # Precompute reference bond matrices
    _, bond_p, bond_sens = bond_eval(BOND_B, BOND_K, BOND_R, BOND_D)

    muts: list[tuple[str, str, str, Callable[[], bool]]] = []

    def add(cat: str, name: str, survives_fn: Callable[[], bool]) -> None:
        idx = len(muts) + 1
        muts.append((f"M{idx:03d}", cat, name, lambda f=survives_fn: not f()))

    # 01. WT normal equation (5)
    add("01_wt_normal", "drop_outer_gd", lambda:
        mat_mul_int(WT_WSTAR_NUM, mat_add_int(mat_scale_int(WT_AD, WT_H), mat_scale_int(WT_AN, eye2)))
        == mat_mul_int(w15, mat_add_int(mat_scale_int(WT_AD * WT_GD, WT_H), mat_scale_int(WT_AN * WT_GN, eye2))))
    add("01_wt_normal", "ad_to_an", lambda:
        wt_normal_eq_holds(WT_H, w15, WT_WSTAR_NUM, WT_AN, WT_AN, WT_GN, WT_GD))
    add("01_wt_normal", "diagonalize_H", lambda:
        wt_normal_eq_holds([[2, 0], [0, 2]], w15, WT_WSTAR_NUM, WT_AN, WT_AD, WT_GN, WT_GD))
    add("01_wt_normal", "rhs_gn_to_gd", lambda:
        wt_normal_eq_holds(WT_H, w15, WT_WSTAR_NUM, WT_AN, WT_AD, WT_GD, WT_GD))
    add("01_wt_normal", "reverse_rhs_product", lambda:
        mat_mul_int(mat_scale_int(WT_GD, WT_WSTAR_NUM), mat_add_int(mat_scale_int(WT_AD, WT_H), mat_scale_int(WT_AN, eye2)))
        == mat_mul_int(mat_add_int(mat_scale_int(WT_AD * WT_GD, WT_H), mat_scale_int(WT_AN * WT_GN, eye2)), w15))

    # 02. Square completion (5)
    ref_excess = Fraction(153)
    def mut_wt_obj(ad: int, gd_q: int, h_mat: list[list[Fraction]], gn: int, an: int) -> bool:
        def obj(x: list[list[Fraction]]) -> Fraction:
            return (
                Fraction(ad * gd_q) * mat_trace_quad_q(h_mat, mat_sub_q(x, wq))
                + Fraction(an) * frob_sq_q(mat_sub_q(mat_scale_q(Fraction(WT_GD), x), mat_scale_q(Fraction(gn), wq)))
            )
        return (obj(w_pert) - obj(wsq)) == ref_excess

    add("02_square_completion", "drop_ad", lambda: mut_wt_obj(1, WT_GD * WT_GD, hq, WT_GN, WT_AN))
    add("02_square_completion", "drop_one_gd", lambda: mut_wt_obj(WT_AD, WT_GD, hq, WT_GN, WT_AN))
    add("02_square_completion", "H_to_I", lambda: mut_wt_obj(WT_AD, WT_GD * WT_GD, to_qmat(eye2), WT_GN, WT_AN))
    add("02_square_completion", "ridge_target_gn_to_gd", lambda: mut_wt_obj(WT_AD, WT_GD * WT_GD, hq, WT_GD, WT_AN))
    add("02_square_completion", "ridge_weight_an_to_ad", lambda: mut_wt_obj(WT_AD, WT_GD * WT_GD, hq, WT_GN, WT_AD))

    # 03. Mode optimality (5)
    lam3 = Fraction(3)
    add("03_mode_optimality", "gamma_to_1", lambda:
        ((Fraction(1) - Fraction(1)) ** 2 * a_q * a_q * lam3 / ((lam3 + a_q) ** 2)) == Fraction(4, 27))
    add("03_mode_optimality", "numerator_plus_to_minus", lambda:
        ((lam3 - g_q * a_q) / (lam3 + a_q)) == Fraction(7, 9))
    add("03_mode_optimality", "ceiling_4_to_2", lambda:
        ((Fraction(1) - g_q) ** 2 * a_q / 2 - Fraction(1, 6)) == Fraction(0))
    add("03_mode_optimality", "residual_diff_to_sum", lambda:
        ((Fraction(1) - g_q) ** 2 * a_q * (lam3 + a_q) ** 2 / (4 * (lam3 + a_q) ** 2)) == Fraction(1, 54))
    add("03_mode_optimality", "minimum_a_to_a_sq", lambda:
        ((Fraction(1) - g_q) ** 2 * a_q * a_q * lam3 / (lam3 + a_q)) == Fraction(4, 9))

    # 04. Schur complement (5)
    qc_y = quad_int(USWS_C, USWS_Y)
    zby = dot_int(USWS_Z, mat_vec_int(USWS_B, USWS_Y))
    add("04_schur", "d_sq_to_d", lambda: (USWS_D * qc_y + USWS_D * zby) == 128)
    add("04_schur", "double_cross_term", lambda: (USWS_D * USWS_D * qc_y + 2 * USWS_D * zby) == 128)
    add("04_schur", "negate_cross_term", lambda: (USWS_D * USWS_D * qc_y - USWS_D * zby) == 128)
    add("04_schur", "B_to_BT_in_solve", lambda:
        mat_vec_int(USWS_A, USWS_Z) == [-USWS_D * v for v in mat_vec_int(mat_trans_int(USWS_B), USWS_Y)])
    add("04_schur", "det_minus_to_plus", lambda:
        (USWS_SCALAR_A * USWS_SCALAR_C + USWS_SCALAR_B * USWS_SCALAR_B) == 5)

    # 05. GS recurrence (5)
    sa, sb, sc = USWS_SCALAR_A, USWS_SCALAR_B, USWS_SCALAR_C
    add("05_gs_recurrence", "wrong_input_coord", lambda: (Fraction(-sb, sa) * Fraction(2)) == Fraction(3))
    add("05_gs_recurrence", "omit_minus", lambda: (Fraction(sb, sa) * Fraction(6)) == Fraction(3))
    add("05_gs_recurrence", "stale_x", lambda: (Fraction(-sb, sc) * Fraction(2)) == Fraction(1))
    add("05_gs_recurrence", "b_sq_to_b", lambda: Fraction(sb, sa * sc) == Fraction(1, 6))
    add("05_gs_recurrence", "exponent_m_to_m_minus_1", lambda: (Fraction(1, 6) ** 1 * Fraction(6)) == Fraction(1, 6))

    # 06. Decay and damping (5)
    add("06_decay_damping", "energy_rho_sq_to_rho", lambda: (Fraction(1, 6) * Fraction(15)) == Fraction(5, 12))
    add("06_decay_damping", "omit_plus_1_in_m", lambda: (3 * (0 ** (3 * 0)) < (2 ** (3 * 0))))
    add("06_decay_damping", "permit_p_eq_q", lambda: (3 * (1 ** 4) < (1 ** 4)))
    add("06_decay_damping", "shift_only_a", lambda: Fraction(sb * sb, (sa + 1) * sc) == Fraction(1, 12))
    add("06_decay_damping", "strict_at_b_zero", lambda: Fraction(0, sa * sc) > Fraction(0, (sa + 1) * (sc + 1)))

    # 07. MoE density (5)
    add("07_moe", "k_minus_1_to_k", lambda: Fraction(8 * 8, 256 * 255) == Fraction(7, 8160))
    add("07_moe", "E_minus_1_to_E", lambda: Fraction(8 * 7, 256 * 256) == Fraction(7, 8160))
    add("07_moe", "reject_k_eq_E", lambda: (lambda k, e: (2 <= k < e))(8, 8))
    add("07_moe", "reverse_E_monotonicity", lambda: moe_pair_density(8, 129) > moe_pair_density(8, 128))
    add("07_moe", "reverse_k_monotonicity", lambda: moe_pair_density(9, 128) < moe_pair_density(8, 128))

    # 08. Cadence (5)
    add("08_cadence", "T_to_T_sq_linear", lambda: (Fraction(2) * Fraction(2) ** 2 + Fraction(18) / Fraction(2)) == Fraction(13))
    add("08_cadence", "beta_div_T_to_mul", lambda: (Fraction(2) * Fraction(2) + Fraction(18) * Fraction(2)) == Fraction(13))
    add("08_cadence", "am_coeff_4_to_2", lambda: ((26 * 26 - 2 * 2 * 18 * 4) == 100))
    add("08_cadence", "residual_minus_to_plus", lambda: ((2 * 4 + 18) ** 2 == 100))
    add("08_cadence", "excess_den_T_to_Tstar", lambda: (Fraction(2) * (Fraction(2) - Fraction(3)) ** 2 / Fraction(3)) == Fraction(1))

    # 09. Duty objective (5)
    add("09_duty_obj", "drop_c", lambda: (Fraction(3) * Fraction(3, 4) / Fraction(1, 4) + Fraction(4) * Fraction(1, 4)) == Fraction(4))
    add("09_duty_obj", "drop_1_minus_eta", lambda: (Fraction(3) / (Fraction(3) * Fraction(1, 4)) + Fraction(4) * Fraction(1, 4)) == Fraction(4))
    add("09_duty_obj", "kappa_eta_to_div", lambda: (Fraction(3) * Fraction(3, 4) / (Fraction(3) * Fraction(1, 4)) + Fraction(4) / Fraction(1, 4)) == Fraction(4))
    add("09_duty_obj", "negate_const_shift", lambda:
        ((Fraction(3) * Fraction(1, 4) * Fraction(4) - Fraction(3) * Fraction(1, 4)) ** 2 - 4 * 3 * 4 * 3 * Fraction(1, 16)) == Fraction(81, 16))
    add("09_duty_obj", "excess_den_eta_to_etastar", lambda: (Fraction(4) * (Fraction(1, 4) - Fraction(1, 2)) ** 2 / Fraction(1, 2)) == Fraction(1))

    # 10. Duty clamp (5)
    add("10_duty_clamp", "min_to_max", lambda: max(Fraction(1), Fraction(3, 3 * 4)) == Fraction(1, 4))
    add("10_duty_clamp", "invert_ratio_ck_over_u", lambda: min(Fraction(1), Fraction(3 * 4, 15)) == Fraction(1))
    add("10_duty_clamp", "boundary_minus_to_plus", lambda:
        ((Fraction(1) + Fraction(1, 2)) * (Fraction(15) - Fraction(12) * Fraction(1, 2)) / (Fraction(3) * Fraction(1, 2))) == Fraction(3))
    add("10_duty_clamp", "strict_plateau_dec", lambda: min(Fraction(1), Fraction(15, 15)) < min(Fraction(1), Fraction(15, 12)))
    add("10_duty_clamp", "reverse_interior_mono", lambda:
        Fraction(3, 3 * 16) > Fraction(3, 3 * 4))

    # 11. Resolvent (5)
    ref_gap2 = [[-4, -12], [-12, -3]]
    add("11_resolvent", "left_d2_to_d1", lambda:
        mat_sub_int(mat_scale_int(RES2_D1, RES2_R), mat_scale_int(RES2_D1, RES2_S)) == ref_gap2)
    add("11_resolvent", "right_d1_to_d2", lambda:
        mat_sub_int(mat_scale_int(RES2_D2, RES2_R), mat_scale_int(RES2_D2, RES2_S)) == ref_gap2)
    add("11_resolvent", "negate_gap", lambda:
        mat_sub_int(mat_scale_int(RES2_D1, RES2_S), mat_scale_int(RES2_D2, RES2_R)) == ref_gap2)
    add("11_resolvent", "move_off_left", lambda:
        mat_mul_int(mat_mul_int(RES2_HOFF, RES2_R), RES2_S) == ref_gap2)
    add("11_resolvent", "omit_wt_scale", lambda:
        mat_scale_q(Fraction(-1), to_qmat(ref_gap2, RES2_D1 * RES2_D2))
        == mat_scale_q(Fraction(-2, 3), to_qmat(ref_gap2, RES2_D1 * RES2_D2)))

    # 12. Commutator (5)
    u2 = mat_add_int(RES2_HBLK, mat_id_int(2))
    v2 = mat_add_int(u2, RES2_HOFF)
    comm_h2 = comm_int(RES2_HBLK, RES2_HOFF)
    comm_rs2 = comm_int(RES2_R, RES2_S)
    ref_comm_lhs2 = mat_mul_int(mat_mul_int(comm_h2, RES2_R), RES2_S)
    add("12_commutator", "UV_to_VU", lambda: mat_mul_int(mat_mul_int(v2, u2), comm_rs2) == ref_comm_lhs2)
    add("12_commutator", "negate_one_comm", lambda: mat_mul_int(mat_mul_int(u2, v2), comm_int(RES2_S, RES2_R)) == ref_comm_lhs2)
    add("12_commutator", "RS_to_SR", lambda: mat_mul_int(mat_mul_int(comm_h2, RES2_S), RES2_R) == ref_comm_lhs2)
    add("12_commutator", "omit_ridge_from_U", lambda:
        mat_mul_int(mat_mul_int(RES2_HBLK, v2), comm_rs2) == ref_comm_lhs2)
    add("12_commutator", "comm_to_anticomm", lambda:
        mat_mul_int(mat_mul_int(mat_add_int(mat_mul_int(RES2_HBLK, RES2_HOFF), mat_mul_int(RES2_HOFF, RES2_HBLK)), RES2_R), RES2_S)
        == ref_comm_lhs2)

    # 13. Schmitt rule (5)
    def run_mut_schmitt(step_fn: Callable[[bool, int], bool], init: bool, seq: list[int]) -> list[bool]:
        st = init
        out = [st]
        for s in seq:
            st = step_fn(st, s)
            out.append(st)
        return out

    add("13_schmitt_rule", "entry_strict_gt", lambda:
        run_mut_schmitt(lambda st, s: (s > 8) if not st else not (s <= 3), False, [8, 6, 4, 3])
        == [False, True, True, True, False])
    add("13_schmitt_rule", "exit_strict_lt", lambda:
        run_mut_schmitt(lambda st, s: (s >= 8) if not st else not (s < 3), False, [8, 6, 4, 3])
        == [False, True, True, True, False])
    add("13_schmitt_rule", "use_low_for_entry", lambda:
        run_mut_schmitt(lambda st, s: (s >= 3) if not st else not (s <= 3), False, [7, 7, 7, 7])
        == [False, False, False, False, False])
    add("13_schmitt_rule", "use_high_for_exit", lambda:
        run_mut_schmitt(lambda st, s: (s >= 8) if not st else not (s <= 8), False, [8, 7, 8, 7])
        == [False, True, True, True, True])
    add("13_schmitt_rule", "toggle_in_dead_band", lambda:
        run_mut_schmitt(lambda st, s: (True if s >= 8 else (False if s <= 3 else (not st))), False, [8, 7, 8, 7])
        == [False, True, True, True, True])

    # 14. Schmitt dwell (5)
    add("14_dwell", "floor_div", lambda: ((8 - 3) // 2) == 3)
    add("14_dwell", "ceil_plus_one", lambda: (ceil_div_pos(8 - 3, 2) + 1) == 3)
    add("14_dwell", "increase_step", lambda: ceil_div_pos(8 - 3, 2 + 1) == 3)
    add("14_dwell", "unconditional_quot_plus_1", lambda: ((8 - 2) // 2 + 1) == 3)
    aw_rev_seq = [3, 0, 2, 4, 6, 8]
    require(all(aw_rev_seq[j + 1] - aw_rev_seq[j] <= 2 for j in range(len(aw_rev_seq) - 1)), "Awake witness guard failed")
    add("14_dwell", "reverse_awake_inc", lambda:
        all(aw_rev_seq[j] - aw_rev_seq[j + 1] <= 2 for j in range(len(aw_rev_seq) - 1)))

    # 15. Foster leverage (5)
    bt_b = mat_trans_int(BOND_B)
    k_b = diag_mat(BOND_K)
    add("15_foster", "square_K_in_P", lambda:
        mat_trace_int(mat_mul_int(k_b, bond_p)) == BOND_D * 3)
    add("15_foster", "drop_K", lambda:
        mat_trace_int(mat_mul_int(BOND_B, mat_mul_int(BOND_R, bt_b))) == BOND_D * 3)
    b_flip = [row[:] for row in BOND_B]
    b_flip[0][1] = 1
    add("15_foster", "flip_incidence_entry", lambda:
        mat_mul_int(mat_mul_int(mat_trans_int(b_flip), mat_mul_int(k_b, b_flip)), BOND_R) == mat_scale_int(BOND_D, mat_id_int(3)))
    add("15_foster", "r_to_m", lambda: mat_trace_int(bond_p) == BOND_D * 5)
    add("15_foster", "omit_trace_scale", lambda: mat_trace_int(bond_p) == 3)

    # 16. Bond sensitivity (5)
    add("16_bond_sens", "P_sq_eq_P", lambda: mat_mul_int(bond_p, bond_p) == bond_p)
    add("16_bond_sens", "omit_diag_d", lambda:
        sum((bond_p[0][0] if j == 0 else 0) - bond_p[0][j] * bond_p[j][0] for j in range(5)) == 0)
    add("16_bond_sens", "reverse_prod_to_sq", lambda:
        sum((BOND_D * bond_p[0][0] if j == 0 else 0) - bond_p[0][j] * bond_p[0][j] for j in range(5)) == 0)
    add("16_bond_sens", "offdiag_sign", lambda:
        sum((BOND_D * bond_p[0][0] if j == 0 else 0) + bond_p[0][j] * bond_p[j][0] for j in range(5)) == 0)
    add("16_bond_sens", "omit_bridge_conductance", lambda:
        bond_eval([[1]], [1], [[1]], 5)[0] == [[5]])

    # 17. Passive freeze (5)
    add("17_passive", "gn_to_1", lambda: wt_normal_eq_holds(TORP_H, [[3, -1]], [[3, -1]], 3, 2, 1, 3))
    add("17_passive", "gn_to_0", lambda: wt_normal_eq_holds(TORP_H, [[3, -1]], [[3, -1]], 3, 2, 0, 3))
    add("17_passive", "contraction_num_minus_1", lambda: Fraction(2, 3) ** 2 * 8 == 8)
    add("17_passive", "contraction_num_plus_1", lambda: Fraction(4, 3) ** 2 * 8 == 8)
    add("17_passive", "additive_cycle_drift", lambda:
        dot_int([TORP_U[0] + 1, TORP_U[1]], [TORP_U[0] + 1, TORP_U[1]]) == dot_int(TORP_U, TORP_U))

    # 18. Blind shrinkage (5)
    add("18_blind", "reciprocal_shrinkage", lambda: ((Fraction(1) - Fraction(3)) ** 2 * 4) == Fraction(16, 9))
    add("18_blind", "one_minus_g_to_plus", lambda: ((Fraction(1) + g_q) ** 2 * 4) == Fraction(16, 9))
    add("18_blind", "omit_square", lambda: ((Fraction(1) - g_q) * 4) == Fraction(16, 9))
    add("18_blind", "true_curv_to_id", lambda: ((Fraction(1) - g_q) ** 2 * dot_int(TORP_W, TORP_W)) == Fraction(16, 9))
    add("18_blind", "eval_against_zero_curv", lambda: ((Fraction(1) - g_q) ** 2 * 0) == Fraction(16, 9))

    # 19. Active replay (5)
    lam2 = Fraction(2)
    add("19_active", "unsquared_clearance", lambda: ((3 - 1) * 8) == 64)
    add("19_active", "clearance_minus_to_plus", lambda: ((3 * 3 + 1 * 1) * 8) == 64)
    add("19_active", "omit_one_lambda", lambda:
        ((Fraction(1) - g_q) ** 2 * lam2 * (lam2 + 2 * a_q) / ((lam2 + a_q) ** 2)) == Fraction(320, 441))
    add("19_active", "omit_extra_a", lambda:
        ((Fraction(1) - g_q) ** 2 * lam2 * lam2 * (lam2 + a_q) / ((lam2 + a_q) ** 2)) == Fraction(320, 441))
    add("19_active", "den_power_2_to_1", lambda:
        ((Fraction(1) - g_q) ** 2 * lam2 * lam2 * (lam2 + 2 * a_q) / (lam2 + a_q)) == Fraction(320, 441))

    # 20. Barrier guards (5)
    add("20_barrier_guards", "remove_strict_shrinkage", lambda:
        torpor_barrier_holds(TORP_H, TORP_H, TORP_T, TORP_U, a_q, Fraction(1)))
    add("20_barrier_guards", "remove_cov_match", lambda:
        torpor_barrier_holds(TORP_H, [[0, 0], [0, 0]], TORP_T, TORP_U, a_q, g_q))
    add("20_barrier_guards", "permit_zero_drift", lambda:
        torpor_barrier_holds(TORP_H, TORP_H, TORP_T, [0, 0], a_q, g_q))
    add("20_barrier_guards", "permit_zero_tagged_energy", lambda:
        torpor_matrix_blind_pos(TORP_H, [[1, -1], [2, -2]], a_q, g_q))
    add("20_barrier_guards", "permit_zero_eigenvalue", lambda:
        torpor_barrier_holds(TORP_H, TORP_H, [1, -1], TORP_U, a_q, g_q))

    require(len(muts) == 100, f"Expected 100 mutants, got {len(muts)}")
    return muts


def generate_certificate() -> dict[str, Any]:
    wt_var, wt_modes = verify_family4b()
    usws_scalar, usws_block, moe = verify_family5()
    cadence, duty, res2, res4 = verify_family6()
    schmitt, bond = verify_family7()
    torpor = verify_family8()

    mut_results = []
    killed = 0
    for mid, cat, name, is_killed in build_mutants():
        ok = bool(is_killed())
        require(ok, f"Mutant survived: {mid} ({cat}:{name})")
        killed += 1
        mut_results.append({"id": mid, "category": cat, "name": name, "killed": ok})

    return {
        "study": "comparative-sleep-operators",
        "all_pass": True,
        "wt_variational": wt_var,
        "wt_modes": wt_modes,
        "usws_scalar": usws_scalar,
        "usws_block": usws_block,
        "moe_density": moe,
        "cadence": cadence,
        "duty": duty,
        "resolvent2": res2,
        "resolvent4": res4,
        "schmitt": schmitt,
        "bond": bond,
        "torpor": torpor,
        "mutants_killed": killed,
        "mutants_total": len(mut_results),
        "mutations": mut_results,
    }


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Verify comparative sleep operator certificates.")
    parser.add_argument("--out", type=Path, default=None, help="Output JSON file path.")
    args = parser.parse_args(argv)

    cert = generate_certificate()
    payload = json.dumps(cert, separators=(",", ":"), ensure_ascii=True) + "\n"
    if args.out is not None:
        args.out.write_text(payload, encoding="utf-8")
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
