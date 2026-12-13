/*
 * Strict ISO C11 exact verifier and benchmark for comparative sleep operators.
 *
 * Uses checked signed 64-bit integer and reduced exact-fraction arithmetic
 * (no floating-point in certificate verification, no compiler extensions).
 */

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static void require(bool cond, const char *msg) {
    if (!cond) {
        die(msg);
    }
}

/* --------------------------------------------------------------------------
 * Checked 64-bit integer and exact reduced rational arithmetic
 * -------------------------------------------------------------------------- */

static int64_t i64_add(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        die("int64 addition overflow");
    }
    return a + b;
}

static int64_t i64_sub(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        die("int64 subtraction overflow");
    }
    return a - b;
}

static int64_t i64_neg(int64_t a) {
    if (a == INT64_MIN) {
        die("int64 negation overflow");
    }
    return -a;
}

static int64_t i64_mul(int64_t a, int64_t b) {
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) {
                die("int64 multiplication overflow");
            }
        } else if (b < 0) {
            if (b < INT64_MIN / a) {
                die("int64 multiplication overflow");
            }
        }
    } else if (a < 0) {
        if (b > 0) {
            if (a < INT64_MIN / b) {
                die("int64 multiplication overflow");
            }
        } else if (b < 0) {
            if (a < INT64_MAX / b) {
                die("int64 multiplication overflow");
            }
        }
    }
    return a * b;
}

static int64_t i64_pow(int64_t base, int exp) {
    int64_t acc = 1;
    for (int i = 0; i < exp; ++i) {
        acc = i64_mul(acc, base);
    }
    return acc;
}

static int64_t i64_gcd(int64_t a, int64_t b) {
    require(a != INT64_MIN && b != INT64_MIN, "gcd INT64_MIN");
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

typedef struct {
    int64_t num;
    int64_t den;
} Frac;

static Frac f_make(int64_t n, int64_t d) {
    require(d != 0, "zero fraction denominator");
    if (d < 0) {
        n = i64_neg(n);
        d = i64_neg(d);
    }
    if (n == 0) {
        Frac z = {0, 1};
        return z;
    }
    int64_t g = i64_gcd(n, d);
    Frac r = {n / g, d / g};
    return r;
}

static Frac f_int(int64_t n) {
    Frac r = {n, 1};
    return r;
}

static Frac f_add(Frac a, Frac b) {
    int64_t g = i64_gcd(a.den, b.den);
    int64_t da = a.den / g;
    int64_t db = b.den / g;
    int64_t num = i64_add(i64_mul(a.num, db), i64_mul(b.num, da));
    int64_t den = i64_mul(da, b.den);
    return f_make(num, den);
}

static Frac f_sub(Frac a, Frac b) {
    Frac nb = {i64_neg(b.num), b.den};
    return f_add(a, nb);
}

static Frac f_mul(Frac a, Frac b) {
    int64_t g1 = i64_gcd(a.num, b.den);
    int64_t g2 = i64_gcd(b.num, a.den);
    int64_t num = i64_mul(a.num / g1, b.num / g2);
    int64_t den = i64_mul(a.den / g2, b.den / g1);
    return f_make(num, den);
}

static Frac f_div(Frac a, Frac b) {
    require(b.num != 0, "division by zero fraction");
    Frac inv = f_make(b.den, b.num);
    return f_mul(a, inv);
}

static Frac f_sq(Frac a) {
    return f_mul(a, a);
}

static Frac f_pow(Frac a, int e) {
    Frac acc = f_int(1);
    for (int i = 0; i < e; ++i) {
        acc = f_mul(acc, a);
    }
    return acc;
}

static bool f_eq(Frac a, Frac b) {
    return a.num == b.num && a.den == b.den;
}

static int f_cmp(Frac a, Frac b) {
    int64_t g = i64_gcd(a.den, b.den);
    int64_t lhs = i64_mul(a.num, b.den / g);
    int64_t rhs = i64_mul(b.num, a.den / g);
    if (lhs < rhs) return -1;
    if (lhs > rhs) return 1;
    return 0;
}

static Frac f_min(Frac a, Frac b) {
    return f_cmp(a, b) <= 0 ? a : b;
}

static Frac f_max(Frac a, Frac b) {
    return f_cmp(a, b) >= 0 ? a : b;
}

/* --------------------------------------------------------------------------
 * Small bounded matrix helpers (up to 5x5)
 * -------------------------------------------------------------------------- */

#define MAXN 5

typedef struct {
    int r;
    int c;
    int64_t v[MAXN][MAXN];
} IMat;

typedef struct {
    int r;
    int c;
    Frac v[MAXN][MAXN];
} QMat;

static IMat imat_zero(int r, int c) {
    IMat m;
    m.r = r;
    m.c = c;
    memset(m.v, 0, sizeof(m.v));
    return m;
}

static IMat imat_id(int n) {
    IMat m = imat_zero(n, n);
    for (int i = 0; i < n; ++i) m.v[i][i] = 1;
    return m;
}

static IMat imat_diag(const int64_t *d, int n) {
    IMat m = imat_zero(n, n);
    for (int i = 0; i < n; ++i) m.v[i][i] = d[i];
    return m;
}

static IMat imat_add(IMat a, IMat b) {
    require(a.r == b.r && a.c == b.c, "imat_add dim");
    IMat out = imat_zero(a.r, a.c);
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            out.v[i][j] = i64_add(a.v[i][j], b.v[i][j]);
    return out;
}

static IMat imat_sub(IMat a, IMat b) {
    require(a.r == b.r && a.c == b.c, "imat_sub dim");
    IMat out = imat_zero(a.r, a.c);
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            out.v[i][j] = i64_sub(a.v[i][j], b.v[i][j]);
    return out;
}

static IMat imat_scale(int64_t s, IMat a) {
    IMat out = imat_zero(a.r, a.c);
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            out.v[i][j] = i64_mul(s, a.v[i][j]);
    return out;
}

static IMat imat_trans(IMat a) {
    IMat out = imat_zero(a.c, a.r);
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            out.v[j][i] = a.v[i][j];
    return out;
}

static IMat imat_mul(IMat a, IMat b) {
    require(a.c == b.r, "imat_mul dim");
    IMat out = imat_zero(a.r, b.c);
    for (int i = 0; i < a.r; ++i) {
        for (int j = 0; j < b.c; ++j) {
            int64_t acc = 0;
            for (int k = 0; k < a.c; ++k) {
                acc = i64_add(acc, i64_mul(a.v[i][k], b.v[k][j]));
            }
            out.v[i][j] = acc;
        }
    }
    return out;
}

static bool imat_eq(IMat a, IMat b) {
    if (a.r != b.r || a.c != b.c) return false;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            if (a.v[i][j] != b.v[i][j]) return false;
    return true;
}

static int64_t imat_trace(IMat a) {
    require(a.r == a.c, "imat_trace dim");
    int64_t s = 0;
    for (int i = 0; i < a.r; ++i) s = i64_add(s, a.v[i][i]);
    return s;
}

static IMat imat_comm(IMat a, IMat b) {
    return imat_sub(imat_mul(a, b), imat_mul(b, a));
}

static int64_t idot(const int64_t *u, const int64_t *v, int n) {
    int64_t s = 0;
    for (int i = 0; i < n; ++i) s = i64_add(s, i64_mul(u[i], v[i]));
    return s;
}

static void imat_vec(IMat a, const int64_t *v, int64_t *out) {
    for (int i = 0; i < a.r; ++i) {
        int64_t s = 0;
        for (int j = 0; j < a.c; ++j) s = i64_add(s, i64_mul(a.v[i][j], v[j]));
        out[i] = s;
    }
}

static int64_t iquad(IMat h, const int64_t *v) {
    int64_t hv[MAXN];
    imat_vec(h, v, hv);
    return idot(v, hv, h.r);
}

static int64_t imat_trace_quad(IMat h, IMat x) {
    int64_t s = 0;
    for (int i = 0; i < x.r; ++i) {
        s = i64_add(s, iquad(h, x.v[i]));
    }
    return s;
}

static int64_t ifrob_sq(IMat x) {
    int64_t s = 0;
    for (int i = 0; i < x.r; ++i)
        for (int j = 0; j < x.c; ++j)
            s = i64_add(s, i64_mul(x.v[i][j], x.v[i][j]));
    return s;
}

static QMat qmat_from_imat(IMat a, int64_t den) {
    QMat q;
    q.r = a.r;
    q.c = a.c;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            q.v[i][j] = f_make(a.v[i][j], den);
    return q;
}

static QMat qmat_add(QMat a, QMat b) {
    QMat q;
    q.r = a.r;
    q.c = a.c;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            q.v[i][j] = f_add(a.v[i][j], b.v[i][j]);
    return q;
}

static QMat qmat_sub(QMat a, QMat b) {
    QMat q;
    q.r = a.r;
    q.c = a.c;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            q.v[i][j] = f_sub(a.v[i][j], b.v[i][j]);
    return q;
}

static QMat qmat_scale(Frac s, QMat a) {
    QMat q;
    q.r = a.r;
    q.c = a.c;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            q.v[i][j] = f_mul(s, a.v[i][j]);
    return q;
}

static QMat qmat_mul(QMat a, QMat b) {
    QMat q;
    q.r = a.r;
    q.c = b.c;
    for (int i = 0; i < a.r; ++i) {
        for (int j = 0; j < b.c; ++j) {
            Frac s = f_int(0);
            for (int k = 0; k < a.c; ++k) {
                s = f_add(s, f_mul(a.v[i][k], b.v[k][j]));
            }
            q.v[i][j] = s;
        }
    }
    return q;
}

static bool qmat_eq(QMat a, QMat b) {
    if (a.r != b.r || a.c != b.c) return false;
    for (int i = 0; i < a.r; ++i)
        for (int j = 0; j < a.c; ++j)
            if (!f_eq(a.v[i][j], b.v[i][j])) return false;
    return true;
}

static Frac qquad(QMat h, const Frac *v, int n) {
    Frac s = f_int(0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            s = f_add(s, f_mul(v[i], f_mul(h.v[i][j], v[j])));
    return s;
}

static Frac qmat_trace_quad(QMat h, QMat x) {
    Frac s = f_int(0);
    for (int i = 0; i < x.r; ++i) s = f_add(s, qquad(h, x.v[i], x.c));
    return s;
}

static Frac qfrob_sq(QMat x) {
    Frac s = f_int(0);
    for (int i = 0; i < x.r; ++i)
        for (int j = 0; j < x.c; ++j)
            s = f_add(s, f_sq(x.v[i][j]));
    return s;
}

/* --------------------------------------------------------------------------
 * Canonical witness data
 * -------------------------------------------------------------------------- */

static IMat make_2x2(int64_t a, int64_t b, int64_t c, int64_t d) {
    IMat m = imat_zero(2, 2);
    m.v[0][0] = a; m.v[0][1] = b;
    m.v[1][0] = c; m.v[1][1] = d;
    return m;
}

static IMat make_wt_h(void) { return make_2x2(2, 1, 1, 2); }
static IMat make_wt_w(void) { return make_2x2(2, 1, -1, 4); }
static IMat make_wt_ws_num(void) { return make_2x2(22, 13, -5, 40); }
static IMat make_wt_d(void) { return make_2x2(1, -1, 0, 1); }

static IMat make_usws_a(void) { return make_2x2(3, 1, 1, 3); }
static IMat make_usws_b(void) { return make_2x2(1, 1, -1, 1); }
static IMat make_usws_c(void) { return make_2x2(3, 0, 0, 2); }
static IMat make_usws_ainv(void) { return make_2x2(3, -1, -1, 3); }

static IMat make_res2_hblk(void) { return make_2x2(2, 0, 0, 3); }
static IMat make_res2_hoff(void) { return make_2x2(0, -1, -1, 0); }
static IMat make_res2_r(void) { return make_2x2(4, 0, 0, 3); }
static IMat make_res2_s(void) { return make_2x2(4, 1, 1, 3); }

static IMat make_res4_hblk(void) {
    IMat m = imat_zero(4, 4);
    m.v[0][0] = 3; m.v[0][1] = 1;
    m.v[1][0] = 1; m.v[1][1] = 3;
    m.v[2][2] = 3;
    m.v[3][3] = 2;
    return m;
}

static IMat make_res4_hoff(void) {
    IMat m = imat_zero(4, 4);
    m.v[0][2] = 1;  m.v[0][3] = 1;
    m.v[1][2] = -1; m.v[1][3] = 1;
    m.v[2][0] = 1;  m.v[2][1] = -1;
    m.v[3][0] = 1;  m.v[3][1] = 1;
    return m;
}

static IMat make_res4_r(void) {
    IMat m = imat_zero(4, 4);
    m.v[0][0] = 16; m.v[0][1] = -4;
    m.v[1][0] = -4; m.v[1][1] = 16;
    m.v[2][2] = 15;
    m.v[3][3] = 20;
    return m;
}

static IMat make_res4_s(void) {
    IMat m = imat_zero(4, 4);
    const int64_t rows[4][4] = {
        {41, -11, -13, -10},
        {-11, 41, 13, -10},
        {-13, 13, 39, 0},
        {-10, -10, 0, 50},
    };
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            m.v[i][j] = rows[i][j];
    return m;
}

static IMat make_bond_b(void) {
    IMat m = imat_zero(5, 3);
    const int64_t rows[5][3] = {
        {1, -1, 0},
        {0, 1, -1},
        {0, 0, 1},
        {-1, 0, 0},
        {1, 0, -1},
    };
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 3; ++j)
            m.v[i][j] = rows[i][j];
    return m;
}

static IMat make_bond_r(void) {
    IMat m = imat_zero(3, 3);
    const int64_t rows[3][3] = {
        {31, 28, 26},
        {28, 48, 32},
        {26, 32, 36},
    };
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            m.v[i][j] = rows[i][j];
    return m;
}

static IMat make_torp_h(void) { return make_2x2(1, 1, 1, 1); }

/* --------------------------------------------------------------------------
 * Operator evaluators
 * -------------------------------------------------------------------------- */

static bool wt_normal_eq_holds(
    IMat h, IMat w_scaled, IMat ws_scaled,
    int64_t an, int64_t ad, int64_t gn, int64_t gd) {
    IMat eye = imat_id(h.r);
    IMat lhs = imat_mul(
        imat_scale(gd, ws_scaled),
        imat_add(imat_scale(ad, h), imat_scale(an, eye)));
    IMat rhs = imat_mul(
        w_scaled,
        imat_add(imat_scale(i64_mul(ad, gd), h), imat_scale(i64_mul(an, gn), eye)));
    return imat_eq(lhs, rhs);
}

static Frac wt_cleared_obj_q(
    QMat h, QMat w, QMat x,
    int64_t an, int64_t ad, int64_t gn, int64_t gd) {
    QMat dw = qmat_sub(x, w);
    QMat dg = qmat_sub(qmat_scale(f_int(gd), x), qmat_scale(f_int(gn), w));
    Frac t1 = f_mul(f_int(i64_mul(ad, i64_mul(gd, gd))), qmat_trace_quad(h, dw));
    Frac t2 = f_mul(f_int(an), qfrob_sq(dg));
    return f_add(t1, t2);
}

static Frac usws_scalar_quad(int64_t a, int64_t b, int64_t c, Frac x, Frac y) {
    Frac t1 = f_mul(f_int(a), f_sq(x));
    Frac t2 = f_mul(f_int(i64_mul(2, b)), f_mul(x, y));
    Frac t3 = f_mul(f_int(c), f_sq(y));
    return f_add(f_add(t1, t2), t3);
}

static Frac moe_pair_density(int64_t k, int64_t e) {
    require(2 <= k && k <= e, "MoE range");
    return f_make(i64_mul(k, k - 1), i64_mul(e, e - 1));
}

static Frac cadence_obj(Frac alpha, Frac beta, Frac t) {
    return f_add(f_mul(alpha, t), f_div(beta, t));
}

static Frac duty_obj(Frac u, Frac c, Frac kappa, Frac eta) {
    Frac num = f_mul(u, f_sub(f_int(1), eta));
    Frac den = f_mul(c, eta);
    return f_add(f_div(num, den), f_mul(kappa, eta));
}

static int64_t ceil_div_pos(int64_t gap, int64_t step) {
    require(gap > 0 && step > 0, "ceil_div_pos domain");
    return i64_add(gap, step - 1) / step;
}

static bool schmitt_step(int64_t low, int64_t high, bool asleep, int64_t s) {
    if (!asleep) return s >= high;
    return !(s <= low);
}

static void schmitt_run(
    int64_t low, int64_t high, bool init_asleep,
    const int64_t *seq, int len,
    bool *states, int *out_trigs, int *out_flips) {
    bool st = init_asleep;
    int trigs = 0;
    int flips = 0;
    states[0] = st;
    for (int i = 0; i < len; ++i) {
        bool nxt = schmitt_step(low, high, st, seq[i]);
        if (!st && nxt) ++trigs;
        if (nxt != st) ++flips;
        st = nxt;
        states[i + 1] = st;
    }
    *out_trigs = trigs;
    *out_flips = flips;
}

static int single_run_flips(int64_t theta, bool init_asleep, const int64_t *seq, int len) {
    bool st = init_asleep;
    int flips = 0;
    for (int i = 0; i < len; ++i) {
        bool nxt = seq[i] >= theta;
        if (nxt != st) ++flips;
        st = nxt;
    }
    return flips;
}

static void bond_eval(IMat b, const int64_t *k_vec, IMat r, int64_t d, IMat *l_out, IMat *p_out, IMat *s_out) {
    int m = b.r;
    IMat bt = imat_trans(b);
    IMat km = imat_diag(k_vec, m);
    *l_out = imat_mul(bt, imat_mul(km, b));
    *p_out = imat_mul(imat_mul(km, b), imat_mul(r, bt));
    IMat sens = imat_zero(m, m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            int64_t diag = (i == j) ? i64_mul(d, p_out->v[i][i]) : 0;
            sens.v[i][j] = i64_sub(diag, i64_mul(p_out->v[i][j], p_out->v[j][i]));
        }
    }
    *s_out = sens;
}

/* --------------------------------------------------------------------------
 * Certificate structures
 * -------------------------------------------------------------------------- */

typedef struct {
    Frac lam;
    Frac f;
    Frac dist;
    Frac ceiling;
    Frac residual;
    Frac l_min;
    bool eq_at_a;
} WtModeCert;

typedef struct {
    bool inv_ok;
    bool res_ok;
    bool comm_ok;
    bool wt_ok;
    IMat gap;
    IMat comm_h;
    IMat comm_rs;
} ResCert;

typedef struct {
    const char *id;
    const char *cat;
    const char *name;
    bool killed;
} MutResult;

typedef struct {
    /* 4b */
    bool wt_normal_ok;
    int64_t wt_qhd;
    int64_t wt_frob_d;
    Frac wt_lw, wt_lws, wt_lwp, wt_ex_diff, wt_ex_quad;
    bool wt_strict_ok;
    WtModeCert wt_modes[3];
    /* 5 scalar */
    int64_t us_det;
    Frac us_schur, us_rho, us_rho_d, us_damp_gap;
    Frac us_cyc[3][3];
    bool us_drop01, us_drop12, us_rat12, us_rat01_diff;
    int64_t us_dk, us_dm;
    Frac us_rho_m;
    bool us_decay_ok;
    /* 5 block */
    QMat ub_schur, ub_j;
    Frac ub_e1, ub_e2, ub_sr;
    bool ub_az_ok;
    int64_t ub_bq;
    bool ub_schur_ok;
    /* 5 moe */
    Frac moe_8_256, moe_8_128, moe_2_2, moe_8_8, moe_dk, moe_de;
    bool moe_lt86, moe_lt345, moe_mono;
    /* 6a cadence */
    int64_t cad_alpha, cad_beta, cad_res_cleared;
    Frac cad_ts, cad_tt, cad_js, cad_jt, cad_ex, cad_exf;
    bool cad_strict;
    /* 6b duty */
    Frac du_int_es, du_int_et, du_int_js, du_int_jt, du_int_ex, du_int_sqf;
    Frac du_eq_js, du_eq_jt, du_eq_ex;
    Frac du_sat_js, du_sat_jt, du_sat_ex;
    bool du_int_mono, du_plat_ok;
    /* 6c resolvents */
    ResCert r2;
    bool r2_comm_ctrl;
    ResCert r4;
    /* 7a schmitt */
    int64_t sc_l, sc_h, sc_d, sc_k, sc_exk;
    int sc_zw_trigs, sc_zw_flips;
    int sc_s_osc_flips, sc_h_osc_flips;
    /* 7b bond */
    bool bd_inv, bd_idem, bd_rows0, bd_symm, bd_off, bd_en;
    int64_t bd_fnum[5], bd_fden;
    Frac bd_fsum;
    int64_t bd_srow0[5];
    Frac bd_bridge_f;
    int64_t bd_bridge_s;
    /* 8 torpor */
    int64_t tp_qt, tp_nu, tp_ndc, tp_me;
    Frac tp_pd, tp_pnd, tp_bd, tp_ad, tp_dg, tp_ug, tp_at, tp_nd, tp_mbd, tp_mad;
    bool tp_ok;
    /* mutations */
    int mutants_killed;
    int mutants_total;
    MutResult muts[100];
} FullCert;

static void solve_wt_2d_q(IMat h, const int64_t v[2], Frac a, Frac gamma, Frac out[2]) {
    Frac m00 = f_add(f_int(h.v[0][0]), a);
    Frac m01 = f_int(h.v[0][1]);
    Frac m10 = f_int(h.v[1][0]);
    Frac m11 = f_add(f_int(h.v[1][1]), a);
    Frac det = f_sub(f_mul(m00, m11), f_mul(m01, m10));
    require(det.num != 0, "Singular 2x2 WT system");
    Frac ga = f_mul(gamma, a);
    Frac r0 = f_add(f_mul(f_add(f_int(h.v[0][0]), ga), f_int(v[0])), f_mul(f_int(h.v[0][1]), f_int(v[1])));
    Frac r1 = f_add(f_mul(f_int(h.v[1][0]), f_int(v[0])), f_mul(f_add(f_int(h.v[1][1]), ga), f_int(v[1])));
    out[0] = f_div(f_sub(f_mul(m11, r0), f_mul(m01, r1)), det);
    out[1] = f_div(f_sub(f_mul(m00, r1), f_mul(m10, r0)), det);
    require(f_eq(f_add(f_mul(m00, out[0]), f_mul(m01, out[1])), r0)
        && f_eq(f_add(f_mul(m10, out[0]), f_mul(m11, out[1])), r1), "2x2 WT solve residual");
}

static bool torpor_barrier_holds(IMat h_true, IMat h_probed, const int64_t t[2], const int64_t u[2], Frac a, Frac gamma) {
    QMat hq = qmat_from_imat(h_true, 1);
    IMat h0 = imat_zero(2, 2);
    Frac u_pass[2], t_blind[2], u_act[2], t_act[2], dt[2];
    solve_wt_2d_q(h_probed, u, a, f_int(1), u_pass);
    solve_wt_2d_q(h0, t, a, gamma, t_blind);
    solve_wt_2d_q(h_probed, u, a, gamma, u_act);
    solve_wt_2d_q(h_probed, t, a, gamma, t_act);
    Frac u_norm = f_int(idot(u, u, 2));
    Frac pass_clear = f_sub(u_norm, f_add(f_sq(u_pass[0]), f_sq(u_pass[1])));
    Frac act_clear = f_sub(u_norm, f_add(f_sq(u_act[0]), f_sq(u_act[1])));
    dt[0] = f_sub(t_blind[0], f_int(t[0]));
    dt[1] = f_sub(t_blind[1], f_int(t[1]));
    Frac blind_dist = qquad(hq, dt, 2);
    dt[0] = f_sub(t_act[0], f_int(t[0]));
    dt[1] = f_sub(t_act[1], f_int(t[1]));
    Frac act_dist = qquad(hq, dt, 2);
    return f_eq(pass_clear, f_int(0))
        && f_cmp(blind_dist, f_int(0)) > 0
        && f_cmp(act_clear, f_int(0)) > 0
        && f_cmp(act_dist, blind_dist) < 0;
}

static bool torpor_matrix_blind_pos(IMat h_true, IMat w_mat, Frac a, Frac gamma) {
    QMat hq = qmat_from_imat(h_true, 1);
    IMat h0 = imat_zero(2, 2);
    Frac total = f_int(0);
    for (int i = 0; i < w_mat.r; ++i) {
        Frac wb[2], dw[2];
        solve_wt_2d_q(h0, w_mat.v[i], a, gamma, wb);
        dw[0] = f_sub(wb[0], f_int(w_mat.v[i][0]));
        dw[1] = f_sub(wb[1], f_int(w_mat.v[i][1]));
        total = f_add(total, qquad(hq, dw, 2));
    }
    return f_cmp(total, f_int(0)) > 0;
}

static ResCert eval_resolvent(IMat hblk, IMat hoff, IMat r, int64_t d1, IMat s, int64_t d2, int64_t a, Frac gamma) {
    int n = hblk.r;
    IMat eye = imat_id(n);
    IMat u = imat_add(hblk, imat_scale(a, eye));
    IMat v = imat_add(u, hoff);
    ResCert rc;
    rc.inv_ok = imat_eq(imat_mul(u, r), imat_scale(d1, eye))
        && imat_eq(imat_mul(r, u), imat_scale(d1, eye))
        && imat_eq(imat_mul(v, s), imat_scale(d2, eye))
        && imat_eq(imat_mul(s, v), imat_scale(d2, eye));
    IMat glhs = imat_sub(imat_scale(d2, r), imat_scale(d1, s));
    IMat grhs = imat_mul(imat_mul(r, hoff), s);
    rc.res_ok = imat_eq(glhs, grhs);
    rc.gap = glhs;
    rc.comm_h = imat_comm(hblk, hoff);
    rc.comm_rs = imat_comm(r, s);
    IMat clhs = imat_mul(imat_mul(rc.comm_h, r), s);
    IMat crhs = imat_mul(imat_mul(u, v), rc.comm_rs);
    rc.comm_ok = imat_eq(clhs, crhs);

    QMat rq = qmat_from_imat(r, d1);
    QMat sq = qmat_from_imat(s, d2);
    QMat iq = qmat_from_imat(eye, 1);
    Frac cwt = f_mul(f_sub(f_int(1), gamma), f_int(a));
    QMat fblk = qmat_sub(iq, qmat_scale(cwt, rq));
    QMat ftot = qmat_sub(iq, qmat_scale(cwt, sq));
    QMat wtdiff = qmat_sub(fblk, ftot);
    QMat wtrhs = qmat_scale(f_make(i64_neg(cwt.num), cwt.den), qmat_from_imat(grhs, i64_mul(d1, d2)));
    rc.wt_ok = qmat_eq(wtdiff, wtrhs);
    return rc;
}

static WtModeCert eval_wt_mode(Frac lam, Frac a, Frac gamma) {
    WtModeCert mc;
    mc.lam = lam;
    Frac one = f_int(1);
    mc.f = f_div(f_add(lam, f_mul(gamma, a)), f_add(lam, a));
    mc.dist = f_mul(lam, f_sq(f_sub(one, mc.f)));
    Frac omg2 = f_sq(f_sub(one, gamma));
    Frac dist_c = f_div(f_mul(omg2, f_mul(f_sq(a), lam)), f_sq(f_add(lam, a)));
    require(f_eq(mc.dist, dist_c), "WT mode dist identity");
    mc.ceiling = f_div(f_mul(omg2, a), f_int(4));
    mc.residual = f_sub(mc.ceiling, mc.dist);
    Frac res_c = f_div(f_mul(omg2, f_mul(a, f_sq(f_sub(lam, a)))), f_mul(f_int(4), f_sq(f_add(lam, a))));
    require(f_eq(mc.residual, res_c) && f_cmp(mc.residual, f_int(0)) >= 0, "WT mode ceiling");
    mc.l_min = f_add(mc.dist, f_mul(a, f_sq(f_sub(mc.f, gamma))));
    Frac lmin_c = f_div(f_mul(omg2, f_mul(a, lam)), f_add(lam, a));
    require(f_eq(mc.l_min, lmin_c), "WT mode l_min identity");
    mc.eq_at_a = (mc.residual.num == 0 && f_eq(lam, a));
    return mc;
}

/* --------------------------------------------------------------------------
 * 100 single-site mutations
 * -------------------------------------------------------------------------- */

static bool mut_wt_obj_check(
    int64_t ad, int64_t gd_q, QMat h_mat, int64_t gn, int64_t an,
    QMat wq, QMat wsq, QMat w_pert) {
    QMat dw_p = qmat_sub(w_pert, wq);
    QMat dg_p = qmat_sub(qmat_scale(f_int(3), w_pert), qmat_scale(f_int(gn), wq));
    Frac lp = f_add(f_mul(f_int(i64_mul(ad, gd_q)), qmat_trace_quad(h_mat, dw_p)), f_mul(f_int(an), qfrob_sq(dg_p)));

    QMat dw_s = qmat_sub(wsq, wq);
    QMat dg_s = qmat_sub(qmat_scale(f_int(3), wsq), qmat_scale(f_int(gn), wq));
    Frac ls = f_add(f_mul(f_int(i64_mul(ad, gd_q)), qmat_trace_quad(h_mat, dw_s)), f_mul(f_int(an), qfrob_sq(dg_s)));
    return f_eq(f_sub(lp, ls), f_int(153));
}

static void run_all_mutants(FullCert *cert) {
    IMat wt_h = make_wt_h();
    IMat wt_w = make_wt_w();
    IMat wt_ws = make_wt_ws_num();
    IMat wt_d = make_wt_d();
    IMat wt_w15 = imat_scale(15, wt_w);
    IMat eye2 = imat_id(2);
    QMat hq = qmat_from_imat(wt_h, 1);
    QMat wq = qmat_from_imat(wt_w, 1);
    QMat wsq = qmat_from_imat(wt_ws, 15);
    QMat w_pert = qmat_add(wsq, qmat_from_imat(wt_d, 1));
    Frac a_q = f_make(3, 2);
    Frac g_q = f_make(1, 3);
    Frac lam3 = f_int(3);
    Frac lam2 = f_int(2);

    IMat ub_a = make_usws_a();
    IMat ub_b = make_usws_b();
    IMat ub_c = make_usws_c();
    const int64_t ub_y[2] = {1, -2};
    const int64_t ub_z[2] = {0, 4};
    int64_t qcy = iquad(ub_c, ub_y);
    int64_t by[2];
    imat_vec(ub_b, ub_y, by);
    int64_t zby = idot(ub_z, by, 2);

    IMat r2_hblk = make_res2_hblk();
    IMat r2_hoff = make_res2_hoff();
    IMat r2_r = make_res2_r();
    IMat r2_s = make_res2_s();
    IMat r2_gap = make_2x2(-4, -12, -12, -3);
    IMat r2_u = imat_add(r2_hblk, eye2);
    IMat r2_v = imat_add(r2_u, r2_hoff);
    IMat r2_ch = imat_comm(r2_hblk, r2_hoff);
    IMat r2_crs = imat_comm(r2_r, r2_s);
    IMat r2_clhs = imat_mul(imat_mul(r2_ch, r2_r), r2_s);

    IMat bd_b = make_bond_b();
    IMat bd_r = make_bond_r();
    const int64_t bd_k[5] = {2, 3, 1, 2, 4};
    IMat bd_l, bd_p, bd_s;
    bond_eval(bd_b, bd_k, bd_r, 88, &bd_l, &bd_p, &bd_s);

    IMat tp_h = make_torp_h();
    IMat tp_w1 = imat_zero(1, 2); tp_w1.v[0][0] = 3; tp_w1.v[0][1] = -1;
    const int64_t tp_w_vec[2] = {3, -1};
    const int64_t tp_u_vec[2] = {2, -2};

    static const char *IDS[100] = {
        "M001","M002","M003","M004","M005","M006","M007","M008","M009","M010",
        "M011","M012","M013","M014","M015","M016","M017","M018","M019","M020",
        "M021","M022","M023","M024","M025","M026","M027","M028","M029","M030",
        "M031","M032","M033","M034","M035","M036","M037","M038","M039","M040",
        "M041","M042","M043","M044","M045","M046","M047","M048","M049","M050",
        "M051","M052","M053","M054","M055","M056","M057","M058","M059","M060",
        "M061","M062","M063","M064","M065","M066","M067","M068","M069","M070",
        "M071","M072","M073","M074","M075","M076","M077","M078","M079","M080",
        "M081","M082","M083","M084","M085","M086","M087","M088","M089","M090",
        "M091","M092","M093","M094","M095","M096","M097","M098","M099","M100"
    };

    int idx = 0;
    #define RECORD(cat_s, name_s, survives_expr) do { \
        bool _surv = (survives_expr); \
        bool _killed = !_surv; \
        require(_killed, "Mutant survived: " cat_s ":" name_s); \
        cert->muts[idx].id = IDS[idx]; \
        cert->muts[idx].cat = (cat_s); \
        cert->muts[idx].name = (name_s); \
        cert->muts[idx].killed = _killed; \
        ++idx; \
    } while (0)

    /* 01. WT normal equation */
    {
        IMat rhs_ref = imat_mul(wt_w15, imat_add(imat_scale(6, wt_h), imat_scale(3, eye2)));
        IMat lhs_m1 = imat_mul(wt_ws, imat_add(imat_scale(2, wt_h), imat_scale(3, eye2)));
        RECORD("01_wt_normal", "drop_outer_gd", imat_eq(lhs_m1, rhs_ref));
        RECORD("01_wt_normal", "ad_to_an", wt_normal_eq_holds(wt_h, wt_w15, wt_ws, 3, 3, 1, 3));
        RECORD("01_wt_normal", "diagonalize_H", wt_normal_eq_holds(make_2x2(2, 0, 0, 2), wt_w15, wt_ws, 3, 2, 1, 3));
        RECORD("01_wt_normal", "rhs_gn_to_gd", wt_normal_eq_holds(wt_h, wt_w15, wt_ws, 3, 2, 3, 3));
        IMat lhs_ref = imat_mul(imat_scale(3, wt_ws), imat_add(imat_scale(2, wt_h), imat_scale(3, eye2)));
        IMat rhs_rev = imat_mul(imat_add(imat_scale(6, wt_h), imat_scale(3, eye2)), wt_w15);
        RECORD("01_wt_normal", "reverse_rhs_product", imat_eq(lhs_ref, rhs_rev));
    }

    /* 02. Square completion */
    RECORD("02_square_completion", "drop_ad", mut_wt_obj_check(1, 9, hq, 1, 3, wq, wsq, w_pert));
    RECORD("02_square_completion", "drop_one_gd", mut_wt_obj_check(2, 3, hq, 1, 3, wq, wsq, w_pert));
    RECORD("02_square_completion", "H_to_I", mut_wt_obj_check(2, 9, qmat_from_imat(eye2, 1), 1, 3, wq, wsq, w_pert));
    RECORD("02_square_completion", "ridge_target_gn_to_gd", mut_wt_obj_check(2, 9, hq, 3, 3, wq, wsq, w_pert));
    RECORD("02_square_completion", "ridge_weight_an_to_ad", mut_wt_obj_check(2, 9, hq, 1, 2, wq, wsq, w_pert));

    /* 03. Mode optimality */
    {
        Frac omg2 = f_sq(f_sub(f_int(1), g_q));
        RECORD("03_mode_optimality", "gamma_to_1",
            f_eq(f_div(f_mul(f_sq(f_sub(f_int(1), f_int(1))), f_mul(f_sq(a_q), lam3)), f_sq(f_add(lam3, a_q))), f_make(4, 27)));
        RECORD("03_mode_optimality", "numerator_plus_to_minus",
            f_eq(f_div(f_sub(lam3, f_mul(g_q, a_q)), f_add(lam3, a_q)), f_make(7, 9)));
        RECORD("03_mode_optimality", "ceiling_4_to_2",
            f_eq(f_sub(f_div(f_mul(omg2, a_q), f_int(2)), f_make(1, 6)), f_int(0)));
        RECORD("03_mode_optimality", "residual_diff_to_sum",
            f_eq(f_div(f_mul(omg2, f_mul(a_q, f_sq(f_add(lam3, a_q)))), f_mul(f_int(4), f_sq(f_add(lam3, a_q)))), f_make(1, 54)));
        RECORD("03_mode_optimality", "minimum_a_to_a_sq",
            f_eq(f_div(f_mul(omg2, f_mul(f_sq(a_q), lam3)), f_add(lam3, a_q)), f_make(4, 9)));
    }

    /* 04. Schur */
    {
        int64_t az[2], bty[2];
        imat_vec(ub_a, ub_z, az);
        imat_vec(imat_trans(ub_b), ub_y, bty);
        RECORD("04_schur", "d_sq_to_d", i64_add(i64_mul(4, qcy), i64_mul(4, zby)) == 128);
        RECORD("04_schur", "double_cross_term", i64_add(i64_mul(16, qcy), i64_mul(8, zby)) == 128);
        RECORD("04_schur", "negate_cross_term", i64_sub(i64_mul(16, qcy), i64_mul(4, zby)) == 128);
        RECORD("04_schur", "B_to_BT_in_solve", az[0] == -4 * bty[0] && az[1] == -4 * bty[1]);
        RECORD("04_schur", "det_minus_to_plus", i64_add(i64_mul(2, 3), i64_mul(-1, -1)) == 5);
    }

    /* 05. GS recurrence */
    {
        const int64_t sa = 2, sb = -1, sc = 3;
        RECORD("05_gs_recurrence", "wrong_input_coord", f_eq(f_mul(f_make(-sb, sa), f_int(2)), f_int(3)));
        RECORD("05_gs_recurrence", "omit_minus", f_eq(f_mul(f_make(sb, sa), f_int(6)), f_int(3)));
        RECORD("05_gs_recurrence", "stale_x", f_eq(f_mul(f_make(-sb, sc), f_int(2)), f_int(1)));
        RECORD("05_gs_recurrence", "b_sq_to_b", f_eq(f_make(sb, i64_mul(sa, sc)), f_make(i64_mul(sb, sb), i64_mul(sa, sc))));
        RECORD("05_gs_recurrence", "exponent_m_to_m_minus_1", f_eq(f_mul(f_make(i64_mul(sb, sb), i64_mul(sa, sc)), f_int(6)), f_make(1, 6)));

        /* 06. Decay and damping */
        RECORD("06_decay_damping", "energy_rho_sq_to_rho", f_eq(f_mul(f_make(i64_mul(sb, sb), i64_mul(sa, sc)), f_int(15)), f_make(5, 12)));
        RECORD("06_decay_damping", "omit_plus_1_in_m", i64_mul(3, i64_pow(0, 0)) < i64_pow(2, 0));
        RECORD("06_decay_damping", "permit_p_eq_q", i64_mul(3, i64_pow(1, 4)) < i64_pow(1, 4));
        RECORD("06_decay_damping", "shift_only_a", f_eq(f_make(i64_mul(sb, sb), i64_mul(sa + 1, sc)), f_make(i64_mul(sb, sb), i64_mul(sa + 1, sc + 1))));
        RECORD("06_decay_damping", "strict_at_b_zero", f_cmp(f_make(0, i64_mul(sa, sc)), f_make(0, i64_mul(sa + 1, sc + 1))) > 0);
    }

    /* 07. MoE density */
    RECORD("07_moe", "k_minus_1_to_k", f_eq(f_make(INT64_C(64), INT64_C(256) * INT64_C(255)), f_make(7, 8160)));
    RECORD("07_moe", "E_minus_1_to_E", f_eq(f_make(INT64_C(56), INT64_C(256) * INT64_C(256)), f_make(7, 8160)));
    {
        int64_t k = 8, e = 8;
        RECORD("07_moe", "reject_k_eq_E", (2 <= k && k < e));
    }
    RECORD("07_moe", "reverse_E_monotonicity", f_cmp(moe_pair_density(8, 129), moe_pair_density(8, 128)) > 0);
    RECORD("07_moe", "reverse_k_monotonicity", f_cmp(moe_pair_density(9, 128), moe_pair_density(8, 128)) < 0);

    /* 08. Cadence */
    RECORD("08_cadence", "T_to_T_sq_linear", f_eq(f_add(f_mul(f_int(2), f_sq(f_int(2))), f_div(f_int(18), f_int(2))), f_int(13)));
    RECORD("08_cadence", "beta_div_T_to_mul", f_eq(f_add(f_mul(f_int(2), f_int(2)), f_mul(f_int(18), f_int(2))), f_int(13)));
    RECORD("08_cadence", "am_coeff_4_to_2", i64_sub(26 * 26, 2 * 2 * 18 * 4) == 100);
    RECORD("08_cadence", "residual_minus_to_plus", i64_mul(2 * 4 + 18, 2 * 4 + 18) == 100);
    RECORD("08_cadence", "excess_den_T_to_Tstar", f_eq(f_div(f_mul(f_int(2), f_sq(f_sub(f_int(2), f_int(3)))), f_int(3)), f_int(1)));

    /* 09. Duty objective */
    RECORD("09_duty_obj", "drop_c",
        f_eq(f_add(f_div(f_mul(f_int(3), f_make(3, 4)), f_make(1, 4)), f_mul(f_int(4), f_make(1, 4))), f_int(4)));
    RECORD("09_duty_obj", "drop_1_minus_eta",
        f_eq(f_add(f_div(f_int(3), f_mul(f_int(3), f_make(1, 4))), f_mul(f_int(4), f_make(1, 4))), f_int(4)));
    RECORD("09_duty_obj", "kappa_eta_to_div",
        f_eq(f_add(f_div(f_mul(f_int(3), f_make(3, 4)), f_mul(f_int(3), f_make(1, 4))), f_div(f_int(4), f_make(1, 4))), f_int(4)));
    {
        Frac term = f_sub(f_mul(f_mul(f_int(3), f_make(1, 4)), f_int(4)), f_mul(f_int(3), f_make(1, 4)));
        Frac res = f_sub(f_sq(term), f_mul(f_int(4 * 3 * 4 * 3), f_make(1, 16)));
        RECORD("09_duty_obj", "negate_const_shift", f_eq(res, f_make(81, 16)));
    }
    RECORD("09_duty_obj", "excess_den_eta_to_etastar",
        f_eq(f_div(f_mul(f_int(4), f_sq(f_sub(f_make(1, 4), f_make(1, 2)))), f_make(1, 2)), f_int(1)));

    /* 10. Duty clamp */
    RECORD("10_duty_clamp", "min_to_max", f_eq(f_max(f_int(1), f_make(3, 12)), f_make(1, 4)));
    RECORD("10_duty_clamp", "invert_ratio_ck_over_u", f_eq(f_min(f_int(1), f_make(12, 15)), f_int(1)));
    {
        Frac bad = f_div(f_mul(f_add(f_int(1), f_make(1, 2)), f_sub(f_int(15), f_mul(f_int(12), f_make(1, 2)))), f_mul(f_int(3), f_make(1, 2)));
        RECORD("10_duty_clamp", "boundary_minus_to_plus", f_eq(bad, f_int(3)));
    }
    RECORD("10_duty_clamp", "strict_plateau_dec", f_cmp(f_min(f_int(1), f_make(15, 15)), f_min(f_int(1), f_make(15, 12))) < 0);
    RECORD("10_duty_clamp", "reverse_interior_mono", f_cmp(f_make(3, 48), f_make(3, 12)) > 0);

    /* 11. Resolvent */
    RECORD("11_resolvent", "left_d2_to_d1", imat_eq(imat_sub(imat_scale(12, r2_r), imat_scale(12, r2_s)), r2_gap));
    RECORD("11_resolvent", "right_d1_to_d2", imat_eq(imat_sub(imat_scale(11, r2_r), imat_scale(11, r2_s)), r2_gap));
    RECORD("11_resolvent", "negate_gap", imat_eq(imat_sub(imat_scale(12, r2_s), imat_scale(11, r2_r)), r2_gap));
    RECORD("11_resolvent", "move_off_left", imat_eq(imat_mul(imat_mul(r2_hoff, r2_r), r2_s), r2_gap));
    RECORD("11_resolvent", "omit_wt_scale",
        qmat_eq(qmat_scale(f_int(-1), qmat_from_imat(r2_gap, 132)), qmat_scale(f_make(-2, 3), qmat_from_imat(r2_gap, 132))));

    /* 12. Commutator */
    RECORD("12_commutator", "UV_to_VU", imat_eq(imat_mul(imat_mul(r2_v, r2_u), r2_crs), r2_clhs));
    RECORD("12_commutator", "negate_one_comm", imat_eq(imat_mul(imat_mul(r2_u, r2_v), imat_comm(r2_s, r2_r)), r2_clhs));
    RECORD("12_commutator", "RS_to_SR", imat_eq(imat_mul(imat_mul(r2_ch, r2_s), r2_r), r2_clhs));
    RECORD("12_commutator", "omit_ridge_from_U", imat_eq(imat_mul(imat_mul(r2_hblk, r2_v), r2_crs), r2_clhs));
    {
        IMat antic = imat_add(imat_mul(r2_hblk, r2_hoff), imat_mul(r2_hoff, r2_hblk));
        RECORD("12_commutator", "comm_to_anticomm", imat_eq(imat_mul(imat_mul(antic, r2_r), r2_s), r2_clhs));
    }

    /* 13. Schmitt rule */
    {
        const int64_t sr[4] = {8, 6, 4, 3};
        const int64_t zw[4] = {7, 7, 7, 7};
        const int64_t os[4] = {8, 7, 8, 7};
        const bool exp_sr[5] = {false, true, true, true, false};
        const bool exp_zw[5] = {false, false, false, false, false};
        const bool exp_os[5] = {false, true, true, true, true};
        bool ok;

        bool st = false; ok = true;
        for (int i = 0; i < 4; ++i) { st = (!st) ? (sr[i] > 8) : !(sr[i] <= 3); if (st != exp_sr[i + 1]) ok = false; }
        RECORD("13_schmitt_rule", "entry_strict_gt", ok);

        st = false; ok = true;
        for (int i = 0; i < 4; ++i) { st = (!st) ? (sr[i] >= 8) : !(sr[i] < 3); if (st != exp_sr[i + 1]) ok = false; }
        RECORD("13_schmitt_rule", "exit_strict_lt", ok);

        st = false; ok = true;
        for (int i = 0; i < 4; ++i) { st = (!st) ? (zw[i] >= 3) : !(zw[i] <= 3); if (st != exp_zw[i + 1]) ok = false; }
        RECORD("13_schmitt_rule", "use_low_for_entry", ok);

        st = false; ok = true;
        for (int i = 0; i < 4; ++i) { st = (!st) ? (os[i] >= 8) : !(os[i] <= 8); if (st != exp_os[i + 1]) ok = false; }
        RECORD("13_schmitt_rule", "use_high_for_exit", ok);

        st = false; ok = true;
        for (int i = 0; i < 4; ++i) { st = (os[i] >= 8) ? true : ((os[i] <= 3) ? false : !st); if (st != exp_os[i + 1]) ok = false; }
        RECORD("13_schmitt_rule", "toggle_in_dead_band", ok);
    }

    /* 14. Dwell */
    RECORD("14_dwell", "floor_div", ((8 - 3) / 2) == 3);
    RECORD("14_dwell", "ceil_plus_one", (ceil_div_pos(8 - 3, 2) + 1) == 3);
    RECORD("14_dwell", "increase_step", ceil_div_pos(8 - 3, 3) == 3);
    RECORD("14_dwell", "unconditional_quot_plus_1", ((8 - 2) / 2 + 1) == 3);
    {
        const int64_t aw[6] = {3, 0, 2, 4, 6, 8};
        bool unmut_ok = true;
        bool mut_ok = true;
        for (int j = 0; j < 5; ++j) {
            if (!(i64_sub(aw[j + 1], aw[j]) <= 2)) unmut_ok = false;
            if (!(i64_sub(aw[j], aw[j + 1]) <= 2)) mut_ok = false;
        }
        require(unmut_ok, "Awake witness guard");
        RECORD("14_dwell", "reverse_awake_inc", mut_ok);
    }

    /* 15. Foster */
    {
        IMat bt = imat_trans(bd_b);
        IMat km = imat_diag(bd_k, 5);
        RECORD("15_foster", "square_K_in_P", imat_trace(imat_mul(km, bd_p)) == 88 * 3);
        RECORD("15_foster", "drop_K", imat_trace(imat_mul(bd_b, imat_mul(bd_r, bt))) == 88 * 3);
        IMat b_flip = bd_b;
        b_flip.v[0][1] = 1;
        RECORD("15_foster", "flip_incidence_entry",
            imat_eq(imat_mul(imat_mul(imat_trans(b_flip), imat_mul(km, b_flip)), bd_r), imat_scale(88, imat_id(3))));
        RECORD("15_foster", "r_to_m", imat_trace(bd_p) == 88 * 5);
        RECORD("15_foster", "omit_trace_scale", imat_trace(bd_p) == 3);
    }

    /* 16. Bond sensitivity */
    {
        RECORD("16_bond_sens", "P_sq_eq_P", imat_eq(imat_mul(bd_p, bd_p), bd_p));
        int64_t s1 = 0, s2 = 0, s3 = 0;
        for (int j = 0; j < 5; ++j) {
            s1 = i64_add(s1, i64_sub((j == 0 ? bd_p.v[0][0] : 0), i64_mul(bd_p.v[0][j], bd_p.v[j][0])));
            s2 = i64_add(s2, i64_sub((j == 0 ? i64_mul(88, bd_p.v[0][0]) : 0), i64_mul(bd_p.v[0][j], bd_p.v[0][j])));
            s3 = i64_add(s3, i64_add((j == 0 ? i64_mul(88, bd_p.v[0][0]) : 0), i64_mul(bd_p.v[0][j], bd_p.v[j][0])));
        }
        RECORD("16_bond_sens", "omit_diag_d", s1 == 0);
        RECORD("16_bond_sens", "reverse_prod_to_sq", s2 == 0);
        RECORD("16_bond_sens", "offdiag_sign", s3 == 0);
        IMat br_b = imat_id(1), br_r = imat_id(1), br_l, br_p, br_s;
        const int64_t br_k1[1] = {1};
        bond_eval(br_b, br_k1, br_r, 5, &br_l, &br_p, &br_s);
        RECORD("16_bond_sens", "omit_bridge_conductance", br_l.v[0][0] == 5);
    }

    /* 17. Passive */
    RECORD("17_passive", "gn_to_1", wt_normal_eq_holds(tp_h, tp_w1, tp_w1, 3, 2, 1, 3));
    RECORD("17_passive", "gn_to_0", wt_normal_eq_holds(tp_h, tp_w1, tp_w1, 3, 2, 0, 3));
    RECORD("17_passive", "contraction_num_minus_1", f_eq(f_mul(f_sq(f_make(2, 3)), f_int(8)), f_int(8)));
    RECORD("17_passive", "contraction_num_plus_1", f_eq(f_mul(f_sq(f_make(4, 3)), f_int(8)), f_int(8)));
    {
        const int64_t u_drift[2] = {tp_u_vec[0] + 1, tp_u_vec[1]};
        RECORD("17_passive", "additive_cycle_drift", idot(u_drift, u_drift, 2) == idot(tp_u_vec, tp_u_vec, 2));
    }

    /* 18. Blind */
    RECORD("18_blind", "reciprocal_shrinkage", f_eq(f_mul(f_sq(f_sub(f_int(1), f_int(3))), f_int(4)), f_make(16, 9)));
    RECORD("18_blind", "one_minus_g_to_plus", f_eq(f_mul(f_sq(f_add(f_int(1), g_q)), f_int(4)), f_make(16, 9)));
    RECORD("18_blind", "omit_square", f_eq(f_mul(f_sub(f_int(1), g_q), f_int(4)), f_make(16, 9)));
    RECORD("18_blind", "true_curv_to_id", f_eq(f_mul(f_sq(f_sub(f_int(1), g_q)), f_int(idot(tp_w_vec, tp_w_vec, 2))), f_make(16, 9)));
    RECORD("18_blind", "eval_against_zero_curv", f_eq(f_mul(f_sq(f_sub(f_int(1), g_q)), f_int(0)), f_make(16, 9)));

    /* 19. Active */
    {
        Frac omg2 = f_sq(f_sub(f_int(1), g_q));
        Frac den2 = f_sq(f_add(lam2, a_q));
        RECORD("19_active", "unsquared_clearance", i64_mul(3 - 1, 8) == 64);
        RECORD("19_active", "clearance_minus_to_plus", i64_mul(9 + 1, 8) == 64);
        RECORD("19_active", "omit_one_lambda",
            f_eq(f_div(f_mul(omg2, f_mul(lam2, f_add(lam2, f_mul(f_int(2), a_q)))), den2), f_make(320, 441)));
        RECORD("19_active", "omit_extra_a",
            f_eq(f_div(f_mul(omg2, f_mul(f_sq(lam2), f_add(lam2, a_q))), den2), f_make(320, 441)));
        RECORD("19_active", "den_power_2_to_1",
            f_eq(f_div(f_mul(omg2, f_mul(f_sq(lam2), f_add(lam2, f_mul(f_int(2), a_q)))), f_add(lam2, a_q)), f_make(320, 441)));
    }

    /* 20. Barrier guards */
    {
        IMat tp_h0 = make_torp_h();
        IMat tp_hz = imat_zero(2, 2);
        const int64_t tp_t0[2] = {1, 1};
        const int64_t tp_u0[2] = {2, -2};
        const int64_t tp_uz[2] = {0, 0};
        const int64_t tp_tn[2] = {1, -1};
        IMat tp_wn = make_2x2(1, -1, 2, -2);
        RECORD("20_barrier_guards", "remove_strict_shrinkage",
            torpor_barrier_holds(tp_h0, tp_h0, tp_t0, tp_u0, a_q, f_int(1)));
        RECORD("20_barrier_guards", "remove_cov_match",
            torpor_barrier_holds(tp_h0, tp_hz, tp_t0, tp_u0, a_q, g_q));
        RECORD("20_barrier_guards", "permit_zero_drift",
            torpor_barrier_holds(tp_h0, tp_h0, tp_t0, tp_uz, a_q, g_q));
        RECORD("20_barrier_guards", "permit_zero_tagged_energy",
            torpor_matrix_blind_pos(tp_h0, tp_wn, a_q, g_q));
        RECORD("20_barrier_guards", "permit_zero_eigenvalue",
            torpor_barrier_holds(tp_h0, tp_h0, tp_tn, tp_u0, a_q, g_q));
    }

    #undef RECORD
    require(idx == 100, "expected 100 mutants");
    cert->mutants_killed = idx;
    cert->mutants_total = idx;
}

/* --------------------------------------------------------------------------
 * Full certificate computation
 * -------------------------------------------------------------------------- */

static void compute_certificate(FullCert *c) {
    /* Section 1: Variational WT-NREM */
    IMat wt_h = make_wt_h();
    IMat wt_w = make_wt_w();
    IMat wt_ws = make_wt_ws_num();
    IMat wt_d = make_wt_d();
    QMat hq = qmat_from_imat(wt_h, 1);
    QMat wq = qmat_from_imat(wt_w, 1);
    QMat wsq = qmat_from_imat(wt_ws, 15);
    QMat w_pert = qmat_add(wsq, qmat_from_imat(wt_d, 1));

    c->wt_normal_ok = wt_normal_eq_holds(wt_h, imat_scale(15, wt_w), wt_ws, 3, 2, 1, 3);
    require(c->wt_normal_ok, "WT normal eq");
    c->wt_qhd = imat_trace_quad(wt_h, wt_d);
    c->wt_frob_d = ifrob_sq(wt_d);
    require(c->wt_qhd == 4 && c->wt_frob_d == 3, "WT D norms");
    c->wt_lw = wt_cleared_obj_q(hq, wq, wq, 3, 2, 1, 3);
    c->wt_lws = wt_cleared_obj_q(hq, wq, wsq, 3, 2, 1, 3);
    c->wt_lwp = wt_cleared_obj_q(hq, wq, w_pert, 3, 2, 1, 3);
    c->wt_ex_diff = f_sub(c->wt_lwp, c->wt_lws);
    c->wt_ex_quad = f_int(i64_mul(9, i64_add(i64_mul(2, c->wt_qhd), i64_mul(3, c->wt_frob_d))));
    require(f_eq(c->wt_lw, f_int(264)) && f_eq(c->wt_lws, f_make(672, 5)) && f_eq(c->wt_lwp, f_make(1437, 5)), "WT L values");
    require(f_eq(c->wt_ex_diff, f_int(153)) && f_eq(c->wt_ex_quad, f_int(153)), "WT excess");
    c->wt_strict_ok = (f_cmp(c->wt_ex_diff, f_int(0)) > 0 && f_cmp(c->wt_lws, c->wt_lw) < 0);

    Frac aq = f_make(3, 2), gq = f_make(1, 3);
    WtModeCert ctrl_g1 = eval_wt_mode(f_int(3), aq, f_int(1));
    require(ctrl_g1.dist.num == 0 && ctrl_g1.residual.num == 0, "gamma=1 control");
    c->wt_modes[0] = eval_wt_mode(f_int(0), aq, gq);
    c->wt_modes[1] = eval_wt_mode(f_make(3, 2), aq, gq);
    c->wt_modes[2] = eval_wt_mode(f_int(3), aq, gq);

    /* Section 2: USWS scalar */
    int64_t sa = 2, sb = -1, sc = 3;
    c->us_det = i64_sub(i64_mul(sa, sc), i64_mul(sb, sb));
    require(c->us_det == 5, "USWS scalar det");
    c->us_schur = f_make(c->us_det, sa);
    c->us_rho = f_make(i64_mul(sb, sb), i64_mul(sa, sc));
    c->us_rho_d = f_make(i64_mul(sb, sb), i64_mul(sa + 1, sc + 1));
    c->us_damp_gap = f_sub(c->us_rho, c->us_rho_d);
    require(f_eq(c->us_damp_gap, f_make(1, 12)), "USWS damping");

    Frac x0 = f_int(2), y0 = f_int(6);
    Frac q0 = usws_scalar_quad(sa, sb, sc, x0, y0);
    Frac x1 = f_mul(f_make(-sb, sa), y0), y1 = f_mul(f_make(-sb, sc), x1);
    Frac q1 = usws_scalar_quad(sa, sb, sc, x1, y1);
    Frac x2 = f_mul(f_make(-sb, sa), y1), y2 = f_mul(f_make(-sb, sc), x2);
    Frac q2 = usws_scalar_quad(sa, sb, sc, x2, y2);
    c->us_cyc[0][0] = x0; c->us_cyc[0][1] = y0; c->us_cyc[0][2] = q0;
    c->us_cyc[1][0] = x1; c->us_cyc[1][1] = y1; c->us_cyc[1][2] = q1;
    c->us_cyc[2][0] = x2; c->us_cyc[2][1] = y2; c->us_cyc[2][2] = q2;
    c->us_drop01 = f_eq(f_sub(q0, q1), f_add(f_mul(f_int(sa), f_sq(f_sub(x0, x1))), f_mul(f_int(sc), f_sq(f_sub(y0, y1)))));
    c->us_drop12 = f_eq(f_sub(q1, q2), f_add(f_mul(f_int(sa), f_sq(f_sub(x1, x2))), f_mul(f_int(sc), f_sq(f_sub(y1, y2)))));
    c->us_rat12 = f_eq(q2, f_mul(f_sq(c->us_rho), q1));
    c->us_rat01_diff = !f_eq(q1, f_mul(f_sq(c->us_rho), q0));
    require(c->us_drop01 && c->us_drop12 && c->us_rat12 && c->us_rat01_diff, "USWS scalar energy");
    c->us_dk = 3;
    c->us_dm = 4;
    c->us_rho_m = f_pow(c->us_rho, 4);
    c->us_decay_ok = (i64_mul(3, i64_pow(1, 4)) < i64_pow(6, 4));
    require(c->us_decay_ok && f_eq(c->us_rho_m, f_make(1, 1296)), "USWS decay");

    /* Section 2: USWS block */
    IMat ub_a = make_usws_a(), ub_b = make_usws_b(), ub_c = make_usws_c(), ub_ainv = make_usws_ainv();
    require(imat_eq(imat_mul(ub_a, ub_ainv), imat_scale(8, imat_id(2))), "Block A inv");
    QMat ainv_q = qmat_from_imat(ub_ainv, 8);
    QMat bq = qmat_from_imat(ub_b, 1);
    QMat btq = qmat_from_imat(imat_trans(ub_b), 1);
    QMat cq = qmat_from_imat(ub_c, 1);
    QMat cinv_q;
    cinv_q.r = 2; cinv_q.c = 2;
    cinv_q.v[0][0] = f_make(1, 3); cinv_q.v[0][1] = f_int(0);
    cinv_q.v[1][0] = f_int(0);     cinv_q.v[1][1] = f_make(1, 2);
    c->ub_schur = qmat_sub(cq, qmat_mul(btq, qmat_mul(ainv_q, bq)));
    c->ub_j = qmat_mul(ainv_q, qmat_mul(bq, qmat_mul(cinv_q, btq)));
    c->ub_e1 = f_make(1, 3);
    c->ub_e2 = f_make(1, 4);
    c->ub_sr = c->ub_e1;
    /* Check both coordinates of both J eigenpairs */
    require(f_eq(f_sub(c->ub_j.v[0][0], c->ub_j.v[0][1]), c->ub_e1)
        && f_eq(f_sub(c->ub_j.v[1][0], c->ub_j.v[1][1]), f_sub(f_int(0), c->ub_e1)), "Block J e1");
    require(f_eq(f_add(c->ub_j.v[0][0], c->ub_j.v[0][1]), c->ub_e2)
        && f_eq(f_add(c->ub_j.v[1][0], c->ub_j.v[1][1]), c->ub_e2), "Block J e2");

    const int64_t ub_y[2] = {1, -2};
    const int64_t ub_z[2] = {0, 4};
    const int64_t ub_dy[2] = {4, -8};
    Frac ub_yq[2];
    ub_yq[0] = f_int(ub_y[0]);
    ub_yq[1] = f_int(ub_y[1]);
    int64_t az[2], by[2], bdy[2];
    imat_vec(ub_a, ub_z, az);
    imat_vec(ub_b, ub_y, by);
    imat_vec(ub_b, ub_dy, bdy);
    c->ub_az_ok = (az[0] == -4 * by[0] && az[1] == -4 * by[1]);
    c->ub_bq = i64_add(i64_add(iquad(ub_a, ub_z), i64_mul(2, idot(ub_z, bdy, 2))), iquad(ub_c, ub_dy));
    int64_t srhs = i64_add(i64_mul(16, iquad(ub_c, ub_y)), i64_mul(4, idot(ub_z, by, 2)));
    Frac schur_q_val = f_mul(f_int(16), qquad(c->ub_schur, ub_yq, 2));
    c->ub_schur_ok = (c->ub_bq == 128 && srhs == 128 && f_eq(f_int(c->ub_bq), schur_q_val));
    require(c->ub_az_ok && c->ub_schur_ok, "Block Schur witness");

    /* Section 2: MoE co-activation */
    c->moe_8_256 = moe_pair_density(8, 256);
    c->moe_lt86 = f_cmp(c->moe_8_256, f_make(86, INT64_C(100000))) < 0;
    c->moe_8_128 = moe_pair_density(8, 128);
    c->moe_lt345 = f_cmp(c->moe_8_128, f_make(345, INT64_C(100000))) < 0;
    c->moe_2_2 = moe_pair_density(2, 2);
    c->moe_8_8 = moe_pair_density(8, 8);
    c->moe_dk = f_sub(moe_pair_density(9, 128), c->moe_8_128);
    c->moe_de = f_sub(c->moe_8_128, moe_pair_density(8, 129));
    c->moe_mono = (f_cmp(c->moe_dk, f_int(0)) > 0 && f_cmp(c->moe_de, f_int(0)) > 0);
    require(c->moe_lt86 && c->moe_lt345 && c->moe_mono, "MoE density");

    /* Section 3a: cadence */
    c->cad_alpha = 2; c->cad_beta = 18;
    c->cad_ts = f_int(3); c->cad_tt = f_int(2);
    c->cad_js = cadence_obj(f_int(2), f_int(18), c->cad_ts);
    c->cad_jt = cadence_obj(f_int(2), f_int(18), c->cad_tt);
    c->cad_ex = f_sub(c->cad_jt, c->cad_js);
    c->cad_exf = f_div(f_mul(f_int(2), f_sq(f_sub(c->cad_tt, c->cad_ts))), c->cad_tt);
    c->cad_res_cleared = i64_sub(26 * 26, 4 * 2 * 18 * 4);
    c->cad_strict = (f_cmp(c->cad_ex, f_int(0)) > 0);
    require(f_eq(c->cad_ex, f_int(1)) && f_eq(c->cad_exf, f_int(1)) && c->cad_res_cleared == 100, "Cadence");

    /* Section 3b: duty */
    c->du_int_es = f_make(1, 2); c->du_int_et = f_make(1, 4);
    c->du_int_js = duty_obj(f_int(3), f_int(3), f_int(4), c->du_int_es);
    c->du_int_jt = duty_obj(f_int(3), f_int(3), f_int(4), c->du_int_et);
    c->du_int_ex = f_sub(c->du_int_jt, c->du_int_js);
    {
        Frac sh = f_add(f_mul(f_mul(f_int(3), c->du_int_et), c->du_int_jt), f_mul(f_int(3), c->du_int_et));
        c->du_int_sqf = f_sub(f_sq(sh), f_mul(f_int(4 * 3 * 4 * 3), f_sq(c->du_int_et)));
    }
    c->du_eq_js = duty_obj(f_int(12), f_int(3), f_int(4), f_int(1));
    c->du_eq_jt = duty_obj(f_int(12), f_int(3), f_int(4), f_make(1, 2));
    c->du_eq_ex = f_sub(c->du_eq_jt, c->du_eq_js);
    c->du_sat_js = duty_obj(f_int(15), f_int(3), f_int(4), f_int(1));
    c->du_sat_jt = duty_obj(f_int(15), f_int(3), f_int(4), f_make(1, 2));
    c->du_sat_ex = f_sub(c->du_sat_jt, c->du_sat_js);
    c->du_int_mono = (f_cmp(f_make(1, 4), f_make(1, 2)) < 0)
        && (f_cmp(duty_obj(f_int(3), f_int(3), f_int(16), f_make(1, 4)), c->du_int_js) > 0);
    c->du_plat_ok = f_eq(f_min(f_int(1), f_make(15, 12)), f_int(1))
        && f_eq(f_min(f_int(1), f_make(15, 15)), f_int(1))
        && (f_cmp(duty_obj(f_int(15), f_int(3), f_int(5), f_int(1)), c->du_sat_js) > 0);
    require(f_eq(c->du_int_sqf, f_make(81, 16)) && c->du_int_mono && c->du_plat_ok, "Duty");

    /* Section 3c: resolvents */
    c->r2 = eval_resolvent(make_res2_hblk(), make_res2_hoff(), make_res2_r(), 12, make_res2_s(), 11, 1, gq);
    require(c->r2.inv_ok && c->r2.res_ok && c->r2.comm_ok && c->r2.wt_ok, "Res2");
    ResCert rc_ctrl = eval_resolvent(make_2x2(2, 0, 0, 2), make_2x2(0, 1, 1, 0), imat_id(2), 3, make_2x2(3, -1, -1, 3), 8, 1, gq);
    require(rc_ctrl.inv_ok && rc_ctrl.res_ok && rc_ctrl.comm_ok && rc_ctrl.wt_ok, "Res2 comm ctrl cert");
    c->r2_comm_ctrl = imat_eq(rc_ctrl.comm_h, imat_zero(2, 2)) && imat_eq(rc_ctrl.comm_rs, imat_zero(2, 2)) && !imat_eq(rc_ctrl.gap, imat_zero(2, 2));
    require(c->r2_comm_ctrl, "Res2 comm ctrl");
    c->r4 = eval_resolvent(make_res4_hblk(), make_res4_hoff(), make_res4_r(), 60, make_res4_s(), 130, 1, gq);
    require(c->r4.inv_ok && c->r4.res_ok && c->r4.comm_ok && c->r4.wt_ok, "Res4");

    /* Section 4a: Schmitt */
    c->sc_l = 3; c->sc_h = 8; c->sc_d = 2;
    c->sc_k = ceil_div_pos(5, 2);
    c->sc_exk = ceil_div_pos(6, 2);
    require(c->sc_k == 3 && c->sc_exk == 3, "Schmitt K");
    const int64_t zw_seq[4] = {7, 7, 7, 7};
    const int64_t sl_seq[4] = {8, 6, 4, 3};
    const int64_t aw_seq[4] = {3, 5, 7, 8};
    const int64_t osc_seq[8] = {8, 7, 8, 7, 8, 7, 8, 7};
    bool st5[5], st9[9];
    int tr, fl;
    schmitt_run(3, 8, false, zw_seq, 4, st5, &c->sc_zw_trigs, &c->sc_zw_flips);
    require(c->sc_zw_trigs == 0 && c->sc_zw_flips == 0, "Schmitt zw");
    schmitt_run(3, 8, false, sl_seq, 4, st5, &tr, &fl);
    require(!st5[0] && st5[1] && st5[2] && st5[3] && !st5[4] && tr == 1 && fl == 2, "Schmitt sleep ramp");
    schmitt_run(3, 8, true, aw_seq, 4, st5, &tr, &fl);
    require(st5[0] && !st5[1] && !st5[2] && !st5[3] && st5[4] && tr == 1 && fl == 2, "Schmitt awake ramp");
    c->sc_s_osc_flips = single_run_flips(8, false, osc_seq, 8);
    schmitt_run(3, 8, false, osc_seq, 8, st9, &tr, &c->sc_h_osc_flips);
    require(c->sc_s_osc_flips == 8 && c->sc_h_osc_flips == 1, "Schmitt osc");

    /* Section 4b: Bond-Laplacian */
    IMat bd_b = make_bond_b(), bd_r = make_bond_r(), bd_l, bd_p, bd_s;
    const int64_t bd_k[5] = {2, 3, 1, 2, 4};
    bond_eval(bd_b, bd_k, bd_r, 88, &bd_l, &bd_p, &bd_s);
    IMat eye3 = imat_id(3);
    c->bd_inv = imat_eq(imat_mul(bd_l, bd_r), imat_scale(88, eye3)) && imat_eq(imat_mul(bd_r, bd_l), imat_scale(88, eye3));
    c->bd_idem = imat_eq(imat_mul(bd_p, bd_p), imat_scale(88, bd_p));
    c->bd_rows0 = true;
    c->bd_symm = true;
    c->bd_off = true;
    int64_t fsum_num = 0;
    for (int i = 0; i < 5; ++i) {
        c->bd_fnum[i] = bd_p.v[i][i];
        fsum_num = i64_add(fsum_num, bd_p.v[i][i]);
        c->bd_srow0[i] = bd_s.v[0][i];
        int64_t rs = 0;
        for (int j = 0; j < 5; ++j) {
            rs = i64_add(rs, bd_s.v[i][j]);
            if (bd_s.v[i][j] != bd_s.v[j][i]) c->bd_symm = false;
            if (i != j && bd_s.v[i][j] > 0) c->bd_off = false;
        }
        if (rs != 0) c->bd_rows0 = false;
    }
    c->bd_fden = 88;
    c->bd_fsum = f_make(fsum_num, 88);
    const int64_t xp[5] = {1, -2, 3, -1, 2};
    int64_t lhs_e = i64_mul(2, iquad(bd_s, xp));
    int64_t rhs_e = 0;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            int64_t dx = i64_sub(xp[i], xp[j]);
            rhs_e = i64_add(rhs_e, i64_mul(i64_mul(bd_p.v[i][j], bd_p.v[j][i]), i64_mul(dx, dx)));
        }
    }
    c->bd_en = (lhs_e == rhs_e && lhs_e >= 0);
    require(c->bd_inv && c->bd_idem && c->bd_rows0 && c->bd_symm && c->bd_off && c->bd_en, "Bond diamond");
    IMat br_b = imat_id(1), br_r = imat_id(1), br_l, br_p, br_s;
    const int64_t br_k[1] = {5};
    bond_eval(br_b, br_k, br_r, 5, &br_l, &br_p, &br_s);
    c->bd_bridge_f = f_make(br_p.v[0][0], 5);
    c->bd_bridge_s = br_s.v[0][0];
    require(f_eq(c->bd_bridge_f, f_int(1)) && c->bd_bridge_s == 0, "Bond bridge");

    /* Section 5: Torpor */
    IMat tp_h = make_torp_h();
    QMat tp_hq = qmat_from_imat(tp_h, 1);
    const int64_t tp_t[2] = {1, 1};
    const int64_t tp_u[2] = {2, -2};
    const int64_t tp_w[2] = {3, -1};
    int64_t ht[2], hu[2];
    imat_vec(tp_h, tp_t, ht);
    imat_vec(tp_h, tp_u, hu);
    require(ht[0] == i64_mul(2, tp_t[0]) && ht[1] == i64_mul(2, tp_t[1]), "Torpor eigenmode t");
    require(hu[0] == 0 && hu[1] == 0, "Torpor nullspace u");
    require(tp_w[0] == i64_add(tp_t[0], tp_u[0]) && tp_w[1] == i64_add(tp_t[1], tp_u[1]), "Torpor w = t + u");
    c->tp_qt = iquad(tp_h, tp_t);
    c->tp_nu = idot(tp_u, tp_u, 2);
    require(c->tp_qt == 4 && c->tp_nu == 8, "Torpor quadratic/norm");

    IMat tp_w12 = imat_zero(1, 2); tp_w12.v[0][0] = tp_w[0]; tp_w12.v[0][1] = tp_w[1];
    IMat tp_u12 = imat_zero(1, 2); tp_u12.v[0][0] = tp_u[0]; tp_u12.v[0][1] = tp_u[1];
    require(wt_normal_eq_holds(tp_h, tp_w12, tp_w12, 3, 2, 1, 1), "Passive WT normal eq w");
    require(wt_normal_eq_holds(tp_h, tp_u12, tp_u12, 3, 2, 1, 1), "Passive WT normal eq u");
    Frac tp_wq[2], tp_tq[2], tp_uq[2], tp_dw[2];
    for (int i = 0; i < 2; ++i) {
        tp_wq[i] = f_int(tp_w[i]);
        tp_tq[i] = f_int(tp_t[i]);
        tp_uq[i] = f_int(tp_u[i]);
        tp_dw[i] = f_sub(tp_wq[i], tp_wq[i]);
    }
    c->tp_pd = qquad(tp_hq, tp_dw, 2);
    c->tp_pnd = f_sub(f_int(c->tp_nu), f_add(f_sq(tp_uq[0]), f_sq(tp_uq[1])));
    require(f_eq(c->tp_pd, f_int(0)) && f_eq(c->tp_pnd, f_int(0)), "Passive freeze");

    Frac omg2 = f_sq(f_sub(f_int(1), gq));
    for (int i = 0; i < 2; ++i) tp_dw[i] = f_sub(f_mul(gq, tp_wq[i]), tp_wq[i]);
    c->tp_bd = qquad(tp_hq, tp_dw, 2);
    require(f_eq(c->tp_bd, f_mul(omg2, f_int(c->tp_qt))) && f_eq(c->tp_bd, f_make(16, 9)), "Blind shrinkage");

    c->tp_at = f_div(f_add(f_int(2), f_mul(gq, aq)), f_add(f_int(2), aq));
    require(f_eq(c->tp_at, f_make(5, 7)), "Active transfer");
    Frac tp_wact[2];
    for (int i = 0; i < 2; ++i) {
        tp_wact[i] = f_add(f_mul(c->tp_at, tp_tq[i]), f_mul(gq, tp_uq[i]));
        tp_dw[i] = f_sub(tp_wact[i], tp_wq[i]);
    }
    require(f_eq(tp_wact[0], f_make(29, 21)) && f_eq(tp_wact[1], f_make(1, 21)), "Active output");
    c->tp_ad = qquad(tp_hq, tp_dw, 2);
    require(f_eq(c->tp_ad, f_mul(f_sq(f_sub(f_int(1), c->tp_at)), f_int(c->tp_qt)))
        && f_eq(c->tp_ad, f_make(16, 49)), "Active waking dist");
    c->tp_dg = f_sub(c->tp_bd, c->tp_ad);
    c->tp_ug = f_div(f_mul(omg2, f_mul(f_sq(f_int(2)), f_add(f_int(2), f_mul(f_int(2), aq)))), f_sq(f_add(f_int(2), aq)));
    require(f_eq(c->tp_dg, f_mul(c->tp_ug, f_int(idot(tp_t, tp_t, 2)))), "Amplitude scaling");
    c->tp_ndc = i64_mul(3 * 3 - 1 * 1, c->tp_nu);
    c->tp_nd = f_make(c->tp_ndc, 9);
    require(f_eq(c->tp_nd, f_mul(f_sub(f_int(1), f_sq(gq)), f_int(c->tp_nu))) && c->tp_ndc == 64, "Nullspace drop");
    IMat tp_mw = make_2x2(1, 1, 2, 2);
    c->tp_me = imat_trace_quad(tp_h, tp_mw);
    c->tp_mbd = f_mul(omg2, f_int(c->tp_me));
    c->tp_mad = f_mul(f_sq(f_sub(f_int(1), c->tp_at)), f_int(c->tp_me));
    require(c->tp_me == 20 && f_eq(c->tp_mbd, f_make(80, 9)) && f_eq(c->tp_mad, f_make(80, 49)), "Matrix torpor");
    require(torpor_barrier_holds(tp_h, tp_h, tp_t, tp_u, aq, gq), "Baseline torpor barrier");
    require(torpor_matrix_blind_pos(tp_h, tp_mw, aq, gq), "Baseline torpor matrix blind");
    IMat tp_w21 = imat_zero(1, 2); tp_w21.v[0][0] = i64_mul(21, tp_w[0]); tp_w21.v[0][1] = i64_mul(21, tp_w[1]);
    IMat tp_a21 = imat_zero(1, 2); tp_a21.v[0][0] = 29; tp_a21.v[0][1] = 1;
    bool act_ok = wt_normal_eq_holds(tp_h, tp_w21, tp_a21, 3, 2, 1, 3);
    c->tp_ok = act_ok && f_eq(c->tp_pnd, f_int(0)) && f_cmp(c->tp_bd, c->tp_ad) > 0 && f_cmp(c->tp_nd, f_int(0)) > 0;
    require(c->tp_ok && f_eq(c->tp_dg, f_make(640, 441)) && f_eq(c->tp_ug, f_make(320, 441)), "Torpor");

    run_all_mutants(c);
}

/* --------------------------------------------------------------------------
 * Compact JSON emitter (byte-identical to Python verifier)
 * -------------------------------------------------------------------------- */

static void pf(FILE *f, Frac q) {
    fprintf(f, "[%" PRId64 ",%" PRId64 "]", q.num, q.den);
}

static void pb(FILE *f, bool b) {
    fputs(b ? "true" : "false", f);
}

static void pimat2(FILE *f, IMat m, int r0, int c0) {
    fprintf(f, "[[%" PRId64 ",%" PRId64 "],[%" PRId64 ",%" PRId64 "]]",
        m.v[r0][c0], m.v[r0][c0 + 1], m.v[r0 + 1][c0], m.v[r0 + 1][c0 + 1]);
}

static void pqmat2(FILE *f, QMat m) {
    fputs("[[", f);
    pf(f, m.v[0][0]); fputc(',', f); pf(f, m.v[0][1]);
    fputs("],[", f);
    pf(f, m.v[1][0]); fputc(',', f); pf(f, m.v[1][1]);
    fputs("]]", f);
}

static void emit_json(FILE *f, const FullCert *c) {
    fputs("{\"study\":\"comparative-sleep-operators\",\"all_pass\":true,\"wt_variational\":{", f);
    fputs("\"normal_eq_ok\":", f); pb(f, c->wt_normal_ok);
    fprintf(f, ",\"q_h_d\":%" PRId64 ",\"frob_sq_d\":%" PRId64, c->wt_qhd, c->wt_frob_d);
    fputs(",\"l_w\":", f); pf(f, c->wt_lw);
    fputs(",\"l_w_star\":", f); pf(f, c->wt_lws);
    fputs(",\"l_w_perturbed\":", f); pf(f, c->wt_lwp);
    fputs(",\"excess_from_diff\":", f); pf(f, c->wt_ex_diff);
    fputs(",\"excess_from_quad\":", f); pf(f, c->wt_ex_quad);
    fputs(",\"strict_minimizer_ok\":", f); pb(f, c->wt_strict_ok);

    fputs("},\"wt_modes\":[", f);
    for (int i = 0; i < 3; ++i) {
        if (i > 0) fputc(',', f);
        fputs("{\"lambda\":", f); pf(f, c->wt_modes[i].lam);
        fputs(",\"f\":", f); pf(f, c->wt_modes[i].f);
        fputs(",\"distortion\":", f); pf(f, c->wt_modes[i].dist);
        fputs(",\"ceiling\":", f); pf(f, c->wt_modes[i].ceiling);
        fputs(",\"ceiling_residual\":", f); pf(f, c->wt_modes[i].residual);
        fputs(",\"l_min\":", f); pf(f, c->wt_modes[i].l_min);
        fputs(",\"equality_at_a\":", f); pb(f, c->wt_modes[i].eq_at_a);
        fputc('}', f);
    }

    fputs("],\"usws_scalar\":{", f);
    fprintf(f, "\"det\":%" PRId64 ",\"schur\":", c->us_det); pf(f, c->us_schur);
    fputs(",\"rho\":", f); pf(f, c->us_rho);
    fputs(",\"rho_damped\":", f); pf(f, c->us_rho_d);
    fputs(",\"damping_gap\":", f); pf(f, c->us_damp_gap);
    fputs(",\"cycles\":[", f);
    for (int i = 0; i < 3; ++i) {
        if (i > 0) fputc(',', f);
        fputc('[', f);
        pf(f, c->us_cyc[i][0]); fputc(',', f);
        pf(f, c->us_cyc[i][1]); fputc(',', f);
        pf(f, c->us_cyc[i][2]);
        fputc(']', f);
    }
    fputs("],\"energy_drop_01_ok\":", f); pb(f, c->us_drop01);
    fputs(",\"energy_drop_12_ok\":", f); pb(f, c->us_drop12);
    fputs(",\"ratio_12_equals_rho_sq\":", f); pb(f, c->us_rat12);
    fputs(",\"ratio_01_differs_from_rho_sq\":", f); pb(f, c->us_rat01_diff);
    fprintf(f, ",\"decay_k\":%" PRId64 ",\"decay_m\":%" PRId64 ",\"rho_pow_m\":", c->us_dk, c->us_dm);
    pf(f, c->us_rho_m);
    fputs(",\"decay_below_inv_k\":", f); pb(f, c->us_decay_ok);

    fputs("},\"usws_block\":{\"schur\":", f); pqmat2(f, c->ub_schur);
    fputs(",\"j_mat\":", f); pqmat2(f, c->ub_j);
    fputs(",\"eig_1\":", f); pf(f, c->ub_e1);
    fputs(",\"eig_2\":", f); pf(f, c->ub_e2);
    fputs(",\"spectral_radius\":", f); pf(f, c->ub_sr);
    fputs(",\"az_eq_neg_dby\":", f); pb(f, c->ub_az_ok);
    fprintf(f, ",\"block_quad\":%" PRId64 ",\"schur_identity_ok\":", c->ub_bq);
    pb(f, c->ub_schur_ok);

    fputs("},\"moe_density\":{\"p_8_256\":", f); pf(f, c->moe_8_256);
    fputs(",\"lt_86e5\":", f); pb(f, c->moe_lt86);
    fputs(",\"p_8_128\":", f); pf(f, c->moe_8_128);
    fputs(",\"lt_345e5\":", f); pb(f, c->moe_lt345);
    fputs(",\"p_2_2\":", f); pf(f, c->moe_2_2);
    fputs(",\"p_8_8\":", f); pf(f, c->moe_8_8);
    fputs(",\"delta_k_8_128\":", f); pf(f, c->moe_dk);
    fputs(",\"delta_e_8_128\":", f); pf(f, c->moe_de);
    fputs(",\"monotone_ok\":", f); pb(f, c->moe_mono);

    fputs("},\"cadence\":{", f);
    fprintf(f, "\"alpha\":%" PRId64 ",\"beta\":%" PRId64 ",\"t_star\":", c->cad_alpha, c->cad_beta);
    pf(f, c->cad_ts);
    fputs(",\"t_test\":", f); pf(f, c->cad_tt);
    fputs(",\"j_star\":", f); pf(f, c->cad_js);
    fputs(",\"j_test\":", f); pf(f, c->cad_jt);
    fputs(",\"excess\":", f); pf(f, c->cad_ex);
    fputs(",\"excess_formula\":", f); pf(f, c->cad_exf);
    fprintf(f, ",\"amgm_residual_cleared\":%" PRId64 ",\"strict_opt_ok\":", c->cad_res_cleared);
    pb(f, c->cad_strict);

    fputs("},\"duty\":{\"interior\":{\"u\":3,\"c\":3,\"kappa\":4,\"eta_star\":", f);
    pf(f, c->du_int_es);
    fputs(",\"eta_test\":", f); pf(f, c->du_int_et);
    fputs(",\"j_star\":", f); pf(f, c->du_int_js);
    fputs(",\"j_test\":", f); pf(f, c->du_int_jt);
    fputs(",\"excess\":", f); pf(f, c->du_int_ex);
    fputs(",\"sqfree_residual\":", f); pf(f, c->du_int_sqf);
    fputs("},\"boundary_eq\":{\"u\":12,\"c\":3,\"kappa\":4,\"eta_star\":[1,1],\"eta_test\":[1,2],\"j_star\":", f);
    pf(f, c->du_eq_js);
    fputs(",\"j_test\":", f); pf(f, c->du_eq_jt);
    fputs(",\"excess\":", f); pf(f, c->du_eq_ex);
    fputs("},\"boundary_sat\":{\"u\":15,\"c\":3,\"kappa\":4,\"eta_star\":[1,1],\"eta_test\":[1,2],\"j_star\":", f);
    pf(f, c->du_sat_js);
    fputs(",\"j_test\":", f); pf(f, c->du_sat_jt);
    fputs(",\"excess\":", f); pf(f, c->du_sat_ex);
    fputs("},\"interior_kappa_strict_dec_ok\":", f); pb(f, c->du_int_mono);
    fputs(",\"plateau_flat_opt_inc_ok\":", f); pb(f, c->du_plat_ok);

    fputs("},\"resolvent2\":{\"inv_certs_ok\":", f); pb(f, c->r2.inv_ok);
    fputs(",\"resolvent_id_ok\":", f); pb(f, c->r2.res_ok);
    fputs(",\"comm_id_ok\":", f); pb(f, c->r2.comm_ok);
    fputs(",\"wt_gap_id_ok\":", f); pb(f, c->r2.wt_ok);
    fputs(",\"gap_mat\":", f); pimat2(f, c->r2.gap, 0, 0);
    fputs(",\"comm_h\":", f); pimat2(f, c->r2.comm_h, 0, 0);
    fputs(",\"comm_rs\":", f); pimat2(f, c->r2.comm_rs, 0, 0);
    fputs(",\"commuting_nonzero_gap_ok\":", f); pb(f, c->r2_comm_ctrl);

    fputs("},\"resolvent4\":{\"inv_certs_ok\":", f); pb(f, c->r4.inv_ok);
    fputs(",\"resolvent_id_ok\":", f); pb(f, c->r4.res_ok);
    fputs(",\"comm_id_ok\":", f); pb(f, c->r4.comm_ok);
    fputs(",\"wt_gap_id_ok\":", f); pb(f, c->r4.wt_ok);
    fputs(",\"comm_h_ab\":", f); pimat2(f, c->r4.comm_h, 0, 2);
    fputs(",\"comm_rs_ab\":", f); pimat2(f, c->r4.comm_rs, 0, 2);

    fprintf(f,
        "},\"schmitt\":{\"theta_low\":%" PRId64 ",\"theta_high\":%" PRId64 ",\"delta_max\":%" PRId64
        ",\"k_dwell\":%" PRId64 ",\"exact_div_k\":%" PRId64
        ",\"zero_waste_triggers\":%d,\"zero_waste_flips\":%d"
        ",\"sleep_ramp_stay_steps\":3,\"sleep_ramp_exits_at_step\":4"
        ",\"awake_ramp_stay_steps\":3,\"awake_ramp_enters_at_step\":4"
        ",\"single_osc_flips\":%d,\"schmitt_osc_flips\":%d",
        c->sc_l, c->sc_h, c->sc_d, c->sc_k, c->sc_exk,
        c->sc_zw_trigs, c->sc_zw_flips, c->sc_s_osc_flips, c->sc_h_osc_flips);

    fputs("},\"bond\":{\"inv_cert_ok\":", f); pb(f, c->bd_inv);
    fputs(",\"idempotent_ok\":", f); pb(f, c->bd_idem);
    fputs(",\"row_sums_zero_ok\":", f); pb(f, c->bd_rows0);
    fputs(",\"symm_ok\":", f); pb(f, c->bd_symm);
    fputs(",\"offdiag_nonpos_ok\":", f); pb(f, c->bd_off);
    fputs(",\"energy_id_ok\":", f); pb(f, c->bd_en);
    fprintf(f, ",\"foster_num\":[%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 "],\"foster_den\":%" PRId64 ",\"foster_sum\":",
        c->bd_fnum[0], c->bd_fnum[1], c->bd_fnum[2], c->bd_fnum[3], c->bd_fnum[4], c->bd_fden);
    pf(f, c->bd_fsum);
    fprintf(f, ",\"sens_row0\":[%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 "],\"bridge_foster\":",
        c->bd_srow0[0], c->bd_srow0[1], c->bd_srow0[2], c->bd_srow0[3], c->bd_srow0[4]);
    pf(f, c->bd_bridge_f);
    fprintf(f, ",\"bridge_sens\":%" PRId64, c->bd_bridge_s);

    fprintf(f, "},\"torpor\":{\"q_t\":%" PRId64 ",\"norm_sq_u\":%" PRId64 ",\"passive_dist\":", c->tp_qt, c->tp_nu);
    pf(f, c->tp_pd);
    fputs(",\"passive_null_drop\":", f); pf(f, c->tp_pnd);
    fputs(",\"blind_dist\":", f); pf(f, c->tp_bd);
    fputs(",\"active_dist\":", f); pf(f, c->tp_ad);
    fputs(",\"dist_gap\":", f); pf(f, c->tp_dg);
    fputs(",\"unit_mode_gap\":", f); pf(f, c->tp_ug);
    fputs(",\"active_transfer\":", f); pf(f, c->tp_at);
    fprintf(f, ",\"null_drop_cleared\":%" PRId64 ",\"null_drop\":", c->tp_ndc);
    pf(f, c->tp_nd);
    fprintf(f, ",\"matrix_true_energy\":%" PRId64 ",\"matrix_blind_dist\":", c->tp_me);
    pf(f, c->tp_mbd);
    fputs(",\"matrix_active_dist\":", f); pf(f, c->tp_mad);
    fputs(",\"barrier_ok\":", f); pb(f, c->tp_ok);

    fprintf(f, "},\"mutants_killed\":%d,\"mutants_total\":%d,\"mutations\":[", c->mutants_killed, c->mutants_total);
    for (int i = 0; i < c->mutants_total; ++i) {
        if (i > 0) fputc(',', f);
        fprintf(f, "{\"id\":\"%s\",\"category\":\"%s\",\"name\":\"%s\",\"killed\":",
            c->muts[i].id, c->muts[i].cat, c->muts[i].name);
        pb(f, c->muts[i].killed);
        fputc('}', f);
    }
    fputs("]}\n", f);
}

/* --------------------------------------------------------------------------
 * Single-core ISO C11 benchmark mode (--bench)
 * -------------------------------------------------------------------------- */

static double now_sec(void) {
    struct timespec ts;
    if (timespec_get(&ts, TIME_UTC) != TIME_UTC) {
        die("timespec_get failed");
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double safe_rate(int64_t iters, double dt, double scale) {
    return (dt > 0.0) ? ((double)iters / (dt * scale)) : 0.0;
}

static void run_bench(void) {
    volatile int64_t sink = 0;
    volatile int64_t z0 = 0;

    /* 1. WT-NREM cleared normal equation check (2x2) */
    {
        IMat h = make_wt_h(), w15 = imat_scale(15, make_wt_w()), ws = make_wt_ws_num();
        const int64_t iters = INT64_C(2000000);
        double t0 = now_sec();
        int64_t acc = 0;
        for (int64_t i = 0; i < iters; ++i) {
            h.v[0][0] = 2 + (i & 1) + z0;
            acc += wt_normal_eq_holds(h, w15, ws, 3, 2, 1, 3) ? 1 : 0;
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench wt_normal_2x2: iters=%" PRId64 " elapsed=%.4fs rate=%.2f Mops/s\n",
            iters, dt, safe_rate(iters, dt, 1e6));
    }

    /* 2. USWS 4x4 block Schur quadratic check */
    {
        IMat a = make_usws_a(), b = make_usws_b(), c = make_usws_c();
        int64_t z[2] = {0, 4}, dy[2] = {4, -8};
        const int64_t iters = INT64_C(4000000);
        double t0 = now_sec();
        int64_t acc = 0;
        for (int64_t i = 0; i < iters; ++i) {
            int64_t bdy[2];
            z[0] = (i & 3) + z0;
            dy[0] = 4 + (i & 1) + z0;
            imat_vec(b, dy, bdy);
            acc += iquad(a, z) + 2 * idot(z, bdy, 2) + iquad(c, dy);
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench usws_block_schur_4x4: iters=%" PRId64 " elapsed=%.4fs rate=%.2f Mops/s\n",
            iters, dt, safe_rate(iters, dt, 1e6));
    }

    /* 3. Resolvent 4x4 cleared identity + commutator */
    {
        IMat hblk = make_res4_hblk(), hoff = make_res4_hoff(), r = make_res4_r(), s = make_res4_s();
        const int64_t iters = INT64_C(300000);
        double t0 = now_sec();
        int64_t acc = 0;
        int64_t r00 = r.v[0][0];
        for (int64_t i = 0; i < iters; ++i) {
            hoff.v[0][2] = 1 + (i & 1) + z0;
            r.v[0][0] = r00 + ((i >> 1) & 1) + z0;
            IMat lhs = imat_sub(imat_scale(130, r), imat_scale(60, s));
            IMat rhs = imat_mul(imat_mul(r, hoff), s);
            IMat ch = imat_comm(hblk, hoff);
            int64_t chk = imat_eq(lhs, rhs) ? 1 : 0;
            for (int r0 = 0; r0 < 4; ++r0)
                for (int c0 = 0; c0 < 4; ++c0)
                    chk += ch.v[r0][c0] + rhs.v[r0][c0];
            acc += chk;
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench resolvent_comm_4x4: iters=%" PRId64 " elapsed=%.4fs rate=%.2f Mops/s\n",
            iters, dt, safe_rate(iters, dt, 1e6));
    }

    /* 4. Schmitt 8-step oscillating anti-chatter kernel */
    {
        void (*volatile fn_schmitt)(int64_t, int64_t, bool, const int64_t *, int, bool *, int *, int *) = schmitt_run;
        int64_t osc[8] = {8, 7, 8, 7, 8, 7, 8, 7};
        const int64_t iters = INT64_C(5000000);
        double t0 = now_sec();
        int64_t acc = 0;
        for (int64_t i = 0; i < iters; ++i) {
            bool st[9];
            int tr = 0, fl = 0;
            int64_t dip = ((i & 1) == 0 ? 7 : 3) + z0;
            osc[0] = 8 + z0;
            osc[1] = dip;
            osc[3] = dip;
            osc[5] = dip;
            osc[7] = dip;
            fn_schmitt(3 + z0, 8 + z0, false, osc, 8, st, &tr, &fl);
            acc += fl + tr + (st[8] ? 1 : 0);
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench schmitt_osc_8step: iters=%" PRId64 " elapsed=%.4fs rate=%.2f Mops/s\n",
            iters, dt, safe_rate(iters, dt, 1e6));
    }

    /* 5. Bond-Laplacian diamond projector + sensitivity (5x3) */
    {
        IMat b = make_bond_b(), r = make_bond_r();
        int64_t k[5] = {2, 3, 1, 2, 4};
        const int64_t iters = INT64_C(200000);
        double t0 = now_sec();
        int64_t acc = 0;
        for (int64_t i = 0; i < iters; ++i) {
            IMat l, p, s;
            k[0] = 2 + (i & 1) + z0;
            bond_eval(b, k, r, 88, &l, &p, &s);
            acc += imat_trace(p) + s.v[0][0];
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench bond_diamond_5x3: iters=%" PRId64 " elapsed=%.4fs rate=%.2f Mops/s\n",
            iters, dt, safe_rate(iters, dt, 1e6));
    }

    /* 6. Full 5-family + 100-mutant certificate sweep */
    {
        void (*volatile fn_cert)(FullCert *) = compute_certificate;
        FullCert cert;
        const int64_t iters = INT64_C(5000);
        double t0 = now_sec();
        int64_t acc = 0;
        for (int64_t i = 0; i < iters; ++i) {
            fn_cert(&cert);
            acc += cert.mutants_killed + z0;
        }
        double dt = now_sec() - t0;
        sink ^= acc;
        printf("bench full_cert_100mut: iters=%" PRId64 " elapsed=%.4fs rate=%.2f kcert/s\n",
            iters, dt, safe_rate(iters, dt, 1e3));
    }
    (void)sink;
}

int main(int argc, char **argv) {
    const char *out_path = NULL;
    bool bench = false;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0) {
            bench = true;
        } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        } else {
            fprintf(stderr, "Usage: %s [--out PATH] [--bench]\n", argv[0]);
            return 2;
        }
    }

    if (bench) {
        run_bench();
        return 0;
    }

    FullCert cert;
    compute_certificate(&cert);
    if (out_path != NULL) {
        FILE *f = fopen(out_path, "wb");
        require(f != NULL, "failed to open output file");
        emit_json(f, &cert);
        require(fclose(f) == 0, "failed to close output file");
    } else {
        emit_json(stdout, &cert);
    }
    return 0;
}
