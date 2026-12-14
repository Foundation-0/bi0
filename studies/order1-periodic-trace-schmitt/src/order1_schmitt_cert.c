#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void die(const char *msg) {
    fprintf(stderr, "verification failure: %s\n", msg);
    exit(1);
}

static void require_cond(bool cond, const char *msg) {
    if (!cond) {
        die(msg);
    }
}

static int64_t checked_add(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        die("signed 64-bit addition overflow");
    }
    return a + b;
}

static int64_t checked_sub(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        die("signed 64-bit subtraction overflow");
    }
    return a - b;
}

static int64_t checked_mul(int64_t a, int64_t b) {
    if (a == 0 || b == 0) {
        return 0;
    }
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) {
                die("signed 64-bit multiplication overflow");
            }
        } else {
            if (b < INT64_MIN / a) {
                die("signed 64-bit multiplication overflow");
            }
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) {
                die("signed 64-bit multiplication overflow");
            }
        } else {
            if (a < INT64_MAX / b) {
                die("signed 64-bit multiplication overflow");
            }
        }
    }
    return a * b;
}

static int64_t pow_i64(int64_t base, int64_t exp) {
    require_cond(exp >= 0, "negative exponent");
    int64_t acc = 1;
    for (int64_t i = 0; i < exp; ++i) {
        acc = checked_mul(acc, base);
    }
    return acc;
}

static int64_t fact_i64(int64_t n) {
    require_cond(n >= 0, "negative factorial argument");
    int64_t acc = 1;
    for (int64_t k = 1; k <= n; ++k) {
        acc = checked_mul(acc, k);
    }
    return acc;
}

static int64_t binom_i64(int64_t n, int64_t k) {
    if (k < 0 || k > n) {
        return 0;
    }
    if (k == 0 || k == n) {
        return 1;
    }
    int64_t r = (k <= n - k) ? k : (n - k);
    int64_t acc = 1;
    for (int64_t j = 1; j <= r; ++j) {
        int64_t num = checked_mul(acc, n - r + j);
        require_cond((num % j) == 0, "non-exact binomial step");
        acc = num / j;
    }
    return acc;
}

static int64_t alt_sign_i64(int64_t k) {
    return ((k & 1) == 0) ? 1 : -1;
}

static int64_t nat_dist_i64(int64_t x, int64_t y) {
    return (x >= y) ? checked_sub(x, y) : checked_sub(y, x);
}

static int64_t nat_gcd_i64(int64_t a, int64_t b) {
    require_cond(a >= 0 && b >= 0, "negative gcd input");
    int64_t x = a;
    int64_t y = b;
    while (y > 0) {
        int64_t r = x % y;
        x = y;
        y = r;
    }
    return x;
}

static int64_t nat_egcd_i64(int64_t a, int64_t b, int64_t *u_out, int64_t *v_out) {
    require_cond(a >= 0 && b >= 0, "negative egcd input");
    if (b == 0) {
        *u_out = 1;
        *v_out = 0;
        return a;
    }
    int64_t u1 = 0;
    int64_t v1 = 0;
    int64_t g = nat_egcd_i64(b, a % b, &u1, &v1);
    int64_t q = a / b;
    *u_out = v1;
    *v_out = checked_sub(u1, checked_mul(v1, q));
    return g;
}

static int64_t nat_lcm_i64(int64_t a, int64_t b) {
    if (a == 0 || b == 0) {
        return 0;
    }
    int64_t g = nat_gcd_i64(a, b);
    return checked_mul(a / g, b);
}

static int64_t lcm_range_i64(int64_t lo, int64_t hi) {
    if (lo > hi) {
        return 1;
    }
    int64_t acc = 1;
    for (int64_t k = lo; k <= hi; ++k) {
        acc = nat_lcm_i64(acc, k);
    }
    return acc;
}

/* -------------------------------------------------------------------------
 * Part A: Schmitt-PAC hysteresis automaton
 * ------------------------------------------------------------------------- */

typedef struct {
    int64_t theta_low;
    int64_t theta_high;
    int64_t dwell;
} SchmittParams;

typedef struct {
    bool mode;
    int64_t cooldown;
} SchmittState;

static bool valid_params(SchmittParams p) {
    return (p.theta_low < p.theta_high) && (p.dwell >= 1);
}

static bool params_equal(SchmittParams a, SchmittParams b) {
    return (a.theta_low == b.theta_low) &&
           (a.theta_high == b.theta_high) &&
           (a.dwell == b.dwell);
}

static SchmittState schmitt_step(SchmittParams p, SchmittState s, int64_t x) {
    SchmittState next;
    if (s.cooldown > 0) {
        next.mode = s.mode;
        next.cooldown = s.cooldown - 1;
        return next;
    }
    if (!s.mode) {
        if (x >= p.theta_high) {
            next.mode = true;
            next.cooldown = p.dwell - 1;
            return next;
        }
        next.mode = false;
        next.cooldown = 0;
        return next;
    }
    if (x <= p.theta_low) {
        next.mode = false;
        next.cooldown = p.dwell - 1;
        return next;
    }
    next.mode = true;
    next.cooldown = 0;
    return next;
}

static bool schmitt_switched(SchmittParams p, SchmittState s, int64_t x) {
    if (s.cooldown > 0) {
        return false;
    }
    if (!s.mode) {
        return x >= p.theta_high;
    }
    return x <= p.theta_low;
}

static SchmittState schmitt_run(
    SchmittParams p,
    SchmittState init_state,
    const int64_t *stream,
    int64_t len,
    bool *outs_out,
    int64_t *switch_times_out,
    int64_t *num_switches_out
) {
    SchmittState s = init_state;
    int64_t sw_count = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (schmitt_switched(p, s, stream[i])) {
            if (switch_times_out != NULL) {
                switch_times_out[sw_count] = i;
            }
            sw_count = sw_count + 1;
        }
        s = schmitt_step(p, s, stream[i]);
        if (outs_out != NULL) {
            outs_out[i] = s.mode;
        }
    }
    if (num_switches_out != NULL) {
        *num_switches_out = sw_count;
    }
    return s;
}

static void chatter_witness(SchmittParams p, int64_t horizon, int64_t *out) {
    bool next_high = true;
    int64_t cooldown = 0;
    for (int64_t i = 0; i < horizon; ++i) {
        if (cooldown == 0) {
            out[i] = next_high ? p.theta_high : p.theta_low;
            next_high = !next_high;
            cooldown = p.dwell - 1;
        } else {
            out[i] = next_high ? p.theta_low : p.theta_high;
            cooldown = cooldown - 1;
        }
    }
}

static void verify_dwell_safety(const int64_t *sw, int64_t sw_count, int64_t dwell) {
    for (int64_t i = 0; i < sw_count; ++i) {
        for (int64_t j = i + 1; j < sw_count; ++j) {
            require_cond(sw[j] - sw[i] >= dwell, "dwell separation violated");
        }
    }
}

static bool words_equal_i64(const int64_t *a, int64_t la, const int64_t *b, int64_t lb) {
    if (la != lb) {
        return false;
    }
    for (int64_t i = 0; i < la; ++i) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}

static bool outs_equal_bool(const bool *a, const bool *b, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}

static bool find_separator(
    SchmittParams p1,
    SchmittParams p2,
    int64_t *buf,
    int64_t buf_cap,
    int64_t *len_out
) {
    require_cond(buf_cap >= 1, "separator buffer capacity too small");
    if (p1.theta_high < p2.theta_high) {
        buf[0] = p1.theta_high;
        *len_out = 1;
        return true;
    }
    if (p2.theta_high < p1.theta_high) {
        buf[0] = p2.theta_high;
        *len_out = 1;
        return true;
    }
    int64_t lo_min = (p1.theta_low <= p2.theta_low) ? p1.theta_low : p2.theta_low;
    if (p1.dwell < p2.dwell) {
        require_cond(p1.dwell >= 1 && p1.dwell + 1 <= buf_cap, "separator buffer overflow");
        for (int64_t i = 0; i < p1.dwell; ++i) {
            buf[i] = p1.theta_high;
        }
        buf[p1.dwell] = lo_min;
        *len_out = p1.dwell + 1;
        return true;
    }
    if (p2.dwell < p1.dwell) {
        require_cond(p2.dwell >= 1 && p2.dwell + 1 <= buf_cap, "separator buffer overflow");
        for (int64_t i = 0; i < p2.dwell; ++i) {
            buf[i] = p2.theta_high;
        }
        buf[p2.dwell] = lo_min;
        *len_out = p2.dwell + 1;
        return true;
    }
    if (p1.theta_low < p2.theta_low) {
        require_cond(p1.dwell >= 1 && p1.dwell + 1 <= buf_cap, "separator buffer overflow");
        for (int64_t i = 0; i < p1.dwell; ++i) {
            buf[i] = p1.theta_high;
        }
        buf[p1.dwell] = p2.theta_low;
        *len_out = p1.dwell + 1;
        return true;
    }
    if (p2.theta_low < p1.theta_low) {
        require_cond(p1.dwell >= 1 && p1.dwell + 1 <= buf_cap, "separator buffer overflow");
        for (int64_t i = 0; i < p1.dwell; ++i) {
            buf[i] = p1.theta_high;
        }
        buf[p1.dwell] = p1.theta_low;
        *len_out = p1.dwell + 1;
        return true;
    }
    *len_out = 0;
    return false;
}

static int64_t presburger_key_i64(int64_t cap, int64_t mod, int64_t a) {
    require_cond(cap >= 0 && mod > 0 && a >= 0, "invalid presburger_key input");
    if (a < cap) {
        return a;
    }
    return cap + (a % mod);
}

static bool presburger_alike_i64(int64_t cap, int64_t mod, int64_t a, int64_t b) {
    require_cond(cap >= 0 && mod > 0 && a >= 0 && b >= 0, "invalid presburger_alike input");
    if (a < cap || b < cap) {
        return a == b;
    }
    return (a % mod) == (b % mod);
}

/* -------------------------------------------------------------------------
 * Part B: Polynomials, forward differences, unipotent lifts, Lagrange, sieve
 * ------------------------------------------------------------------------- */

static int64_t eval_poly_i64(const int64_t *coeffs, int64_t len, int64_t x) {
    int64_t acc = 0;
    for (int64_t i = len - 1; i >= 0; --i) {
        acc = checked_add(coeffs[i], checked_mul(x, acc));
    }
    return acc;
}

static int64_t fwd_diff_iter_i64(int64_t order, const int64_t *vals, int64_t start) {
    int64_t acc = 0;
    for (int64_t j = 0; j <= order; ++j) {
        int64_t term = checked_mul(alt_sign_i64(order - j), binom_i64(order, j));
        term = checked_mul(term, vals[start + j]);
        acc = checked_add(acc, term);
    }
    return acc;
}

static int64_t fall_pow_i64(int64_t n, int64_t k) {
    int64_t acc = 1;
    for (int64_t j = 0; j < k; ++j) {
        acc = checked_mul(acc, checked_sub(n, j));
    }
    return acc;
}

static int64_t geom_sum_i64(int64_t x, int64_t h) {
    int64_t acc = 0;
    int64_t cur = 1;
    for (int64_t i = 0; i < h; ++i) {
        acc = checked_add(acc, cur);
        cur = checked_mul(cur, x);
    }
    return acc;
}

static int64_t unipotent_lift_i64(int64_t x, int64_t h) {
    int64_t inner = checked_sub(1, pow_i64(x, h));
    return checked_sub(1, pow_i64(inner, h));
}

static int64_t lagrange_coeffs_i64(int64_t length, int64_t target_m, int64_t *coeffs_out, int64_t cap) {
    require_cond(length >= 1 && length <= 16 && length <= cap, "lagrange_coeffs buffer overflow");
    require_cond(target_m >= 0 && target_m < length, "lagrange_coeffs target out of bounds");
    int64_t deg = 0;
    coeffs_out[0] = 1;
    for (int64_t j = 0; j < length; ++j) {
        if (j == target_m) {
            continue;
        }
        require_cond(deg + 2 <= 16 && deg + 2 <= cap, "lagrange_coeffs degree overflow");
        int64_t next[16];
        for (int64_t i = 0; i <= deg + 1; ++i) {
            next[i] = 0;
        }
        for (int64_t i = 0; i <= deg; ++i) {
            next[i + 1] = checked_add(next[i + 1], coeffs_out[i]);
            next[i] = checked_add(next[i], checked_mul(-j, coeffs_out[i]));
        }
        deg = deg + 1;
        for (int64_t i = 0; i <= deg; ++i) {
            coeffs_out[i] = next[i];
        }
    }
    return deg + 1;
}

static int64_t rank_moment_i64(int64_t k, const bool *bs, int64_t len) {
    int64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        if (bs[i]) {
            acc = checked_add(acc, pow_i64(i, k));
        }
    }
    return acc;
}

static int64_t poly_trace_sum_i64(const int64_t *cs, int64_t c_len, const bool *bs, int64_t b_len) {
    int64_t acc = 0;
    for (int64_t i = 0; i < b_len; ++i) {
        if (bs[i]) {
            acc = checked_add(acc, eval_poly_i64(cs, c_len, i));
        }
    }
    return acc;
}

static int64_t beta_sum_i64(int64_t a, int64_t b, int64_t m_val) {
    int64_t acc = 0;
    for (int64_t j = 0; j <= b; ++j) {
        int64_t denom = a + j + 1;
        require_cond((m_val % denom) == 0, "beta_sum divisor check failed");
        int64_t term = checked_mul(alt_sign_i64(j), binom_i64(b, j));
        term = checked_mul(term, m_val / denom);
        acc = checked_add(acc, term);
    }
    return acc;
}

static bool find_sieve_modulus_i64(int64_t e, int64_t x, int64_t y, int64_t *q_out) {
    for (int64_t q = e + 1; q <= 2 * e + 1; ++q) {
        if ((x % q) != (y % q)) {
            *q_out = q;
            return true;
        }
    }
    return false;
}

/* -------------------------------------------------------------------------
 * Matrix output helper matching Python certificate renderer byte-for-byte
 * ------------------------------------------------------------------------- */

static void print_matrix(
    FILE *fp,
    const char *key,
    const int64_t *data,
    int64_t nrows,
    int64_t ncols,
    bool trailing_comma
) {
    fprintf(fp, "  \"%s\": [\n", key);
    for (int64_t r = 0; r < nrows; ++r) {
        fprintf(fp, "    [");
        for (int64_t c = 0; c < ncols; ++c) {
            if (c > 0) {
                fputc(',', fp);
            }
            fprintf(fp, "%" PRId64, data[r * ncols + c]);
        }
        fprintf(fp, "]%s\n", (r + 1 < nrows) ? "," : "");
    }
    fprintf(fp, "  ]%s\n", trailing_comma ? "," : "");
}

/* -------------------------------------------------------------------------
 * Section builders & verifiers
 * ------------------------------------------------------------------------- */

static void build_factorial_sieve(int64_t rows[10][8]) {
    for (int64_t e = 0; e < 10; ++e) {
        int64_t four_pow = pow_i64(4, e);
        int64_t central = checked_mul(2 * e + 1, binom_i64(2 * e, e));
        int64_t fe = fact_i64(e);
        int64_t lhs_fact = checked_mul(checked_mul(four_pow, fe), fe);
        int64_t rhs_fact = fact_i64(2 * e + 1);
        require_cond(four_pow <= central, "central binomial scaled lower bound failed");
        require_cond(lhs_fact <= rhs_fact, "factorial sieve lower bound failed");

        int64_t lcm_half = lcm_range_i64(e + 1, 2 * e + 1);
        int64_t lcm_full = lcm_range_i64(1, 2 * e + 1);
        require_cond(lcm_half == lcm_full, "half-range lcm equality failed");
        require_cond(lcm_half >= four_pow, "Nair lcm >= 4^e lower bound failed");
        require_cond((lcm_half % central) == 0, "Nair central divisibility failed");

        int64_t bsum = beta_sum_i64(e, e, lcm_half);
        require_cond(checked_mul(central, bsum) == lcm_half, "Nair cleared beta identity failed");

        int64_t u1 = 0, v1 = 0;
        int64_t g1 = nat_egcd_i64(e + 1, 2 * e + 1, &u1, &v1);
        require_cond(
            checked_add(checked_mul(u1, e + 1), checked_mul(v1, 2 * e + 1)) == g1,
            "Bezout identity 1 failed"
        );
        require_cond(((e + 1) % g1) == 0 && ((2 * e + 1) % g1) == 0, "gcd divisibility 1 failed");

        int64_t u2 = 0, v2 = 0;
        int64_t g2 = nat_egcd_i64(2 * e + 1, lcm_half, &u2, &v2);
        require_cond(
            checked_add(checked_mul(u2, 2 * e + 1), checked_mul(v2, lcm_half)) == g2,
            "Bezout identity 2 failed"
        );
        require_cond(g2 == 2 * e + 1, "2e+1 must divide lcm_half");

        int64_t witness_q = 0;
        if (e == 0) {
            int64_t dummy = 0;
            require_cond(!find_sieve_modulus_i64(0, 5, 5, &dummy), "equal numbers produced separator");
        } else {
            int64_t x1 = 1000000 + e;
            int64_t y1 = x1 + (four_pow - 1);
            require_cond(nat_dist_i64(x1, y1) < four_pow, "sieve witness distance bound failed");
            int64_t q1 = 0;
            require_cond(find_sieve_modulus_i64(e, x1, y1, &q1), "sieve separator missing for witness 1");
            require_cond(q1 >= e + 1 && q1 <= 2 * e + 1, "sieve separator out of bounds");
            require_cond((x1 % q1) != (y1 % q1), "sieve separator failed residue separation");

            int64_t x2 = 17;
            int64_t y2 = 17 + (four_pow / 2);
            int64_t q2 = 0;
            require_cond(find_sieve_modulus_i64(e, x2, y2, &q2), "sieve separator missing for witness 2");
            require_cond(q2 >= e + 1 && q2 <= 2 * e + 1, "sieve separator 2 out of bounds");
            require_cond((x2 % q2) != (y2 % q2), "sieve separator 2 failed residue separation");
            witness_q = q1;
        }

        rows[e][0] = e;
        rows[e][1] = four_pow;
        rows[e][2] = central;
        rows[e][3] = lcm_half;
        rows[e][4] = bsum;
        rows[e][5] = lhs_fact;
        rows[e][6] = rhs_fact;
        rows[e][7] = witness_q;
    }
}

static void build_lagrange_moments(int64_t rows[4][8]) {
    const SchmittParams params[4] = {
        {-1, 2, 1},
        {0, 3, 2},
        {-2, 2, 2},
        {0, 4, 3},
    };
    const int64_t lens[4] = {5, 6, 7, 8};
    const int64_t streams[4][8] = {
        {0, 3, 1, -2, 2, 0, 0, 0},
        {3, 0, -1, -2, 4, 1, 0, 0},
        {2, -3, -3, 1, 3, 0, 3, 0},
        {5, 2, 1, 0, -1, 4, 4, 4},
    };
    const SchmittState init_state = {false, 0};

    for (int64_t idx = 0; idx < 4; ++idx) {
        int64_t length = lens[idx];
        require_cond(length >= 4 && length <= 8, "lagrange trace length out of bounds");
        bool bs[16] = {false};
        int64_t sw_count = 0;
        (void)schmitt_run(params[idx], init_state, streams[idx], length, bs, NULL, &sw_count);

        int64_t moments[16] = {0};
        for (int64_t k = 0; k < length; ++k) {
            moments[k] = rank_moment_i64(k, bs, length);
        }
        int64_t count_true = 0;
        for (int64_t i = 0; i < length; ++i) {
            if (bs[i]) {
                count_true = count_true + 1;
            }
        }
        require_cond(moments[0] == count_true, "zeroth rank moment mismatch");

        int64_t bits_mask = 0;
        for (int64_t m = 0; m < length; ++m) {
            int64_t cs[16] = {0};
            int64_t clen = lagrange_coeffs_i64(length, m, cs, 16);
            require_cond(clen == length, "Lagrange coefficient length mismatch");
            int64_t denom = checked_mul(
                alt_sign_i64(length - 1 - m),
                checked_mul(fact_i64(m), fact_i64(length - 1 - m))
            );
            for (int64_t j = 0; j < length; ++j) {
                int64_t ev = eval_poly_i64(cs, clen, j);
                int64_t expected_ev = (j == m) ? denom : 0;
                require_cond(ev == expected_ev, "Lagrange cleared Kronecker indicator failed");
            }
            int64_t linear_comb = 0;
            for (int64_t k = 0; k < length; ++k) {
                linear_comb = checked_add(linear_comb, checked_mul(cs[k], moments[k]));
            }
            int64_t tsum = poly_trace_sum_i64(cs, clen, bs, length);
            require_cond(linear_comb == tsum, "polyTraceSum linear moment identity failed");
            int64_t expected_bit = bs[m] ? denom : 0;
            require_cond(linear_comb == expected_bit, "rank moment bit recovery failed");
            if (bs[m]) {
                bits_mask = checked_add(bits_mask, pow_i64(2, m));
            }
        }

        rows[idx][0] = length;
        rows[idx][1] = count_true;
        rows[idx][2] = moments[0];
        rows[idx][3] = moments[1];
        rows[idx][4] = moments[2];
        rows[idx][5] = moments[3];
        rows[idx][6] = bits_mask;
        rows[idx][7] = 1;
    }

    const int64_t interp_l = 6;
    int64_t f_vals[6];
    for (int64_t i = 0; i < interp_l; ++i) {
        f_vals[i] = 2 * i * i - 3 * i + 5;
    }
    int64_t fact_lm1 = fact_i64(interp_l - 1);
    for (int64_t k = 0; k < interp_l; ++k) {
        int64_t lhs = checked_mul(fact_lm1, f_vals[k]);
        int64_t rhs = 0;
        for (int64_t m = 0; m < interp_l; ++m) {
            int64_t cs[16];
            int64_t clen = lagrange_coeffs_i64(interp_l, m, cs, 16);
            int64_t weight = checked_mul(alt_sign_i64(interp_l - 1 - m), binom_i64(interp_l - 1, m));
            int64_t term = checked_mul(checked_mul(weight, f_vals[m]), eval_poly_i64(cs, clen, k));
            rhs = checked_add(rhs, term);
        }
        require_cond(lhs == rhs, "Lagrange factorial interpolation failed");
    }
}

static void build_presburger_census(int64_t rows[4][7]) {
    const int64_t caps[4] = {0, 3, 4, 5};
    const int64_t mods[4] = {3, 4, 5, 6};

    for (int64_t g = 0; g < 4; ++g) {
        int64_t cap = caps[g];
        int64_t mod = mods[g];
        require_cond(cap >= 0 && mod > 0 && cap + mod <= 32, "presburger seen buffer overflow");
        bool seen[32];
        for (int64_t i = 0; i < 32; ++i) {
            seen[i] = false;
        }
        int64_t distinct_keys = 0;
        for (int64_t a = 0; a < cap + mod + 10; ++a) {
            int64_t ka = presburger_key_i64(cap, mod, a);
            require_cond(ka >= 0 && ka < cap + mod, "presburger_key exceeded cap + mod");
            if (!seen[ka]) {
                seen[ka] = true;
                distinct_keys = distinct_keys + 1;
            }
        }
        require_cond(distinct_keys == cap + mod, "presburger_key not surjective");

        int64_t pairs_checked = 0;
        int64_t alike_pairs = 0;
        for (int64_t a = 0; a < 25; ++a) {
            int64_t ka = presburger_key_i64(cap, mod, a);
            for (int64_t b = 0; b < 25; ++b) {
                int64_t kb = presburger_key_i64(cap, mod, b);
                bool pa = presburger_alike_i64(cap, mod, a, b);
                require_cond(pa == (ka == kb), "PresburgerAlike key bijection failed");
                pairs_checked = pairs_checked + 1;
                if (pa) {
                    alike_pairs = alike_pairs + 1;
                }
            }
        }

        int64_t add_checks = 0;
        int64_t mul_checks = 0;
        for (int64_t a1 = 0; a1 < 13; ++a1) {
            for (int64_t b1 = 0; b1 < 13; ++b1) {
                if (!presburger_alike_i64(cap, mod, a1, b1)) {
                    continue;
                }
                for (int64_t c = 0; c < 5; ++c) {
                    require_cond(
                        presburger_alike_i64(cap, mod, c * a1, c * b1),
                        "Presburger multiplication congruence failed"
                    );
                    mul_checks = mul_checks + 1;
                }
                for (int64_t d = 1; d <= mod; ++d) {
                    if ((mod % d) == 0) {
                        require_cond(
                            presburger_alike_i64(cap, d, a1, b1),
                            "Presburger divisor coarsening failed"
                        );
                    }
                }
                for (int64_t a2 = 0; a2 < 13; ++a2) {
                    for (int64_t b2 = 0; b2 < 13; ++b2) {
                        if (presburger_alike_i64(cap, mod, a2, b2)) {
                            require_cond(
                                presburger_alike_i64(cap, mod, a1 + a2, b1 + b2),
                                "Presburger addition congruence failed"
                            );
                            add_checks = add_checks + 1;
                        }
                    }
                }
            }
        }

        rows[g][0] = cap;
        rows[g][1] = mod;
        rows[g][2] = distinct_keys;
        rows[g][3] = pairs_checked;
        rows[g][4] = alike_pairs;
        rows[g][5] = add_checks;
        rows[g][6] = mul_checks;
    }
}

static void build_schmitt_chatter(int64_t rows[30][10]) {
    const SchmittParams param_grid[6] = {
        {-2, 3, 1},
        {-1, 2, 2},
        {0, 1, 1},
        {0, 4, 3},
        {-5, 5, 4},
        {1, 7, 5},
    };
    const int64_t horizons[5] = {1, 2, 5, 11, 20};
    const SchmittState init_state = {false, 0};

    int64_t row_idx = 0;
    for (int64_t pi = 0; pi < 6; ++pi) {
        SchmittParams p = param_grid[pi];
        require_cond(valid_params(p), "invalid Schmitt parameters");
        int64_t lo = p.theta_low;
        int64_t hi = p.theta_high;
        int64_t dwell = p.dwell;
        int64_t mid = lo + ((hi - lo) / 2);

        for (int64_t hi_idx = 0; hi_idx < 5; ++hi_idx) {
            int64_t horizon = horizons[hi_idx];
            require_cond(horizon >= 1 && horizon <= 32, "chatter horizon buffer overflow");
            int64_t witness[32];
            bool outs[32];
            int64_t sw[32];
            int64_t sw_count = 0;

            chatter_witness(p, horizon, witness);
            SchmittState final_state = schmitt_run(p, init_state, witness, horizon, outs, sw, &sw_count);
            require_cond(final_state.cooldown < dwell, "cooldown out of range");
            verify_dwell_safety(sw, sw_count, dwell);

            int64_t expected_max = (horizon + dwell - 1) / dwell;
            require_cond(sw_count == expected_max, "chatter witness not tight");
            require_cond(checked_mul(sw_count, dwell) <= horizon + dwell - 1, "chatter bound violated");

            int64_t adv_streams[6][32];
            for (int64_t i = 0; i < horizon; ++i) {
                adv_streams[0][i] = ((i % 2) == 0) ? hi : lo;
                adv_streams[1][i] = ((i % 3) == 0) ? hi : mid;
                adv_streams[2][i] = hi;
                adv_streams[3][i] = lo;
                adv_streams[4][i] = ((i % 4) == 3) ? (lo - 1) : (hi + 1);
                adv_streams[5][i] = ((i % 2) == 1) ? mid : (((i % 4) == 0) ? hi : lo);
            }
            int64_t max_adv = 0;
            for (int64_t a = 0; a < 6; ++a) {
                bool adv_outs[32];
                int64_t adv_sw[32];
                int64_t adv_sw_count = 0;
                SchmittState adv_final = schmitt_run(
                    p, init_state, adv_streams[a], horizon, adv_outs, adv_sw, &adv_sw_count
                );
                require_cond(adv_final.cooldown < dwell, "adversarial cooldown out of range");
                verify_dwell_safety(adv_sw, adv_sw_count, dwell);
                require_cond(adv_sw_count <= expected_max, "adversarial chatter bound exceeded");
                if (adv_sw_count > max_adv) {
                    max_adv = adv_sw_count;
                }
            }

            int64_t count_true = 0;
            for (int64_t i = 0; i < horizon; ++i) {
                if (outs[i]) {
                    count_true = count_true + 1;
                }
            }
            rows[row_idx][0] = lo;
            rows[row_idx][1] = hi;
            rows[row_idx][2] = dwell;
            rows[row_idx][3] = horizon;
            rows[row_idx][4] = sw_count;
            rows[row_idx][5] = expected_max;
            rows[row_idx][6] = count_true;
            rows[row_idx][7] = final_state.mode ? 1 : 0;
            rows[row_idx][8] = final_state.cooldown;
            rows[row_idx][9] = max_adv;
            row_idx = row_idx + 1;
        }
    }
}

static void build_schmitt_equivalence(int64_t rows[8][8]) {
    const SchmittParams param_grid[8] = {
        {0, 1, 1},
        {0, 2, 1},
        {0, 1, 2},
        {0, 2, 2},
        {-1, 2, 2},
        {0, 3, 3},
        {-2, 3, 2},
        {1, 4, 3},
    };
    const SchmittState init_state = {false, 0};

    for (int64_t i1 = 0; i1 < 8; ++i1) {
        SchmittParams p1 = param_grid[i1];
        require_cond(valid_params(p1), "invalid p1");
        int64_t lo1 = p1.theta_low;
        int64_t hi1 = p1.theta_high;
        int64_t d1 = p1.dwell;
        int64_t max_sep_len = 0;
        int64_t distinguished_others = 0;

        for (int64_t i2 = 0; i2 < 8; ++i2) {
            SchmittParams p2 = param_grid[i2];
            require_cond(valid_params(p2), "invalid p2");
            int64_t d_min = (d1 <= p2.dwell) ? d1 : p2.dwell;
            int64_t lo_min = (lo1 <= p2.theta_low) ? lo1 : p2.theta_low;

            int64_t witnesses[6][16];
            int64_t wlens[6];
            require_cond(d1 + 1 <= 16 && p2.dwell + 1 <= 16, "canonical witness buffer overflow");
            witnesses[0][0] = hi1;
            wlens[0] = 1;
            witnesses[1][0] = p2.theta_high;
            wlens[1] = 1;
            for (int64_t k = 0; k < d1; ++k) {
                witnesses[2][k] = hi1;
                witnesses[4][k] = hi1;
                witnesses[5][k] = hi1;
            }
            witnesses[2][d1] = lo_min;
            wlens[2] = d1 + 1;
            witnesses[4][d1] = p2.theta_low;
            wlens[4] = d1 + 1;
            witnesses[5][d1] = lo1;
            wlens[5] = d1 + 1;
            for (int64_t k = 0; k < p2.dwell; ++k) {
                witnesses[3][k] = p2.theta_high;
            }
            witnesses[3][p2.dwell] = lo_min;
            wlens[3] = p2.dwell + 1;

            int64_t sep[16];
            int64_t sep_len = 0;
            bool has_sep = find_separator(p1, p2, sep, 16, &sep_len);

            if (params_equal(p1, p2)) {
                require_cond(!has_sep, "identical parameters produced separator");
                for (int64_t w = 0; w < 6; ++w) {
                    bool o1[16], o2[16];
                    (void)schmitt_run(p1, init_state, witnesses[w], wlens[w], o1, NULL, NULL);
                    (void)schmitt_run(p2, init_state, witnesses[w], wlens[w], o2, NULL, NULL);
                    require_cond(outs_equal_bool(o1, o2, wlens[w]), "identical params diverged");
                }
            } else {
                require_cond(has_sep, "distinct parameters missing separator");
                require_cond(sep_len <= d_min + 1, "separator exceeds min-dwell + 1");
                bool o1[16], o2[16];
                (void)schmitt_run(p1, init_state, sep, sep_len, o1, NULL, NULL);
                (void)schmitt_run(p2, init_state, sep, sep_len, o2, NULL, NULL);
                require_cond(!outs_equal_bool(o1, o2, sep_len), "separator failed to distinguish");
                bool in_suite = false;
                for (int64_t w = 0; w < 6; ++w) {
                    if (words_equal_i64(sep, sep_len, witnesses[w], wlens[w])) {
                        in_suite = true;
                        break;
                    }
                }
                require_cond(in_suite, "separator absent from canonical witness suite");
                distinguished_others = distinguished_others + 1;
                if (sep_len > max_sep_len) {
                    max_sep_len = sep_len;
                }
            }
        }

        SchmittState reachable[16];
        require_cond(2 * d1 <= 16, "reachable state buffer overflow");
        int64_t nreach = 0;
        for (int64_t m = 0; m < 2; ++m) {
            for (int64_t c = 0; c < d1; ++c) {
                reachable[nreach].mode = (m == 1);
                reachable[nreach].cooldown = c;
                nreach = nreach + 1;
            }
        }
        for (int64_t r = 0; r < nreach; ++r) {
            int64_t rw[16];
            int64_t rlen = 0;
            bool m = reachable[r].mode;
            int64_t c = reachable[r].cooldown;
            if (!m && c == 0) {
                rlen = 0;
            } else if (m) {
                rlen = d1 - c;
                for (int64_t k = 0; k < rlen; ++k) {
                    rw[k] = hi1;
                }
            } else {
                require_cond(2 * d1 - c <= 16, "reachability witness buffer overflow");
                for (int64_t k = 0; k < d1; ++k) {
                    rw[k] = hi1;
                }
                for (int64_t k = 0; k < d1 - c; ++k) {
                    rw[d1 + k] = lo1;
                }
                rlen = 2 * d1 - c;
            }
            SchmittState st = schmitt_run(p1, init_state, rw, rlen, NULL, NULL, NULL);
            require_cond(st.mode == m && st.cooldown == c, "reachable state witness failed");
        }

        int64_t sync_len = 2 * d1 - 1;
        require_cond(sync_len >= 1 && sync_len <= 16, "sync buffer overflow");
        int64_t reset_low[16];
        int64_t reset_high[16];
        for (int64_t k = 0; k < sync_len; ++k) {
            reset_low[k] = lo1;
            reset_high[k] = hi1;
        }
        for (int64_t r = 0; r < nreach; ++r) {
            SchmittState st_lo = schmitt_run(p1, reachable[r], reset_low, sync_len, NULL, NULL, NULL);
            SchmittState st_hi = schmitt_run(p1, reachable[r], reset_high, sync_len, NULL, NULL, NULL);
            require_cond(!st_lo.mode && st_lo.cooldown == 0, "reset_low failed");
            require_cond(st_hi.mode && st_hi.cooldown == 0, "reset_high failed");
        }

        int64_t deadband_width = hi1 - lo1 - 1;
        if (deadband_width >= 1) {
            int64_t db_word[4];
            for (int64_t i = 0; i < 4; ++i) {
                db_word[i] = lo1 + 1 + (i % deadband_width);
            }
            for (int64_t m = 0; m < 2; ++m) {
                SchmittState st0 = {m == 1, 0};
                bool db_outs[4];
                int64_t db_sw = 0;
                SchmittState st1 = schmitt_run(p1, st0, db_word, 4, db_outs, NULL, &db_sw);
                require_cond(st1.mode == st0.mode && st1.cooldown == 0, "deadband altered state");
                require_cond(db_sw == 0, "deadband triggered switch");
                for (int64_t i = 0; i < 4; ++i) {
                    require_cond(db_outs[i] == st0.mode, "deadband output mismatch");
                }
            }
        }

        int64_t minimal_states = 0;
        if (hi1 == lo1 + 1 && d1 == 1) {
            for (int64_t x = lo1 - 2; x <= hi1 + 2; ++x) {
                SchmittState sf = schmitt_step(p1, (SchmittState){false, 0}, x);
                SchmittState st = schmitt_step(p1, (SchmittState){true, 0}, x);
                require_cond(sf.mode == st.mode && sf.cooldown == st.cooldown, "stateless collapse failed");
                require_cond(sf.mode == (x >= hi1), "stateless threshold output mismatch");
            }
            minimal_states = 1;
        } else {
            int64_t probes[16][16];
            int64_t plens[16];
            require_cond(d1 + 1 <= 16 && 2 * d1 + 5 <= 16, "probe table buffer overflow");
            int64_t nprobes = 0;
            probes[nprobes][0] = lo1;
            probes[nprobes][1] = hi1;
            plens[nprobes++] = 2;
            probes[nprobes][0] = hi1;
            probes[nprobes][1] = lo1;
            plens[nprobes++] = 2;
            for (int64_t k = 1; k <= d1 + 1; ++k) {
                for (int64_t t = 0; t < k; ++t) {
                    probes[nprobes][t] = lo1;
                }
                plens[nprobes++] = k;
                for (int64_t t = 0; t < k; ++t) {
                    probes[nprobes][t] = hi1;
                }
                plens[nprobes++] = k;
            }
            if (deadband_width >= 1) {
                probes[nprobes][0] = lo1 + 1;
                plens[nprobes++] = 1;
            }
            for (int64_t a = 0; a < nreach; ++a) {
                for (int64_t b = a + 1; b < nreach; ++b) {
                    bool separated = false;
                    for (int64_t p_idx = 0; p_idx < nprobes; ++p_idx) {
                        bool oa[16], ob[16];
                        (void)schmitt_run(p1, reachable[a], probes[p_idx], plens[p_idx], oa, NULL, NULL);
                        (void)schmitt_run(p1, reachable[b], probes[p_idx], plens[p_idx], ob, NULL, NULL);
                        if (!outs_equal_bool(oa, ob, plens[p_idx])) {
                            separated = true;
                            break;
                        }
                    }
                    require_cond(separated, "distinct reachable states not separated");
                }
            }
            minimal_states = 2 * d1;
        }

        rows[i1][0] = lo1;
        rows[i1][1] = hi1;
        rows[i1][2] = d1;
        rows[i1][3] = minimal_states;
        rows[i1][4] = sync_len;
        rows[i1][5] = distinguished_others;
        rows[i1][6] = max_sep_len;
        rows[i1][7] = deadband_width;
    }
}

static void build_schmitt_periodic(int64_t rows[16][8]) {
    const SchmittParams param_grid[4] = {
        {-1, 2, 1},
        {0, 3, 2},
        {-2, 4, 3},
        {1, 5, 4},
    };
    const int64_t reps[4] = {1, 2, 3, 5};
    const SchmittState init_state = {false, 0};

    int64_t row_idx = 0;
    for (int64_t pi = 0; pi < 4; ++pi) {
        SchmittParams p = param_grid[pi];
        int64_t period = 2 * p.dwell;
        require_cond(period >= 2 && period <= 16, "canonical cycle buffer overflow");
        int64_t cyc[16];
        for (int64_t i = 0; i < p.dwell; ++i) {
            cyc[i] = p.theta_high;
            cyc[p.dwell + i] = p.theta_low;
        }
        bool outs_cyc[16];
        int64_t sw_cyc = 0;
        SchmittState st_cyc = schmitt_run(p, init_state, cyc, period, outs_cyc, NULL, &sw_cyc);
        require_cond(!st_cyc.mode && st_cyc.cooldown == 0, "canonical cycle did not return to init");
        require_cond(sw_cyc == 2, "canonical cycle switch count mismatch");

        for (int64_t ri = 0; ri < 4; ++ri) {
            int64_t k = reps[ri];
            int64_t total_len = k * period;
            require_cond(total_len >= 1 && total_len <= 64, "rep_word buffer overflow");
            int64_t rep_word[64];
            for (int64_t r = 0; r < k; ++r) {
                for (int64_t i = 0; i < period; ++i) {
                    rep_word[r * period + i] = cyc[i];
                }
            }
            bool outs_k[64];
            int64_t sw_k = 0;
            SchmittState st_k = schmitt_run(p, init_state, rep_word, total_len, outs_k, NULL, &sw_k);
            require_cond(!st_k.mode && st_k.cooldown == 0, "repeated cycle did not return to init");
            require_cond(sw_k == 2 * k, "repeated cycle switch scaling failed");
            for (int64_t i = 0; i < total_len; ++i) {
                require_cond(outs_k[i] == outs_cyc[i % period], "repeated cycle output not periodic");
            }
            for (int64_t i = 0; i < total_len - period; ++i) {
                require_cond(outs_k[i + period] == outs_k[i], "periodic index shift failed");
            }

            if (k >= 4) {
                int64_t k2 = k + 3;
                require_cond(k2 * period <= 80, "rep_word2 buffer overflow");
                int64_t rep_word2[80];
                for (int64_t r = 0; r < k2; ++r) {
                    for (int64_t i = 0; i < period; ++i) {
                        rep_word2[r * period + i] = cyc[i];
                    }
                }
                int64_t sw_shifted = 0;
                (void)schmitt_run(p, init_state, rep_word2, k2 * period, NULL, NULL, &sw_shifted);
                require_cond(presburger_alike_i64(4, 3, k, k2), "Presburger premise failed");
                require_cond(presburger_alike_i64(4, 3, sw_k, sw_shifted), "Presburger switch transfer failed");
            }

            int64_t count_true = 0;
            for (int64_t i = 0; i < total_len; ++i) {
                if (outs_k[i]) {
                    count_true = count_true + 1;
                }
            }
            rows[row_idx][0] = p.theta_low;
            rows[row_idx][1] = p.theta_high;
            rows[row_idx][2] = p.dwell;
            rows[row_idx][3] = k;
            rows[row_idx][4] = total_len;
            rows[row_idx][5] = sw_k;
            rows[row_idx][6] = count_true;
            rows[row_idx][7] = presburger_key_i64(4, 3, sw_k);
            row_idx = row_idx + 1;
        }
    }
}

static void build_unipotent(int64_t diff_rows[5][6], int64_t lift_rows[8][6]) {
    const int64_t poly_lens[5] = {1, 2, 3, 4, 5};
    const int64_t polys[5][5] = {
        {7, 0, 0, 0, 0},
        {3, -2, 0, 0, 0},
        {1, -4, 5, 0, 0},
        {-2, 3, -1, 2, 0},
        {5, -1, 2, -3, 1},
    };

    for (int64_t pi = 0; pi < 5; ++pi) {
        int64_t length = poly_lens[pi];
        int64_t deg = length - 1;
        require_cond(length >= 1 && length <= 5 && deg >= 0 && deg < 8, "poly buffer overflow");
        int64_t vals[16];
        for (int64_t n = 0; n < 16; ++n) {
            vals[n] = eval_poly_i64(polys[pi], length, n);
        }
        for (int64_t n = 0; n < 6; ++n) {
            int64_t vanish = fwd_diff_iter_i64(length, vals, n);
            require_cond(vanish == 0, "forward difference did not vanish at degree + 1");
            int64_t lead = fwd_diff_iter_i64(deg, vals, n);
            require_cond(lead == checked_mul(polys[pi][deg], fact_i64(deg)), "leading diff mismatch");
        }
        int64_t diffs_at_zero[8] = {0};
        for (int64_t k = 0; k < length; ++k) {
            diffs_at_zero[k] = fwd_diff_iter_i64(k, vals, 0);
        }
        int64_t newton_at_7 = 0;
        for (int64_t n = 0; n < 11; ++n) {
            int64_t ng = 0;
            for (int64_t k = 0; k < length; ++k) {
                ng = checked_add(ng, checked_mul(binom_i64(n, k), diffs_at_zero[k]));
            }
            require_cond(ng == vals[n], "Newton-Gregory recovery mismatch");
            if (n == 7) {
                newton_at_7 = ng;
            }
        }
        int64_t fp_vals[12];
        for (int64_t n = 0; n < 12; ++n) {
            fp_vals[n] = fall_pow_i64(n, deg);
            require_cond(
                fp_vals[n] == checked_mul(fact_i64(deg), binom_i64(n, deg)),
                "falling-factorial binomial identity mismatch"
            );
        }
        require_cond(fwd_diff_iter_i64(deg, fp_vals, 0) == fact_i64(deg), "fallPow self diff mismatch");
        require_cond(fwd_diff_iter_i64(length, fp_vals, 0) == 0, "fallPow vanish mismatch");

        diff_rows[pi][0] = deg;
        diff_rows[pi][1] = polys[pi][deg];
        diff_rows[pi][2] = diffs_at_zero[deg];
        diff_rows[pi][3] = fwd_diff_iter_i64(length, vals, 0);
        diff_rows[pi][4] = vals[7];
        diff_rows[pi][5] = newton_at_7;
    }

    const int64_t lift_x[8] = {2, 2, 2, -2, 3, 3, -3, 4};
    const int64_t lift_h[8] = {1, 2, 3, 2, 2, 3, 2, 2};
    const int64_t test_mods[4] = {2, 3, 5, 7};

    for (int64_t i = 0; i < 8; ++i) {
        int64_t x = lift_x[i];
        int64_t h = lift_h[i];
        int64_t u = unipotent_lift_i64(x, h);
        int64_t residual = checked_mul(u, checked_sub(1, u));
        int64_t base_pow = pow_i64(checked_mul(x, checked_sub(1, x)), h);
        int64_t cofactor = checked_mul(
            geom_sum_i64(checked_sub(1, pow_i64(x, h)), h),
            pow_i64(geom_sum_i64(x, h), h)
        );
        require_cond(residual == checked_mul(base_pow, cofactor), "unipotent lift amplification failed");
        for (int64_t mi = 0; mi < 4; ++mi) {
            int64_t m = test_mods[mi];
            if ((checked_mul(x, checked_sub(1, x)) % m) == 0) {
                require_cond((checked_sub(u, x) % m) == 0, "unipotent lift congruence mod m failed");
                require_cond((residual % pow_i64(m, h)) == 0, "unipotent lift mod m^h failed");
            }
        }
        lift_rows[i][0] = x;
        lift_rows[i][1] = h;
        lift_rows[i][2] = u;
        lift_rows[i][3] = residual;
        lift_rows[i][4] = base_pow;
        lift_rows[i][5] = cofactor;
    }
}

int main(int argc, char **argv) {
    const char *out_path = NULL;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
            out_path = argv[i + 1];
            i = i + 1;
        } else {
            fprintf(stderr, "usage: %s [--out PATH]\n", argv[0]);
            return 2;
        }
    }

    int64_t sieve_rows[10][8];
    int64_t lagrange_rows[4][8];
    int64_t presburger_rows[4][7];
    int64_t chatter_rows[30][10];
    int64_t equiv_rows[8][8];
    int64_t periodic_rows[16][8];
    int64_t diff_rows[5][6];
    int64_t lift_rows[8][6];

    build_factorial_sieve(sieve_rows);
    build_lagrange_moments(lagrange_rows);
    build_presburger_census(presburger_rows);
    build_schmitt_chatter(chatter_rows);
    build_schmitt_equivalence(equiv_rows);
    build_schmitt_periodic(periodic_rows);
    build_unipotent(diff_rows, lift_rows);

    FILE *fp = stdout;
    if (out_path != NULL) {
        fp = fopen(out_path, "wb");
        if (fp == NULL) {
            die("failed to open output file");
        }
    }

    fprintf(fp, "{\n");
    fprintf(fp, "  \"all_pass\": true,\n");
    print_matrix(fp, "factorial_sieve", &sieve_rows[0][0], 10, 8, true);
    print_matrix(fp, "lagrange_moments", &lagrange_rows[0][0], 4, 8, true);
    print_matrix(fp, "presburger_census", &presburger_rows[0][0], 4, 7, true);
    fprintf(fp, "  \"schema\": \"order1-periodic-trace-schmitt-v1\",\n");
    print_matrix(fp, "schmitt_chatter", &chatter_rows[0][0], 30, 10, true);
    print_matrix(fp, "schmitt_equivalence", &equiv_rows[0][0], 8, 8, true);
    print_matrix(fp, "schmitt_periodic", &periodic_rows[0][0], 16, 8, true);
    print_matrix(fp, "unipotent_diffs", &diff_rows[0][0], 5, 6, true);
    print_matrix(fp, "unipotent_lifts", &lift_rows[0][0], 8, 6, false);
    fprintf(fp, "}\n");

    if (ferror(fp) != 0) {
        die("write error");
    }
    if (out_path != NULL && fclose(fp) != 0) {
        die("close error");
    }
    return 0;
}
