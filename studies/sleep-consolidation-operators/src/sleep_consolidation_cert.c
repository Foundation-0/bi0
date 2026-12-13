/* ISO C11. Inputs are bounded witness grids. No external certificate is read. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef long long Z;

enum site {
    BASE, PROTECTED, CLUTTER, UNIFORM, REFERENCE, CURVATURE, SQUARE,
    MAJORITY, HEBB, OVERLAP, BASELINE, PENALTY, UPDATE, SCORE, MARGIN,
    SLOW, SPINDLE, RIPPLE, SLOT, GATE, BURST, WAKE, CLEARANCE, DENOMINATOR,
    AWAKE, PUSHTHROUGH, DREAM_NUM, DREAM_DEN, RIDGE_REGIME, END
};
static int fault, variant;

static Z pick(int site, Z right, Z a, Z b, Z c, Z d)
{
    if (fault != site) return right;
    switch (variant) {
    case 1: return a;
    case 2: return b;
    case 3: return c;
    default: return d;
    }
}

static Z power(Z a, int k)
{
    Z x = 1;
    for (int i = 0; i < k; ++i) x *= a;
    return x;
}

static Z gcd(Z x, Z y)
{
    while (y) {
        Z r = x % y;
        x = y;
        y = r;
    }
    return x;
}

static void row(FILE *out, bool *first, const Z *values, size_t n)
{
    if (!out) return;
    fputs(*first ? "[" : ",\n[", out);
    *first = false;
    for (size_t i = 0; i < n; ++i)
        fprintf(out, "%s%lld", i ? "," : "", values[i]);
    fputc(']', out);
}

#define ROW(...) do { const Z data[] = {__VA_ARGS__}; \
    row(out, &first, data, sizeof data / sizeof *data); } while (0)
#define CHECK(test) do { if (!(test)) return false; } while (0)

static Z scaled(Z A, Z B, Z x, Z y)
{
    return pick(PROTECTED, B*x, A*x, x, -B*x, 0)
         + pick(CLUTTER, A*y, B*y, y, -A*y, 0);
}

static Z square(Z x)
{
    return pick(SQUARE, x*x, x, llabs(x), x*x*x, -x*x);
}

static bool shy(FILE *out)
{
    const Z t[] = {2,-1,0,0}, u[] = {0,0,8,-5}, h[] = {2,3,0,0};
    const int ratio[][2] = {{3,4},{1,2},{2,5}};
    bool first = true;
    for (int j = 0; j < 3; ++j) {
        Z a = ratio[j][0], b = ratio[j][1];
        for (int k = 1; k <= 3; k += 2) {
            Z A = power(a,k), B = power(b,k);
            Z loss[3] = {0}, before = 0, after = 0, peak = 0;
            for (int i = 0; i < 4; ++i) {
                Z w = t[i]+u[i], c = h[i];
                Z y = scaled(A,B,t[i],u[i]);
                Z predictions[3] = {
                    y, pick(UNIFORM,A*w,B*w,w,-A*w,0), i == 1 ? scaled(A,B,0,w) : y
                };
                Z ref = pick(REFERENCE,B*w,A*w,w,-B*w,0);
                for (int l = 0; l < 3; ++l) {
                    Z z = predictions[l]-ref;
                    loss[l] += pick(CURVATURE,c*z*z,z*z,c*z,-c*z*z,0);
                }
                before += B*B*square(w);
                after += square(y);
                if (llabs(y) > peak) peak = llabs(y);
                CHECK(y-B*w == (A-B)*u[i]);
            }
            CHECK(!loss[0] && loss[1] == 11*(B-A)*(B-A) && loss[2] == 3*(B-A)*(B-A));
            CHECK(before-after == 89*(B*B-A*A) && after == 5*B*B+89*A*A);
            CHECK(peak < 8*B);
            ROW(a,b,k,loss[0],loss[1],loss[2],before,after,peak);
        }
    }
    return true;
}

enum { DIM = 8 };

static Z projection(const Z *x, const Z *u, int n)
{
    Z sum = 0;
    for (int i = 0; i < n; ++i) {
        Z a = x[i], b = u[i];
        sum += pick(OVERLAP,a*b,a+b,a-b,a,-a*b);
    }
    return sum;
}

static Z rem_field(Z base, Z inner, Z bit, Z p, Z q)
{
    Z old = pick(BASELINE,q*base,p*base,base,-q*base,0);
    Z cost = pick(PENALTY,p*inner*bit,q*inner*bit,inner*bit,p*inner,p*bit);
    return pick(UPDATE,old-cost,old+cost,cost-old,old,-cost);
}

static bool rem(FILE *out)
{
    const int steps[][2] = {{1,3},{1,2},{2,3},{1,1},{3,2},{2,1},{5,2}};
    bool first = true;
    for (int n = 4; n <= DIM; n += 4) {
        Z v[5][DIM], matrix[DIM][DIM] = {{0}}, votes[DIM];
        Z *s = v[3], *orth = v[4];
        for (int i = 0; i < n; ++i) {
            v[0][i] = 1;
            v[1][i] = (i & 1) ? -1 : 1;
            v[2][i] = (i & 2) ? -1 : 1;
            Z z = votes[i] = 1+v[1][i]+v[2][i];
            s[i] = pick(MAJORITY,z > 0 ? 1 : -1,z,-z,1,-1);
            orth[i] = v[1][i]*v[2][i];
            CHECK(2*s[i] == z-orth[i]);
        }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                for (int k = 0; k < 3; ++k) {
                    Z a = v[k][i], b = v[k][j];
                    matrix[i][j] += pick(HEBB,a*b,a+b,a-b,a,-a*b);
                }
        /* One flipped bit, testing both signs of alignment and the tie. */
        Z probe[DIM];
        for (int i = 0; i < n; ++i) probe[i] = i == n-1 ? -1 : 1;
        Z overlap = projection(v[0],probe,n);
        for (int p = n-1; p <= n+1; ++p) {
            for (int i = 0; i < n; ++i) {
                Z margin = rem_field(n,overlap,probe[i],p,n-2);
                CHECK(margin == (n-2)*(n-p*probe[i]));
            }
        }
        for (int step = 0; step < 7; ++step) {
            Z p = steps[step][0], q = steps[step][1];
            Z score[4] = {0}, min[4], gain = 0;
            for (int k = 0; k < 5; ++k) {
                Z *x = v[k];
                Z inner = projection(x,s,n), cross = projection(x,orth,n);
                for (int i = 0; i < n; ++i) {
                    Z base = 0;
                    for (int j = 0; j < n; ++j) base += matrix[i][j]*x[j];
                    Z preserved = rem_field(base,cross,orth[i],p,q);
                    if (k == 4) {
                        gain -= x[i]*preserved;
                        continue;
                    }
                    if (k < 3) CHECK(preserved == n*q*x[i]);
                    Z y = rem_field(base,inner,s[i],p,q), a = x[i];
                    score[k] += pick(SCORE,a*y,a+y,a-y,y*y,-a*y);
                    Z margin = pick(MARGIN,a*y,y,-y,a,llabs(y));
                    if (i == 0 || margin < min[k]) min[k] = margin;
                    Z rhs = k == 3 ? q*s[i]*votes[i]-2*p : 2*q-p*a*s[i];
                    CHECK(2*margin == n*rhs);
                }
            }
            CHECK(gain == p*n*n && 2*min[3] == n*(q-2*p));
            for (int k = 0; k < 3; ++k) {
                CHECK(2*min[k] == n*(2*q-p));
                CHECK(4*score[k] == (4*q-p)*n*n);
            }
            Z gap = score[0]-score[3], div = gcd(gap,2*q);
            CHECK(4*gap == (q+3*p)*n*n);
            ROW(n,p,q,gain,score[0],score[3],min[0],min[1],min[2],min[3],gap/div,2*q/div);
        }
    }
    return true;
}

static bool pac(FILE *out)
{
    const int ratios[] = {2,3,4,6,8};
    bool first = true;
    for (int l = 0; l < 5; ++l) {
        int r = ratios[l], half = r*r;
        for (int K = 1; K <= 3; K += 2) {
            int T = 2*K*half;
            Z dc[3] = {0}, gram[DIM][DIM] = {{0}}, sums[DIM] = {0};
            Z cross[3] = {0};
            for (int t = 0; t < T; ++t) {
                int phase = t % (2*half), up = phase < half, j = t % half / r;
                Z f = 1-2*(t%2);
                Z slow = pick(SLOW,up ? 1 : -1,1,-1,up,phase <= half ? 1 : -1);
                Z mid = pick(SPINDLE,1-2*(t/r%2),1,-1,f,1-2*(j%2));
                Z fast = pick(RIPPLE,f,1,-1,-f,t%2);
                Z slot = pick(SLOT,j,t%r,(j+1)%r,phase/r,0);
                CHECK(slow == 1-2*(t/half%2) && mid == (t%(2*r) < r ? 1 : -1));
                CHECK(fast == f && slot == t/r%r);
                dc[0] += slow; dc[1] += mid; dc[2] += fast;
                cross[0] += slow*mid; cross[1] += slow*fast; cross[2] += mid*fast;
                Z x[DIM];
                for (int b = 0; b < r; ++b) {
                    Z gate = pick(GATE,up && slot == b,up,slot == b,up || slot == b,up && slot != b);
                    x[b] = pick(BURST,gate*fast,gate,fast,gate*mid,-gate*fast);
                    CHECK(x[b] == (phase/r == b ? f : 0));
                    sums[b] += x[b];
                }
                for (int i = 0; i < r; ++i)
                    for (int j2 = 0; j2 < r; ++j2) gram[i][j2] += x[i]*x[j2];
            }
            if (r%2 == 0)
                for (int i = 0; i < 3; ++i) CHECK(!dc[i] && !cross[i]);
            for (int i = 0; i < r; ++i) {
                if (r%2 == 0) CHECK(!sums[i]);
                for (int j = 0; j < r; ++j) CHECK(gram[i][j] == (i == j ? K*r : 0));
            }
            ROW(r,K,T,dc[0],dc[1],dc[2],cross[0],cross[1],cross[2],gram[0][0],gram[0][1],sums[0]);
        }
    }
    return true;
}

static bool gly(FILE *out)
{
    const int ratios[][3] = {{1,2,3},{2,5,6},{3,4,2}};
    bool first = true;
    for (int j = 0; j < 3; ++j) {
        Z p = ratios[j][0], q = ratios[j][1], d = ratios[j][2];
        Z init[] = {0,p*d/(q-p),11};
        for (int i = 0; i < 3; ++i) {
            Z x = init[i], num = x, den = 1, awake = x;
            for (int k = 0; k <= 6; ++k) {
                CHECK(den == power(q,k) && awake == x+k*d);
                CHECK((q-p)*num == power(p,k)*((q-p)*x-p*d)+p*d*den);
                if (!x) {
                    CHECK(num >= 0 && (q-p)*(num+d*den) < q*d*den);
                    if (k == p+1) CHECK((q-p)*awake > p*d);
                }
                ROW(p,q,d,x,k,num,den,awake);
                Z load = pick(WAKE,d*den,d,d+den,den,-d*den);
                Z next = pick(CLEARANCE,p*(num+load),p*num+load,q*(num+load),p*num-load,p*load);
                if (!x) CHECK(next > q*num);
                num = next;
                den = pick(DENOMINATOR,den*q,den*p,den+q,q,den*(q-p));
                awake = pick(AWAKE,awake+d,awake-d,d,awake*d,awake+1);
            }
        }
    }
    return true;
}

static bool dreaming(FILE *out)
{
    const Z n = 4;
    const Z gbar[2][4] = {{1,1,1,1},{1,1,1,-1}};
    Z kmat[2][2] = {{0}}, gmat[4][4] = {{0}};
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            for (int c = 0; c < 4; ++c) kmat[i][j] += gbar[i][c]*gbar[j][c];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int r = 0; r < 2; ++r) gmat[i][j] += gbar[r][i]*gbar[r][j];

    const Z probes[4][4] = {{2,2,2,0},{0,0,0,2},{1,-1,0,0},{1,2,-1,3}};
    for (int i = 0; i < 4; ++i) {
        Z s0 = 0, s1 = 0, s2 = 0;
        for (int j = 0; j < 4; ++j) {
            s0 += gmat[i][j]*probes[0][j];
            s1 += gmat[i][j]*probes[1][j];
            s2 += gmat[i][j]*probes[2][j];
        }
        CHECK(s0 == 6*probes[0][i] && s1 == 2*probes[1][i] && s2 == 0);
    }

    const int depths[][2] = {{1,2},{1,1},{2,1},{4,1}};
    const Z lams[4] = {0,2,4,6};
    bool first = true, have_prev = false;
    Z prev_sn = 0, prev_sd = 1, prev_bn = 0, prev_bd = 1, prev_kn = 0, prev_kd = 1;

    for (int d = 0; d < 4; ++d) {
        Z tn = depths[d][0], td = depths[d][1];
        Z a00 = n*td + tn*kmat[0][0], a01 = tn*kmat[0][1];
        Z det_ap = a00*a00 - a01*a01;
        CHECK(det_ap == (n*td + 6*tn)*(n*td + 2*tn) && det_ap > 0);
        Z scale = n*(td + tn);

        for (int p = 0; p < 4; ++p) {
            const Z *x = probes[p];
            Z gx[4] = {0}, y[2] = {0}, ky[2] = {0}, lhs[2] = {0};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) gx[i] += gmat[i][j]*x[j];
            for (int r = 0; r < 2; ++r)
                for (int i = 0; i < 4; ++i) {
                    y[r] += gbar[r][i]*x[i];
                    lhs[r] += gbar[r][i]*(n*td*x[i] + tn*gx[i]);
                }
            for (int r = 0; r < 2; ++r) {
                for (int c = 0; c < 2; ++c) ky[r] += kmat[r][c]*y[c];
                Z rhs = pick(PUSHTHROUGH, n*td*y[r] + tn*ky[r],
                             n*tn*y[r] + td*ky[r], n*td*y[r] - tn*ky[r],
                             n*td*y[r], tn*ky[r]);
                CHECK(lhs[r] == rhs);
            }
            Z z0 = a00*y[0] - a01*y[1], z1 = -a01*y[0] + a00*y[1];
            Z w[4];
            for (int i = 0; i < 4; ++i) w[i] = scale*(gbar[0][i]*z0 + gbar[1][i]*z1);
            for (int i = 0; i < 4; ++i) {
                Z gw = 0;
                for (int j = 0; j < 4; ++j) gw += gmat[i][j]*w[j];
                CHECK(n*td*w[i] + tn*gw == det_ap*scale*gx[i]);
                if (p == 0) CHECK(w[i]*(n*td + 6*tn) == det_ap*scale*6*x[i]);
                else if (p == 1) CHECK(w[i]*(n*td + 2*tn) == det_ap*scale*2*x[i]);
                else if (p == 2) CHECK(w[i] == 0);
            }
        }

        Z nums[4], dens[4], rnums[4];
        for (int l = 0; l < 4; ++l) {
            Z lam = lams[l];
            Z num = pick(DREAM_NUM, n*(td+tn)*lam, n*(td-tn)*lam,
                         (td+tn)*lam, n*tn*lam, n*td*lam);
            Z den = pick(DREAM_DEN, n*td + tn*lam, n*tn + td*lam,
                         n*td - tn*lam, n*td, tn*lam);
            CHECK(den > 0);
            Z rraw = pick(RIDGE_REGIME, tn*lam, td*lam, n*td,
                          tn*lam + n*td, (tn+td)*lam);
            CHECK(rraw*(tn*lam + n*td) == tn*lam*den);
            CHECK(tn*num == n*(td+tn)*rraw);
            CHECK(num - n*den == n*td*(lam - n));
            if (lam == 0) CHECK(num == 0 && rraw == 0);
            else if (lam == n) CHECK(num == n*den);
            else if (lam > n) CHECK(n*den < num && num < lam*den);
            else CHECK(lam*den < num && num < n*den);
            if (tn*lam == n*td) CHECK(2*rraw == den);
            else if (tn*lam > n*td) {
                Z k = (tn*lam)/(n*td);
                CHECK(k*den <= (k+1)*rraw);
            } else if (lam > 0) {
                Z k = (n*td)/(tn*lam);
                CHECK((k+1)*rraw <= den);
            }
            nums[l] = num; dens[l] = den; rnums[l] = rraw;
        }
        for (int l = 0; l < 3; ++l)
            CHECK(nums[l]*dens[l+1] < nums[l+1]*dens[l]);
        Z kn = nums[3]*dens[1], kd = dens[3]*nums[1];
        CHECK(kd > 0 && kn < 3*kd);
        Z kg = gcd(llabs(kn), llabs(kd));
        kn /= kg; kd /= kg;
        if (have_prev) {
            CHECK(nums[3]*prev_sd < prev_sn*dens[3]);
            CHECK(nums[1]*prev_bd > prev_bn*dens[1]);
            CHECK(kn*prev_kd < prev_kn*kd);
        }
        prev_sn = nums[3]; prev_sd = dens[3];
        prev_bn = nums[1]; prev_bd = dens[1];
        prev_kn = kn; prev_kd = kd;
        have_prev = true;

        for (int l = 0; l < 4; ++l) {
            Z pg = gcd(llabs(nums[l]), dens[l]);
            Z rg = gcd(llabs(rnums[l]), dens[l]);
            ROW(n, tn, td, lams[l], nums[l], dens[l],
                nums[l]/pg, dens[l]/pg, rnums[l]/rg, dens[l]/rg, kn, kd);
        }
    }
    return true;
}

static bool evaluate(FILE *out)
{
    if (out) fputs("\"shy\":[",out);
    CHECK(shy(out));
    if (out) fputs("],\"rem\":[",out);
    CHECK(rem(out));
    if (out) fputs("],\"pac\":[",out);
    CHECK(pac(out));
    if (out) fputs("],\"glymphatic\":[",out);
    CHECK(gly(out));
    if (out) fputs("],\"dreaming\":[",out);
    CHECK(dreaming(out));
    if (out) fputs("]}\n",out);
    return true;
}

static int emit(const char *name)
{
    if (!evaluate(NULL)) {
        fputs("baseline failed\n",stderr);
        return EXIT_FAILURE;
    }
    int killed = 0;
    for (fault = BASE+1; fault < END; ++fault) {
        for (variant = 1; variant <= 4; ++variant) {
            if (evaluate(NULL)) {
                fprintf(stderr,"surviving mutation %d/%d\n",fault,variant);
                return EXIT_FAILURE;
            }
            ++killed;
        }
    }
    fault = BASE;
    FILE *out = fopen(name,"wb");
    if (!out) { perror(name); return EXIT_FAILURE; }
    fprintf(out,"{\"all_pass\":true,\"mutants_killed\":%d,\"mutants_total\":%d,",killed,4*(END-1));
    bool ok = evaluate(out) && !ferror(out);
    if (fclose(out) || !ok) return EXIT_FAILURE;
    return EXIT_SUCCESS;
}

/* One operation is a coordinate, a complete 8-bit field, or a paired tick.
   The checksum includes fields as well as flags so the work stays observable. */
static struct timespec stamp(void)
{
    struct timespec t;
    if (timespec_get(&t,TIME_UTC) != TIME_UTC) exit(EXIT_FAILURE);
    return t;
}

static void report(const char *label, struct timespec start, int count, Z sum)
{
    struct timespec end = stamp();
    double elapsed = difftime(end.tv_sec,start.tv_sec) + (end.tv_nsec-start.tv_nsec)*1e-9;
    if (elapsed <= 0) exit(EXIT_FAILURE);
    printf("%s  %.0f ops/sec  checksum=%lld\n",label,count/elapsed,sum);
}

static int bench(void)
{
    enum { STEPS = 12000000, TRIALS = 1000000 };
    Z checksum = 0;
    struct timespec start = stamp();
    for (int i = 0; i < STEPS; ++i) {
        Z value = (i*37 % 257)-128;
        Z t = (i & 3) ? 0 : value;
        Z y = scaled(3,4,t,value-t);
        checksum += 16*value*value-y*y;
    }
    report("SHY protected coordinate and energy drop",start,STEPS,checksum);

    Z v[3][DIM], s[DIM], x[DIM];
    for (int j = 0; j < DIM; ++j) {
        v[0][j] = 1;
        v[1][j] = 1-2*(j%2);
        v[2][j] = 1-2*(j/2%2);
        s[j] = 1+v[1][j]+v[2][j] > 0 ? 1 : -1;
    }
    checksum = 0;
    start = stamp();
    for (int i = 0; i < TRIALS; ++i) {
        for (int j = 0; j < DIM; ++j) x[j] = 1-2*((i >> j)&1);
        Z a = projection(v[0],x,DIM), b = projection(v[1],x,DIM);
        Z c = projection(v[2],x,DIM), overlap = projection(s,x,DIM);
        int stable = 1;
        for (int j = 0; j < DIM; ++j) {
            Z y = rem_field(a+b*v[1][j]+c*v[2][j],overlap,s[j],1+i%5,2);
            stable &= x[j]*y > 0;
            checksum += y*x[j];
        }
        checksum += stable;
    }
    report("REM 8-coordinate update and stability",start,TRIALS,checksum);

    checksum = 0;
    Z num = 0, den = 1, cross = 0;
    start = stamp();
    for (int t = 0; t < STEPS; ++t) {
        int r = 6+t/256%3, phase = t%(2*r*r), j = phase%(r*r)/r;
        int up = phase < r*r, mid = 1-2*(t/r%2), fast = 1-2*(t%2);
        int a = up && j == 1 ? fast : 0;
        int b = up && j == t/512%r ? fast : 0;
        cross += a*b;
        if (t%6 == 0) { num = 0; den = 1; }
        num = 2*(num+(3+a*mid)*den);
        den *= 5;
        checksum += num;
    }
    report("PAC crosstalk and pulsatile step",start,STEPS,checksum+cross);

    checksum = 0;
    start = stamp();
    for (int i = 0; i < STEPS; ++i) {
        Z nval = 4 + (i & 3);
        Z tn = 1 + ((i >> 2) & 7);
        Z td = 1 + ((i >> 5) & 3);
        Z lam = 1 + ((i >> 7) & 15);
        Z dnum = nval*(td + tn)*lam;
        Z dden = nval*td + tn*lam;
        Z rnum = tn*lam;
        checksum += dnum - dden + rnum;
    }
    report("Woodbury-Tikhonov spectral transfer",start,STEPS,checksum);
    return EXIT_SUCCESS;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1],"--bench")) return bench();
    if (argc == 3 && !strcmp(argv[1],"--out")) return emit(argv[2]);
    fputs("usage: sleep_consolidation_cert --out FILE | --bench\n",stderr);
    return EXIT_FAILURE;
}
