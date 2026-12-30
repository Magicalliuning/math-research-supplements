/*
 * Family-3 5D Two-Arm (`Arm2 + Arm2`) fast C proposer for Topic 23 (12-vertex calibrations
 * `(6,5)` & `(7,4)` and ALL 23 13-vertex Family-3 trees: `(6,6)`, `(7,5)`, `(6,5)+1`, `(7,4)+1`!).
 *
 * Implements 0thomas `Arm2`, `Short`, `Pair`, `frontiers`, `armdata`, `collapse`, `selected`
 * with exact 5D box `(a_E, g_E, a_F, g_F, v)` in `[0, pi] x [0, pi/2] x [0, pi] x [0, pi/2] x [0, 1]`,
 * plus optional extra vertex attached on E, F, or R, and full `topic23_twoarm_cert_v1` JSON export!
 *
 * Compile: gcc -O3 -Wall -o propose_twoarm_v7 propose_twoarm_v7.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef __int128 i128;
static const i128 S = ((i128)1) << 60;
static const i128 PI_HI_I = (i128)3622009729038561422LL;
static const i128 HALF_HI_I = (i128)1811004864519280711LL;
static const double INV_S = 1.0 / ((double)(1LL << 30) * (double)(1LL << 30));
static double g_margin = 0.0005;

static void fprint_i128(FILE *f, i128 v) {
    if (v == 0) { fputc('0', f); return; }
    char buf[64]; int n = 0;
    unsigned __int128 u;
    if (v < 0) { fputc('-', f); u = (unsigned __int128)(-(v + 1)) + 1; }
    else u = (unsigned __int128)v;
    while (u > 0) { buf[n++] = (char)('0' + (int)(u % 10)); u /= 10; }
    while (n > 0) fputc(buf[--n], f);
}

typedef struct {
    int is_leaf; /* 1=leaf (0), 0=split [ax, mid, hi_child, lo_child] */
    int ax;
    i128 mid;
    int ch_hi, ch_lo;
} RNode;

typedef struct {
    char tag; /* 'T', 'B', 'P', 'S' */
    int a, b, c; /* B:(ti,ji,0), P:(kind,m_num,t_pct), S:(ax,0,0) */
    i128 mid;    /* S: exact integer split midpoint */
    int ch0, ch1; /* S:(L,R), P:(rnode_root,-1) */
} BNode;

static RNode *g_rnodes = NULL;
static int g_nrnodes = 0, g_cap_rnodes = 0;
static BNode *g_bnodes = NULL;
static int g_nbnodes = 0, g_cap_bnodes = 0;
static int g_want_cert = 0;

static int alloc_rnode(int is_leaf, int ax, i128 mid, int ch_hi, int ch_lo) {
    if (g_nrnodes >= g_cap_rnodes) {
        g_cap_rnodes = g_cap_rnodes ? g_cap_rnodes * 2 : 65536;
        g_rnodes = (RNode *)realloc(g_rnodes, (size_t)g_cap_rnodes * sizeof(RNode));
        if (!g_rnodes) { fprintf(stderr, "OOM rnodes\n"); exit(3); }
    }
    int idx = g_nrnodes++;
    g_rnodes[idx] = (RNode){is_leaf, ax, mid, ch_hi, ch_lo};
    return idx;
}

static int alloc_bnode(char tag, int a, int b, int c, i128 mid, int ch0, int ch1) {
    if (g_nbnodes >= g_cap_bnodes) {
        g_cap_bnodes = g_cap_bnodes ? g_cap_bnodes * 2 : 65536;
        g_bnodes = (BNode *)realloc(g_bnodes, (size_t)g_cap_bnodes * sizeof(BNode));
        if (!g_bnodes) { fprintf(stderr, "OOM bnodes\n"); exit(3); }
    }
    int idx = g_nbnodes++;
    g_bnodes[idx] = (BNode){tag, a, b, c, mid, ch0, ch1};
    return idx;
}

static void write_rect_json(FILE *f, int idx) {
    const RNode *rn = &g_rnodes[idx];
    if (rn->is_leaf) { fputc('0', f); return; }
    fprintf(f, "[%d,", rn->ax);
    fprint_i128(f, rn->mid);
    fputc(',', f);
    write_rect_json(f, rn->ch_hi);
    fputc(',', f);
    write_rect_json(f, rn->ch_lo);
    fputc(']', f);
}

static void write_box_json(FILE *f, int idx) {
    const BNode *bn = &g_bnodes[idx];
    if (bn->tag == 'T') {
        fputs("[\"T\"]", f);
    } else if (bn->tag == 'B') {
        fprintf(f, "[\"B\",%d,%d]", bn->a, bn->b);
    } else if (bn->tag == 'P') {
        fprintf(f, "[\"P\",%d,%d,%d,", bn->a, bn->b, bn->c);
        write_rect_json(f, bn->ch0);
        fputc(']', f);
    } else if (bn->tag == 'S') {
        fprintf(f, "[\"S\",%d,", bn->a);
        fprint_i128(f, bn->mid);
        fputc(',', f);
        write_box_json(f, bn->ch0);
        fputc(',', f);
        write_box_json(f, bn->ch1);
        fputc(']', f);
    }
}

static const int JJ[11] = {7, 11, 17, 23, 31, 42, 54, 73, 96, 128, 173};
#define NJ 11
static const double WEIGHTS[14] = {0.125, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0};
#define NW 14
static const double PENS[6] = {1.0/16.0, 0.25, 1.0, 4.0, 9.0, 16.0};
#define NP 6

#define NG 1024
#define NG_MIX 256
#define NRC 64
typedef struct { double A, B; } AB;
typedef struct { double Z, P, Q; } ZPQ;
static AB LAW_UNC[12][NG];
static AB LAW_J1[12][NW][NG];
static AB LAW_J2[12][NW][NG];
static ZPQ MIX_TAB[12][NRC][NG_MIX];

static void compute_law_entry(int k, int i, double wt, double g, double *A, double *B) {
    if (k <= 0) { *A = 0.0; *B = (i == 0 ? 1.0 : wt); return; }
    double gcap = i ? 3.025 : 3.128;
    if (g > gcap) g = gcap;
    if (g < 1e-12) { *A = 0.0; *B = i ? (wt + 1.0) : 1.0; return; }
    double u, v, w;
    if (i > 0) {
        double l = g / (k + 1), h = g / (i + 1);
        for (int it = 0; it < 28; it++) {
            double mid = 0.5 * (l + h);
            double vv = (g - i * mid) / (k - i + 1);
            double t = sin(g - (i + 1) * mid) + wt * pow(cos(vv), k - i) * sin(vv - mid);
            if (t > 0.0) l = mid; else h = mid;
        }
        u = 0.5 * (l + h);
        v = (g - i * u) / (k - i + 1);
        w = wt;
    } else {
        u = v = g / (k + 1);
        w = 1.0;
    }
    double b = w, c = 0.0;
    for (int j = k; j >= 1; j--) {
        if (j == i) b += 1.0;
        double m, q;
        if (j == k) { m = 0.5; q = 0.0; }
        else {
            double a = (j <= i) ? u : v;
            double x = (j <= i) ? (g - (j - 1) * u) : ((k - j + 2) * v);
            m = cos(a) * sin(x - a) / sin(x);
            if (m < 0.500001) m = 0.500001;
            if (m > 12.0) m = 12.0;
            q = c / (2.0 * m - 1.0);
        }
        c = m * m * (b * b + q);
        b = b * m;
    }
    *A = sqrt(c);
    *B = b;
}

static void init_tables(void) {
    for (int k = 0; k <= 11; k++) {
        for (int gi = 0; gi < NG; gi++) {
            double g = (gi + 0.5) * M_PI / NG;
            compute_law_entry(k, 0, 1.0, g, &LAW_UNC[k][gi].A, &LAW_UNC[k][gi].B);
            if (k >= 2) {
                for (int wi = 0; wi < NW; wi++)
                    compute_law_entry(k, k - 1, WEIGHTS[wi], g, &LAW_J1[k][wi][gi].A, &LAW_J1[k][wi][gi].B);
            }
            if (k >= 3) {
                for (int wi = 0; wi < NW; wi++)
                    compute_law_entry(k, k - 2, WEIGHTS[wi], g, &LAW_J2[k][wi][gi].A, &LAW_J2[k][wi][gi].B);
            }
        }
        if (k >= 1 && k <= 10) {
            for (int ri = 0; ri < NRC; ri++) {
                double cr = (ri + 0.5) / NRC;
                for (int gi = 0; gi < NG_MIX; gi++) {
                    double g = (gi + 0.5) * M_PI / NG_MIX;
                    if (g > 3.038) g = 3.038;
                    double l = 0.0, h = g / (k + 1);
                    for (int it = 0; it < 24; it++) {
                        double x = 0.5 * (l + h);
                        if (sin(g - (k + 1) * x) > cr * sin(x)) l = x; else h = x;
                    }
                    double x = 0.5 * (l + h);
                    double z = 1.0, p = 0.0, q = 1.0;
                    for (int j = k; j >= 1; j--) {
                        double m = cos(x) * sin(g - j * x) / sin(g - (j - 1) * x);
                        if (m < 0.500001) m = 0.500001;
                        if (m > 11.0) m = 11.0;
                        p = m * m * (z * z + p / (2.0 * m - 1.0));
                        q = m * m * q / (2.0 * m - 1.0);
                        z = z * m;
                    }
                    MIX_TAB[k][ri][gi] = (ZPQ){z, p, q};
                }
            }
        }
    }
}

static inline double eval_law_tab(const AB *tab, double v, double L) {
    int lo = 0, hi = NG - 1;
    while (hi - lo > 4) {
        int m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3;
        double f1 = tab[m1].B * v + tab[m1].A * L;
        double f2 = tab[m2].B * v + tab[m2].A * L;
        if (f1 < f2) hi = m2; else lo = m1;
    }
    double best = 1e18;
    for (int i = lo; i <= hi; i++) {
        double fv = tab[i].B * v + tab[i].A * L;
        if (fv < best) best = fv;
    }
    return best;
}

static inline double reach_law(int k, double v, double L) {
    if (k <= 0) return v > 0.0 ? v : 0.0;
    if (k == 1) { double r = 0.5 * (v + L); return r > 0.0 ? r : 0.0; }
    double r = eval_law_tab(LAW_UNC[k], v, L);
    return r > 0.0 ? r : 0.0;
}

static inline double joint_law_1(int k, int wi, double v, double L) {
    if (k < 2) return 1e9;
    return eval_law_tab(LAW_J1[k][wi], v, L);
}

static inline double joint_law_2(int k, int wi, double v, double L) {
    if (k < 3) return 1e9;
    return eval_law_tab(LAW_J2[k][wi], v, L);
}

static inline double combine_mix(int k, double v, double B2, double C2) {
    if (k <= 0) return fmax(0.0, v + sqrt(C2));
    double cr = sqrt(C2 / fmax(1e-18, B2));
    int ri = (int)(cr * NRC);
    if (ri < 0) ri = 0;
    if (ri >= NRC) ri = NRC - 1;
    const ZPQ *tab = MIX_TAB[k][ri];
    int lo = 0, hi = NG_MIX - 1;
    while (hi - lo > 4) {
        int m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3;
        double f1 = tab[m1].Z * v + sqrt(tab[m1].P * B2 + tab[m1].Q * C2);
        double f2 = tab[m2].Z * v + sqrt(tab[m2].P * B2 + tab[m2].Q * C2);
        if (f1 < f2) hi = m2; else lo = m1;
    }
    double best = 1e18;
    for (int i = lo; i <= hi; i++) {
        double fv = tab[i].Z * v + sqrt(tab[i].P * B2 + tab[i].Q * C2);
        if (fv < best) best = fv;
    }
    return best > 0.0 ? best : 0.0;
}

static inline double sphere_lb(double q, double L, double d, double e) {
    if (q < -L) q = -L;
    if (q > L) q = L;
    if (q < -L * d) return -L;
    double s = sqrt(fmax(0.0, (L - q) * (L + q)));
    double v = q * d - e * s;
    return v > -L ? v : -L;
}

typedef struct { double x, y; } Pt;

typedef struct {
    double l, r, g, h, vl, vh, t;
    int k, sign, kind;
    double c0, c1, s0, s1;
    double d, e, ds;
    double rad0, rad1, err1, err;
    /* geom[0] (at vl) and geom[1] (at vh): (a, t_sin) */
    double ga0, gt0, ga1, gt1;
} Arm2;

static void make_arm2(double l, double r, double g, double h, double vl, double vh,
                      double t, int k, int sign, int kind, Arm2 *arm) {
    arm->l = l; arm->r = r; arm->g = g; arm->h = h;
    arm->vl = vl; arm->vh = vh; arm->t = t;
    arm->k = k; arm->sign = sign; arm->kind = kind;
    arm->c0 = cos(l); arm->c1 = cos(r);
    arm->s0 = sin(l); arm->s1 = sin(r);
    arm->d = cos(h); arm->e = sin(h);
    arm->ds = cos(g);
    arm->rad0 = fmax(0.0, 0.5 * (arm->c0 + arm->ds));
    arm->rad1 = fmax(0.0, 0.5 * (arm->c1 + arm->ds));
    double span = r - l;
    arm->err1 = 0.125 * span * span;
    arm->err  = 0.1875 * span * span;
    if (kind == 1) {
        arm->ga0 = sqrt(fmax(0.0, 1.0 - vl));
        arm->gt0 = sqrt(fmax(0.0, vl)) * t;
        arm->ga1 = sqrt(fmax(0.0, 1.0 - vh));
        arm->gt1 = sqrt(fmax(0.0, vh)) * t;
    } else if (kind == 2) {
        arm->ga0 = 1.0 - 2.0 * vl; arm->gt0 = 0.0;
        arm->ga1 = 1.0 - 2.0 * vh; arm->gt1 = 0.0;
    } else {
        arm->ga0 = 1.0; arm->gt0 = 0.0;
        arm->ga1 = 1.0; arm->gt1 = 0.0;
    }
}

static inline void arm2_dot(const Arm2 *arm, double j, double b, double *v0, double *v1) {
    double f = arm->sign * j;
    double eta0 = f * arm->ga0 - b * arm->gt0;
    double eta1 = f * arm->ga1 - b * arm->gt1;
    double eta = eta0 > eta1 ? eta0 : eta1;
    *v0 = -b * arm->c0 + arm->s0 * eta;
    *v1 = -b * arm->c1 + arm->s1 * eta;
}

/* Arm2.form(i): exact lower support bounds (first=P1, second=P2) in direction (i, 1, t) */
static void arm2_form(const Arm2 *arm, double i, double *first_out, double *second_out) {
    double a = arm->ga1; /* min cos(phi/2) or min (1-2v) at vh */
    double eta = a + i * (i >= 0.0 ? arm->gt0 : arm->gt1);
    double L = sqrt(1.0 + i * i + (fabs(i) * arm->t) * (fabs(i) * arm->t));
    double z0 = arm->c0 * i + arm->s0 * eta;
    double z1 = arm->c1 * i + arm->s1 * eta;
    double rl0 = 0.5 * (arm->c0 + arm->d), rh0 = 0.5 * (arm->c0 + arm->ds);
    double rl1 = 0.5 * (arm->c1 + arm->d), rh1 = 0.5 * (arm->c1 + arm->ds);
    double q0 = (z0 >= 0.0 ? fmax(0.0, rl0) : fmax(0.0, rh0)) * z0;
    if (rl0 < 0.0) q0 = fmin(q0, rl0 * L);
    double q1 = (z1 >= 0.0 ? fmax(0.0, rl1) : fmax(0.0, rh1)) * z1;
    if (rl1 < 0.0) q1 = fmin(q1, rl1 * L);
    double n = fmin(z0, z1) - (eta >= 0.0 ? 0.0 : L * arm->err1);
    *first_out = 0.5 * (i + sphere_lb(n, L, arm->d, arm->e));
    int ok = (n >= 0.0 && arm->c1 + arm->d >= 0.0);
    *second_out = fmin(q0, q1) - (ok ? 0.0 : L * arm->err);
}

static void arm2_marks(const Arm2 *arm, double m, Pt out[2]) {
    double a = arm->ga1, w = arm->gt1;
    double rad0 = 0.5 * (arm->c0 + arm->d), rad1 = 0.5 * (arm->c1 + arm->d);
    double z0_g = rad0 * arm->s0 * a / fmax(0.05, 1.0/3.0 + rad0 * (arm->c0 + arm->s0 * w));
    double z1_g = rad1 * arm->s1 * a / fmax(0.05, 1.0/3.0 + rad1 * (arm->c1 + arm->s1 * w));
    double zmin = fmin(z0_g, z1_g);
    if (zmin < 0.0) zmin = 0.0;
    if (zmin > 4.0) zmin = 4.0;
    double i0 = -zmin;
    double l1 = i0, r1 = 4.0, l2 = 0.0, r2 = 7.0;
    for (int it = 0; it < 12; it++) {
        double v1 = 0.5 * (l1 + r1), f1, q1;
        arm2_form(arm, v1, &f1, &q1);
        if (f1 <= q1) l1 = v1; else r1 = v1;
        double v2 = 0.5 * (l2 + r2), f2, q2;
        arm2_form(arm, v2, &f2, &q2);
        if (f2 >= v2) l2 = v2; else r2 = v2;
    }
    double i1 = fmax(0.5 * (l1 + r1), i0 + 0.001);
    double i2 = fmax(0.5 * (l2 + r2), i1 + 0.001);
    double f0, q0, f1, q1, f2, q2;
    arm2_form(arm, i0, &f0, &q0);
    arm2_form(arm, i1, &f1, &q1);
    arm2_form(arm, i2, &f2, &q2);
    double z0 = fmin(-i0 / 3.0, q0);
    double z1 = fmin(f1, q1);
    double z2 = fmin(i2, f2);
    double x1 = (z2 - z1) / (i2 - i1);
    if (x1 < 0.01) x1 = 0.01;
    if (x1 > 0.99) x1 = 0.99;
    double x2 = (z1 - z0) / (i1 - i0);
    if (x2 < 0.0) x2 = 0.0;
    if (x2 > 0.99) x2 = 0.99;
    double xs[2] = {x1, x2};
    for (int idx = 0; idx < 2; idx++) {
        double x = xs[idx];
        double z = fmin(z0 - i0 * x, fmin(z1 - i1 * x, z2 - i2 * x));
        if (z < 0.0) z = 0.0;
        out[idx] = (Pt){x + m * arm->sign * z, z};
    }
}

/* Arm2.fields(j): out[0]=k, out[1]=k-1, out[2]=k-2, out[3]=P1 */
static void arm2_fields(const Arm2 *arm, double j, double out[4]) {
    double L = sqrt(1.0 + j * j + arm->t * arm->t);
    double v0, v1;
    arm2_dot(arm, j, 1.0, &v0, &v1);
    double n = fmax(v0, v1) + L * arm->err1;
    double f = 0.5 * (-1.0 - sphere_lb(-n, L, arm->d, arm->e));
    if (f < 0.0) f = 0.0;
    double err = L * arm->err;
    for (int r = 0; r < 3; r++) {
        int kk = arm->k - r;
        double a = fmax(arm->rad0 * reach_law(kk, v0, L), arm->rad1 * reach_law(kk, v1, L)) + err;
        double rcap = reach_law(kk + 2, -1.0, L);
        out[r] = a < rcap ? a : rcap;
    }
    out[3] = f;
}

static void arm2_joint(const Arm2 *arm, double m, double j1[NW], double j2[NW], double *earlier_out) {
    double L = sqrt(1.0 + m * m + arm->t * arm->t);
    double v0, v1;
    arm2_dot(arm, -m, 1.0, &v0, &v1);
    double err = L * arm->err;
    if (arm->k == 2) {
        /* Short.joint: k=2 -> only j1 (i=1) and earlier=reach(0) */
        for (int wi = 0; wi < NW; wi++) {
            double z = fmax(arm->rad0 * joint_law_1(2, wi, v0, L), arm->rad1 * joint_law_1(2, wi, v1, L))
                       + err * (1.0 + WEIGHTS[wi]);
            j1[wi] = z;
            j2[wi] = z;
        }
        *earlier_out = fmax(arm->rad0 * reach_law(0, v0, L), arm->rad1 * reach_law(0, v1, L)) + err;
    } else {
        for (int wi = 0; wi < NW; wi++) {
            j1[wi] = fmax(arm->rad0 * joint_law_1(arm->k, wi, v0, L), arm->rad1 * joint_law_1(arm->k, wi, v1, L))
                     + err * (1.0 + WEIGHTS[wi]);
            j2[wi] = fmax(arm->rad0 * joint_law_2(arm->k, wi, v0, L), arm->rad1 * joint_law_2(arm->k, wi, v1, L))
                     + err * (1.0 + WEIGHTS[wi]);
        }
        *earlier_out = fmax(arm->rad0 * reach_law(arm->k - 3, v0, L), arm->rad1 * reach_law(arm->k - 3, v1, L)) + err;
    }
}

static void arm2_mixed(const Arm2 *arm, double m, double sj, double out_pen[NP]) {
    double n2 = 1.0 + m * m + arm->t * arm->t;
    double nlen = sqrt(n2);
    double D = sqrt(1.0 + (sj - m) * (sj - m) + arm->t * arm->t);
    for (int pi = 0; pi < NP; pi++) {
        double pen = PENS[pi];
        double b = 1.0 + 0.5 * pen;
        double y = sj - m * b;
        double B2 = b * b + y * y + (arm->t * b) * (arm->t * b);
        double C2 = n2 * (0.25 * pen * pen);
        if (B2 > 220.0 || C2 > 180.0) { out_pen[pi] = 1e9; continue; }
        double v0, v1;
        arm2_dot(arm, y, b, &v0, &v1);
        double err = arm->err * (D + 0.5 * pen * nlen);
        out_pen[pi] = fmax(arm->rad0 * combine_mix(arm->k - 1, v0, B2, C2),
                           arm->rad1 * combine_mix(arm->k - 1, v1, B2, C2)) + err;
    }
}

/* --- Exact convex-layer slope / direct tests (matching propose_near_v6) --- */
static double cap_zmax_c(double d, double e, double a) {
    if (d <= a + 1e-12) return 1.0;
    if (e < a) e = a;
    if (e > d) e = d;
    double n = d - a, m = d + 3.0 * a;
    double r = (e - a) / n;
    double r2 = r * r, r3 = r2 * r;
    double top = 1.0 + r + r2 + r3 * n / m;
    double bot = 1.0 + sqrt(r3 * (e + 3.0 * a) / m);
    double z = top / bot;
    if (z > 2.0) z = 2.0;
    if (z < 1.0) z = 1.0;
    return z;
}

static void side_pair(const double *sp, int has_cut, double bx, double by, double g,
                      double tl, double th, double *ul, double *uh) {
    double tm = 0.5 * (tl + th);
    int bi = 0; double bv = (sp[0] - tm) * 64.0 / JJ[0];
    for (int k = 1; k < NJ; k++) {
        double v = (sp[k] - tm) * 64.0 / JJ[k];
        if (v < bv) { bv = v; bi = k; }
    }
    double invj = 64.0 / JJ[bi];
    *ul = (sp[bi] - tl) * invj;
    *uh = (sp[bi] - th) * invj;
    if (has_cut) {
        double cl = by + g * (bx + tl), ch = by + g * (bx + th);
        if (cl + ch < *ul + *uh) { *ul = cl; *uh = ch; }
    }
}

static void side_pair_z(const double *sp, int has_cut, double bx, double by, double g,
                        double d_max, double ac, double zl, double zh, double *ul2, double *uh2) {
    double zfl = d_max * zl - (d_max - ac), zfh = d_max * zh - (d_max - ac);
    double fm = d_max - (d_max - ac) / (0.5 * (zl + zh));
    int bi = 0; double bv = (sp[0] - fm) * 64.0 / JJ[0];
    for (int k = 1; k < NJ; k++) {
        double v = (sp[k] - fm) * 64.0 / JJ[k];
        if (v < bv) { bv = v; bi = k; }
    }
    double invj = 64.0 / JJ[bi];
    *ul2 = (sp[bi] * zl - zfl) * invj;
    *uh2 = (sp[bi] * zh - zfh) * invj;
    if (has_cut) {
        double cl2 = by * zl + g * (bx * zl + zfl), ch2 = by * zh + g * (bx * zh + zfh);
        if (cl2 + ch2 < *ul2 + *uh2) { *ul2 = cl2; *uh2 = ch2; }
    }
}

static int slope_pt(double A, double a, double B, double b, double d_max, double e_max, double ac_base,
                    const double *sp, int has_cut, double bx, double by, double cg, double *g_out) {
    if (A <= B + 1e-6 || B < -1e-12) return 0;
    if (B < 0.0) B = 0.0;
    if (A * b <= B * a + 1e-7) return 0;
    double lam = (b - a) / (A - B), t0 = A / 3.0;
    if (d_max <= t0) { *g_out = -12.0; return 1; }
    double ac = fmax(ac_base, t0);
    int cap_on = (ac < d_max - 1e-12);
    for (int idx = 0; idx < 16; idx++) {
        double tl = t0 + (d_max - t0) * idx / 16.0, th = t0 + (d_max - t0) * (idx + 1) / 16.0;
        double ul, uh; side_pair(sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
        if (a + lam*(A + tl) - ul <= 0.5*g_margin || a + lam*(A + th) - uh <= 0.5*g_margin) return 0;
    }
    double G = 0.0, t_g0 = fmin(t0, B / 3.0);
    if (t0 > t_g0 + 1e-12) {
        for (int idx = 0; idx < 12; idx++) {
            double tl = t_g0 + (t0 - t_g0)*idx/12.0, th = t_g0 + (t0 - t_g0)*(idx+1)/12.0;
            double ul, uh; side_pair(sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
            double p = a + lam*(A + tl) - ul, q = a + lam*(A + th) - uh;
            if (p > 0.0 && q > 0.0) G += (th - tl) * ((3*tl+th)*p*p + 2*(tl+th)*p*q + (tl+3*th)*q*q);
        }
    }
    double D = 0.0, mr = 10000.0;
    double tend = cap_on ? ac : d_max;
    if (tend > t0 + 1e-12) {
        for (int idx = 0; idx < 12; idx++) {
            double tl = t0 + (tend - t0)*idx/12.0, th = t0 + (tend - t0)*(idx+1)/12.0;
            double ul, uh; side_pair(sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
            double p = a + lam*(A + tl) - ul, q = a + lam*(A + th) - uh;
            if (p < 0.0 || q < 0.0) { p = 0.0; q = 0.0; }
            double L = th - tl, Pu = A + tl, Qu = A + th;
            double gv[5] = {
                G, G + 3*L*tl*p*p, G + L*((3*tl+th)*p*p + 2*tl*p*q),
                G + L*((3*tl+th)*p*p + 2*(tl+th)*p*q + tl*q*q),
                G + L*((3*tl+th)*p*p + 2*(tl+th)*p*q + (tl+3*th)*q*q)
            };
            double dv[5] = {
                D, D + 3*L*tl*Pu*Pu, D + L*((3*tl+th)*Pu*Pu + 2*tl*Pu*Qu),
                D + L*((3*tl+th)*Pu*Pu + 2*(tl+th)*Pu*Qu + tl*Qu*Qu),
                D + L*((3*tl+th)*Pu*Pu + 2*(tl+th)*Pu*Qu + (tl+3*th)*Qu*Qu)
            };
            for (int r = 0; r < 5; r++) {
                if (dv[r] > 1e-15) {
                    if (gv[r] <= 0.0) return 0;
                    double rat = gv[r] / dv[r];
                    if (rat < mr) mr = rat;
                }
            }
            G = gv[4]; D = dv[4];
        }
    }
    if (cap_on) {
        double zm = cap_zmax_c(d_max, e_max, ac), wb = (d_max - ac) * (d_max + 3*ac);
        for (int idx = 0; idx < 12; idx++) {
            double zl = 1.0 + (zm - 1.0)*idx/12.0, zh = 1.0 + (zm - 1.0)*(idx+1)/12.0;
            double ul2, uh2; side_pair_z(sp, has_cut, bx, by, cg, d_max, ac, zl, zh, &ul2, &uh2);
            double zfl = d_max*zl - (d_max - ac), zfh = d_max*zh - (d_max - ac);
            double l0 = a*zl + lam*(A*zl + zfl) - ul2, l1 = a*zh + lam*(A*zh + zfh) - uh2;
            if (l0 < 0.0 || l1 < 0.0) { l0 = 0.0; l1 = 0.0; }
            double u0 = A*zl + zfl, u1 = A*zh + zfh;
            double ns[3] = {G + wb*l0*l0, G + wb*l0*l1, G + wb*l1*l1};
            double ds[3] = {D + wb*u0*u0, D + wb*u0*u1, D + wb*u1*u1};
            for (int r = 0; r < 3; r++) {
                if (ds[r] > 1e-15) {
                    if (ns[r] <= 0.0) return 0;
                    double rat = ns[r] / ds[r];
                    if (rat < mr) mr = rat;
                }
            }
        }
    }
    double g = fmax(-12.0, lam - sqrt(mr));
    if (g > lam + 1e-9 || g > 12.0) return 0;
    *g_out = g;
    return 1;
}

static int direct_pt(double A, double p, double B, double q, double d_max, double e_max, double ac_base,
                     const double *sp_u, int has_cut_u, double ux, double uy, double ug,
                     const double *sp_v, int has_cap_v, double vx, double vy, double vg) {
    if (A <= B + 1e-6 || B < -1e-12) return 0;
    if (B < 0.0) B = 0.0;
    if (A * q <= B * p + 1e-7) return 0;
    double lam = (q - p) / (A - B), t0 = A / 3.0;
    if (d_max <= t0) return 1;
    double ac = fmax(ac_base, t0);
    int cap_on = (ac < d_max - 1e-12);
    double tend = cap_on ? ac : d_max;
    for (int idx = 0; idx < 16; idx++) {
        double tl = t0 + (d_max - t0)*idx/16.0, th = t0 + (d_max - t0)*(idx+1)/16.0;
        double ul, uh; side_pair(sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
        if (p + lam*(A + tl) - ul <= 0.5*g_margin || p + lam*(A + th) - uh <= 0.5*g_margin) return 0;
    }
    double G = 0.0, t_g0 = fmin(t0, B / 3.0);
    if (t0 > t_g0 + 1e-12) {
        for (int idx = 0; idx < 12; idx++) {
            double tl = t_g0 + (t0 - t_g0)*idx/12.0, th = t_g0 + (t0 - t_g0)*(idx+1)/12.0;
            double ul, uh; side_pair(sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
            double l0 = p + lam*(A + tl) - ul, l1 = p + lam*(A + th) - uh;
            if (l0 > 0.0 && l1 > 0.0) G += (th - tl) * ((3*tl+th)*l0*l0 + 2*(tl+th)*l0*l1 + (tl+3*th)*l1*l1);
        }
    }
    double Loss = 0.0;
    if (tend > t0 + 1e-12) {
        for (int idx = 0; idx < 12; idx++) {
            double tl = t0 + (tend - t0)*idx/12.0, th = t0 + (tend - t0)*(idx+1)/12.0;
            double ul, uh, vl, vh;
            side_pair(sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
            side_pair(sp_v, has_cap_v, vx, vy, vg, tl, th, &vl, &vh);
            double u0 = p + lam*(A + tl) - ul, u1 = p + lam*(A + th) - uh;
            if (u0 < 0.0 || u1 < 0.0) { u0 = 0.0; u1 = 0.0; }
            double w0 = fmax(u0, fmax(0.0, p + lam*(A + tl) + vl));
            double w1 = fmax(u1, fmax(0.0, p + lam*(A + th) + vh));
            Loss += (th - tl) * ((3*tl+th)*(w0*w0 - u0*u0) + 2*(tl+th)*(w0*w1 - u0*u1) + (tl+3*th)*(w1*w1 - u1*u1));
        }
    }
    if (!cap_on) return G > Loss * (1.0 + 2.0*g_margin) + g_margin;
    double zm = cap_zmax_c(d_max, e_max, ac), wb = (d_max - ac) * (d_max + 3*ac);
    for (int idx = 0; idx < 12; idx++) {
        double zl = 1.0 + (zm - 1.0)*idx/12.0, zh = 1.0 + (zm - 1.0)*(idx+1)/12.0;
        double ul2, uh2, vl2, vh2;
        side_pair_z(sp_u, has_cut_u, ux, uy, ug, d_max, ac, zl, zh, &ul2, &uh2);
        side_pair_z(sp_v, has_cap_v, vx, vy, vg, d_max, ac, zl, zh, &vl2, &vh2);
        double zfl = d_max*zl - (d_max - ac), zfh = d_max*zh - (d_max - ac);
        double u0 = p*zl + lam*(A*zl + zfl) - ul2, u1 = p*zh + lam*(A*zh + zfh) - uh2;
        if (u0 < 0.0 || u1 < 0.0) { u0 = 0.0; u1 = 0.0; }
        double w0 = fmax(u0, fmax(0.0, p*zl + lam*(A*zl + zfl) + vl2));
        double w1 = fmax(u1, fmax(0.0, p*zh + lam*(A*zh + zfh) + vh2));
        double c_hi = fmax(w0*w0 - u0*u0, fmax(w0*w1 - u0*u1, w1*w1 - u1*u1));
        if (G <= (Loss + wb * c_hi) * (1.0 + 2.0*g_margin) + g_margin) return 0;
    }
    return 1;
}

static void apply_terminal_filter(const double *top, double tl, double th, double *out) {
    double gl[NJ], gh[NJ], run = 1e18;
    for (int k = 0; k < NJ; k++) {
        double j = JJ[k] / 64.0, x = (top[k] - tl) / j;
        if (x < run) run = x;
        gl[k] = tl + run * j;
    }
    run = 1e18;
    for (int k = NJ - 1; k >= 0; k--) {
        double j = JJ[k] / 64.0, x = (top[k] - th) / j;
        if (x < run) run = x;
        gh[k] = th + run * j;
    }
    for (int k = 0; k < NJ; k++) out[k] = fmin(top[k], fmin(gl[k], gh[k]));
}

/* 0thomas main_slope on 2 marks (P, Q) with primary R=(1,0): tries single mark & outer-cut pair */
static double main_slope_2(const Pt M[2], double d_max, double e_max, double ac, const double *sp) {
    double best = 1e9;
    for (int i = 0; i < 2; i++) {
        double g;
        if (M[i].x >= 0.0 && M[i].x < 1.0 - 1e-4 && M[i].y > 1e-6) {
            if (slope_pt(1.0, 0.0, M[i].x, M[i].y, d_max, e_max, ac, sp, 0,0,0,0, &g) && g < best) best = g;
        }
    }
    /* Ordered pair (B,q) outer-cut by (C,r) with B > C */
    for (int i = 0; i < 2; i++) {
        int j = 1 - i;
        double B = M[i].x, q = M[i].y, C = M[j].x, r = M[j].y;
        if (B <= C + 1e-3 || C < 0.0 || B >= 1.0 - 1e-4 || q <= 1e-6) continue;
        double go;
        if (!slope_pt(B, q, C, r, d_max, e_max, fmax(ac, B/3.0), sp, 0,0,0,0, &go)) continue;
        if (go * (B - C) > (r - q) - 1e-6 || go * (1.0 - B) > q - 1e-6) continue;
        double gi;
        if (slope_pt(1.0, 0.0, B, q, d_max, e_max, ac, sp, 1, B, q, fmin(go, 12.0), &gi) && gi < best) best = gi;
    }
    return best;
}

static int test_twoarm_leaf(const Pt ME[2], const Pt MF[2], double d_max, double e_max, double a_slot,
                            const double *U, const double *V, double *best_sum) {
    if (d_max + e_max + a_slot < 1.0 - g_margin) { *best_sum = -1.0; return 1; }
    double ac = fmax(a_slot, 1.0 / 3.0);
    /* Direct from R=(1,0) to each of the 4 marks */
    for (int i = 0; i < 2; i++) {
        if (ME[i].x >= 0.0 && ME[i].x < 1.0 - 1e-4 && ME[i].y > 1e-6 &&
            direct_pt(1.0, 0.0, ME[i].x, ME[i].y, d_max, e_max, ac, U, 0,0,0,0, V, 0,0,0,0)) { *best_sum = -1.0; return 1; }
        if (MF[i].x >= 0.0 && MF[i].x < 1.0 - 1e-4 && MF[i].y > 1e-6 &&
            direct_pt(1.0, 0.0, MF[i].x, MF[i].y, d_max, e_max, ac, V, 0,0,0,0, U, 0,0,0,0)) { *best_sum = -1.0; return 1; }
    }
    /* Two-side slopes from R=(1,0): top E + bot F */
    double wE = main_slope_2(ME, d_max, e_max, ac, U);
    double wF = main_slope_2(MF, d_max, e_max, ac, V);
    /* Also include fallback opposite-side mark (0, q/(3+B))! */
    double wyE = 0.0, wyF = 0.0;
    for (int i = 0; i < 2; i++) {
        if (ME[i].x >= 0.0 && ME[i].y > 0.0) wyF = fmax(wyF, ME[i].y / (3.0 + ME[i].x));
        if (MF[i].x >= 0.0 && MF[i].y > 0.0) wyE = fmax(wyE, MF[i].y / (3.0 + MF[i].x));
    }
    double g;
    if (wyE > 1e-6 && slope_pt(1.0, 0.0, 0.0, wyE, d_max, e_max, ac, U, 0,0,0,0, &g) && g < wE) wE = g;
    if (wyF > 1e-6 && slope_pt(1.0, 0.0, 0.0, wyF, d_max, e_max, ac, V, 0,0,0,0, &g) && g < wF) wF = g;
    double sm = wE + wF;
    if (sm < *best_sum) *best_sum = sm;
    if (sm < -g_margin) return 1;
    /* Clipping using certified -wF on V or -wE on U */
    if (wF <= 12.0) {
        for (int i = 0; i < 2; i++) {
            double B = ME[i].x, q = ME[i].y;
            if (B < 0.0 || B >= 1.0 - 1e-4 || q <= 1e-6) continue;
            if ((-wF) * (1.0 - B) <= q - 1e-5 &&
                direct_pt(1.0, 0.0, B, q, d_max, e_max, ac, U, 0,0,0,0, V, 1, 1.0, 0.0, wF)) return 1;
        }
    }
    if (wE <= 12.0) {
        for (int i = 0; i < 2; i++) {
            double B = MF[i].x, q = MF[i].y;
            if (B < 0.0 || B >= 1.0 - 1e-4 || q <= 1e-6) continue;
            if ((-wE) * (1.0 - B) <= q - 1e-5 &&
                direct_pt(1.0, 0.0, B, q, d_max, e_max, ac, V, 0,0,0,0, U, 1, 1.0, 0.0, wE)) return 1;
        }
    }
    return 0;
}

typedef struct {
    int kE, kF;       /* remaining steps after P_2 and W_2: e.g. (6,6)->4,4; (7,5)->5,3; (6,5)->4,3; (7,4)->5,2 */
    int sym;          /* 1 if kE==kF and no asymmetric extra (WLOG E attains max(-x) >= 1/3) */
    int ex_arm;       /* 0=none, 1=extra leaf on E at depth ex_dep, 2=extra leaf on F at depth ex_dep, 3=extra leaf at R */
    int ex_dep;       /* depth from R (1..al) */
} TwoArmCfg;

typedef struct {
    int kind, m_num, t_pct;
} Policy;

static const Policy POLICIES6[] = {
    /* Fast core + 0thomas (6,5) policies */
    {1, 32, 38}, {0, 44, 0}, {-1, -16, 0}, {1, -16, 15},
    {-1, 0, 0}, {-1, -64, 0}, {1, 0, 21}, {0, 32, 0},
    {1, 20, 38}, {1, 44, 38}, {-1, -32, 0}, {1, 32, 31},
    {-1, 32, 0}, {0, 64, 0}, {0, 80, 0}, {0, 90, 0},
    /* Symmetric & fine (6,6) / aF~0 / low-v policies */
    {1, -4, 21}, {1, 4, 21}, {-1, -4, 0}, {0, -4, 0},
    {1, -8, 21}, {-1, -8, 0}, {1, 8, 21},
    {1, -16, 5}, {1, -32, 15}, {1, -32, 38}, {0, -32, 0},
    {0, -44, 0}, {1, -44, 38}, {1, 16, 15}, {1, 16, 38},
    {1, 48, 38}, {1, 75, 38}, {0, 128, 0}, {1, 100, 38},
    {1, 64, 38}, {0, 0, 0}, {0, -64, 0}, {-1, 64, 0}
};
static const Policy POLICIES7[] = {
    {0, 90, 0}, {1, 75, 38}, {1, 48, 38}, {0, 128, 0},
    {1, 100, 38}, {-1, 32, 0}, {1, 32, 38}, {0, 44, 0},
    {-1, -16, 0}, {-1, 0, 0}, {-1, -64, 0}, {1, 0, 21},
    {0, 32, 0}, {1, 20, 38}, {1, 44, 38}, {-1, -32, 0},
    {1, 32, 31}, {1, -4, 21}, {1, 4, 21}, {-1, -4, 0}, {0, -4, 0},
    {1, -8, 21}, {-1, -8, 0}, {1, 8, 21},
    {1, -16, 15}, {1, -16, 5}, {1, -32, 15},
    {0, 64, 0}, {0, 80, 0}, {1, 64, 38}, {1, 16, 15},
    {0, -32, 0}, {0, -44, 0}, {1, -32, 38}, {1, -44, 38},
    {0, 0, 0}, {0, 16, 0}, {0, -64, 0}, {-1, 64, 0}
};
#define NPOL 39

typedef struct {
    Pt ME[2], MF[2];
    double rE[4], rF[4];
    double dE[4][2][NJ], dF[4][2][NJ];
    double j1E[NW], j2E[NW], earE;
    double j1F[NW], j2F[NW], earF;
    double mixE[2][NJ][NP], mixF[2][NJ][NP];
    double ex_0, ex_dir[2][NJ];
} PairData;

static void compute_pair_data(const TwoArmCfg *cfg, const double l[5], const double r[5],
                              const Policy *pol, PairData *pd) {
    double m = pol->m_num / 256.0;
    double t = fmin(pol->t_pct / 100.0, 0.6 * sqrt(fmax(0.0, l[4])));
    int k1 = (pol->kind == -1) ? 2 : pol->kind;
    int k2 = (pol->kind == -1) ? 0 : (pol->kind ? pol->kind : 2);
    Arm2 E, F;
    make_arm2(l[0], r[0], l[1], r[1], l[4], r[4], t, cfg->kE,  1, k1, &E);
    make_arm2(l[2], r[2], l[3], r[3], l[4], r[4], t, cfg->kF, -1, k2, &F);
    arm2_marks(&E, m, pd->ME);
    arm2_marks(&F, m, pd->MF);
    arm2_fields(&E, -m, pd->rE);
    arm2_fields(&F, -m, pd->rF);
    arm2_joint(&E, m, pd->j1E, pd->j2E, &pd->earE);
    arm2_joint(&F, m, pd->j1F, pd->j2F, &pd->earF);
    for (int side = 0; side < 2; side++) {
        for (int k = 0; k < NJ; k++) {
            double sj = (side == 0 ? 1.0 : -1.0) * (JJ[k] / 64.0);
            double ny = sj - m;
            double fE[4], fF[4];
            arm2_fields(&E, ny, fE);
            arm2_fields(&F, ny, fF);
            for (int c = 0; c < 4; c++) {
                pd->dE[c][side][k] = fE[c];
                pd->dF[c][side][k] = fF[c];
            }
            arm2_mixed(&E, m, sj, pd->mixE[side][k]);
            arm2_mixed(&F, m, sj, pd->mixF[side][k]);
        }
    }
    /* Optional extra vertex support */
    pd->ex_0 = -1.0;
    for (int s = 0; s < 2; s++) for (int k = 0; k < NJ; k++) pd->ex_dir[s][k] = -1.0;
    if (cfg->ex_arm > 0) {
        double L0 = sqrt(1.0 + m * m + t * t);
        if (cfg->ex_arm == 3) {
            pd->ex_0 = reach_law(cfg->ex_dep, -1.0, L0);
            for (int s = 0; s < 2; s++) for (int k = 0; k < NJ; k++) {
                double ny = (s == 0 ? 1.0 : -1.0) * (JJ[k] / 64.0) - m;
                pd->ex_dir[s][k] = reach_law(cfg->ex_dep, -1.0, sqrt(1.0 + ny*ny + t*t));
            }
        } else {
            const Arm2 *A = (cfg->ex_arm == 1) ? &E : &F;
            int kk = cfg->ex_dep - 2; /* steps after P_2/W_2; if < 0 use R reach */
            if (kk < 0) {
                pd->ex_0 = reach_law(cfg->ex_dep, -1.0, L0);
                for (int s = 0; s < 2; s++) for (int k = 0; k < NJ; k++) {
                    double ny = (s == 0 ? 1.0 : -1.0) * (JJ[k] / 64.0) - m;
                    pd->ex_dir[s][k] = reach_law(cfg->ex_dep, -1.0, sqrt(1.0 + ny*ny + t*t));
                }
            } else {
                double v0, v1; arm2_dot(A, -m, 1.0, &v0, &v1);
                double a = fmax(A->rad0 * reach_law(kk, v0, L0), A->rad1 * reach_law(kk, v1, L0)) + L0 * A->err;
                double rc = reach_law(cfg->ex_dep, -1.0, L0);
                pd->ex_0 = a < rc ? a : rc;
                for (int s = 0; s < 2; s++) for (int k = 0; k < NJ; k++) {
                    double ny = (s == 0 ? 1.0 : -1.0) * (JJ[k] / 64.0) - m;
                    double L = sqrt(1.0 + ny*ny + t*t);
                    arm2_dot(A, ny, 1.0, &v0, &v1);
                    double aa = fmax(A->rad0 * reach_law(kk, v0, L), A->rad1 * reach_law(kk, v1, L)) + L * A->err;
                    double rcc = reach_law(cfg->ex_dep, -1.0, L);
                    pd->ex_dir[s][k] = aa < rcc ? aa : rcc;
                }
            }
        }
    }
}

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (db > da) - (db < da);
}

static int rec_rect(const TwoArmCfg *cfg, const PairData *pd,
                    i128 lE_i, i128 hE_i, i128 lF_i, i128 hF_i, int dep, int max_rcnt, int *rcnt,
                    double *best_sum, int *hit_cap, int *rnode_out) {
    (*rcnt)++;
    double lE = (double)lE_i * INV_S, hE = (double)hE_i * INV_S;
    double lF = (double)lF_i * INV_S, hF = (double)hF_i * INV_S;
    /* Arm E slots & rays */
    double eE = pd->rE[1], aE = pd->rE[2];
    if (lE > -2.5) {
        double b1 = 1e18, b2 = 1e18;
        for (int wi = 0; wi < NW; wi++) {
            double v1 = pd->j1E[wi] - lE * WEIGHTS[wi];
            double v2 = pd->j2E[wi] - lE * WEIGHTS[wi];
            if (v1 < b1) b1 = v1;
            if (v2 < b2) b2 = v2;
        }
        aE = fmin(aE, fmax(pd->earE, b2));
        eE = fmin(eE, fmax(aE, b1));
    }
    double zE = fmax(hE, aE);
    /* Arm F slots & rays */
    double eF = pd->rF[1], aF = pd->rF[2];
    if (lF > -2.5) {
        double b1 = 1e18, b2 = 1e18;
        for (int wi = 0; wi < NW; wi++) {
            double v1 = pd->j1F[wi] - lF * WEIGHTS[wi];
            double v2 = pd->j2F[wi] - lF * WEIGHTS[wi];
            if (v1 < b1) b1 = v1;
            if (v2 < b2) b2 = v2;
        }
        aF = fmin(aF, fmax(pd->earF, b2));
        eF = fmin(eF, fmax(aF, b1));
    }
    double zF = fmax(hF, aF);

    double slots[8]; int ns = 0;
    slots[ns++] = zE; slots[ns++] = eE; slots[ns++] = aE;
    slots[ns++] = zF; slots[ns++] = eF; slots[ns++] = aF;
    if (cfg->ex_arm > 0) slots[ns++] = pd->ex_0;
    qsort(slots, ns, sizeof(double), cmp_desc);
    double base_v = fmax(pd->rE[3], pd->rF[3]);
    double d_max = fmax(slots[0], base_v);
    double e_max = fmax(slots[1], base_v);
    double a_slot = fmax(slots[2], base_v);

    double U[NJ], V[NJ];
    double filE[2][NJ], filF[2][NJ];
    for (int s = 0; s < 2; s++) {
        apply_terminal_filter(pd->dE[0][s], lE, hE, filE[s]);
        apply_terminal_filter(pd->dF[0][s], lF, hF, filF[s]);
    }
    for (int s = 0; s < 2; s++) {
        for (int k = 0; k < NJ; k++) {
            double pE = pd->dE[1][s][k];
            if (lE > -2.5) {
                double mn = 1e18;
                for (int pi = 0; pi < NP; pi++) {
                    double v = pd->mixE[s][k][pi] - PENS[pi] * lE;
                    if (v < mn) mn = v;
                }
                if (mn < pE) pE = mn;
            }
            double rE = fmax(pd->dE[3][s][k], fmax(filE[s][k], fmax(pd->dE[2][s][k], pE)));

            double pF = pd->dF[1][s][k];
            if (lF > -2.5) {
                double mn = 1e18;
                for (int pi = 0; pi < NP; pi++) {
                    double v = pd->mixF[s][k][pi] - PENS[pi] * lF;
                    if (v < mn) mn = v;
                }
                if (mn < pF) pF = mn;
            }
            double rF = fmax(pd->dF[3][s][k], fmax(filF[s][k], fmax(pd->dF[2][s][k], pF)));
            double val = fmax(rE, rF);
            if (cfg->ex_arm > 0 && pd->ex_dir[s][k] > val) val = pd->ex_dir[s][k];
            if (s == 0) U[k] = val; else V[k] = val;
        }
    }

    double ls = 1e9;
    if (test_twoarm_leaf(pd->ME, pd->MF, d_max, e_max, a_slot, U, V, &ls)) {
        if (g_want_cert && rnode_out) *rnode_out = alloc_rnode(1, 0, 0, -1, -1);
        return 1;
    }
    if (*rcnt >= max_rcnt) { *hit_cap = 1; if (ls > *best_sum) *best_sum = ls; return 0; }
    if (dep >= 14) { if (ls > *best_sum) *best_sum = ls; return 0; }
    i128 capE = S / 24, capF = S / 20;
    i128 wE = (hE_i - lE_i) >> 1; if (wE > capE) wE = capE;
    i128 wF = (hF_i - lF_i) >> 1; if (wF > capF) wF = capF;
    if (wE < (S / 500) && wF < (S / 500)) { if (ls > *best_sum) *best_sum = ls; return 0; }
    int ch_hi = -1, ch_lo = -1;
    if (4 * wE >= 3 * wF) {
        i128 mid = hE_i - wE;
        if (mid <= lE_i || mid >= hE_i) { if (ls > *best_sum) *best_sum = ls; return 0; }
        if (!rec_rect(cfg, pd, mid, hE_i, lF_i, hF_i, dep + 1, max_rcnt, rcnt, best_sum, hit_cap, &ch_hi)) return 0;
        if (!rec_rect(cfg, pd, lE_i, mid, lF_i, hF_i, dep + 1, max_rcnt, rcnt, best_sum, hit_cap, &ch_lo)) return 0;
        if (g_want_cert && rnode_out) *rnode_out = alloc_rnode(0, 0, mid, ch_hi, ch_lo);
        return 1;
    } else {
        i128 mid = hF_i - wF;
        if (mid <= lF_i || mid >= hF_i) { if (ls > *best_sum) *best_sum = ls; return 0; }
        if (!rec_rect(cfg, pd, lE_i, hE_i, mid, hF_i, dep + 1, max_rcnt, rcnt, best_sum, hit_cap, &ch_hi)) return 0;
        if (!rec_rect(cfg, pd, lE_i, hE_i, lF_i, mid, dep + 1, max_rcnt, rcnt, best_sum, hit_cap, &ch_lo)) return 0;
        if (g_want_cert && rnode_out) *rnode_out = alloc_rnode(0, 1, mid, ch_hi, ch_lo);
        return 1;
    }
}

static int basic_prune(const TwoArmCfg *cfg, const double l[5], const double r[5], int *ti_out, int *ji_out) {
    static const double JS[5] = {0.0, 0.15, 0.35, 0.60, -0.20};
    static const double TS[4] = {0.0, 0.23, 0.50, 0.75};
    for (int ti = 0; ti < 4; ti++) {
        for (int ji = 0; ji < 5; ji++) {
            Arm2 E, F;
            make_arm2(l[0], r[0], l[1], r[1], l[4], r[4], TS[ti], cfg->kE,  1, 1, &E);
            make_arm2(l[2], r[2], l[3], r[3], l[4], r[4], TS[ti], cfg->kF, -1, 1, &F);
            double fE[4], fF[4];
            arm2_fields(&E, -JS[ji], fE);
            arm2_fields(&F, -JS[ji], fF);
            double sl[9]; int ns = 0;
            for (int c = 0; c < 4; c++) { sl[ns++] = fE[c]; sl[ns++] = fF[c]; }
            if (cfg->ex_arm > 0) {
                double L = sqrt(1.0 + JS[ji]*JS[ji] + TS[ti]*TS[ti]);
                sl[ns++] = reach_law(cfg->ex_dep, -1.0, L);
            }
            qsort(sl, ns, sizeof(double), cmp_desc);
            if (sl[0] + sl[1] + sl[2] < 1.0 - g_margin) {
                if (ti_out) *ti_out = ti;
                if (ji_out) *ji_out = ji;
                return 1;
            }
        }
    }
    return 0;
}

static double g_aE_min = 0.0, g_aE_max = -1.0, g_aF_min = 0.0;
static double g_rE_min = 0.0;
static int g_x2cap = 0;

static int trim_box_i128(const TwoArmCfg *cfg, i128 l_i[5], i128 r_i[5], double l[5], double r[5]) {
    for (int i = 0; i <= 2; i += 2) {
        if (l_i[i] < l_i[i+1]) l_i[i] = l_i[i+1];
        if (r_i[i] > PI_HI_I - l_i[i+1]) r_i[i] = PI_HI_I - l_i[i+1];
        i128 cap = (r_i[i] < PI_HI_I - l_i[i]) ? r_i[i] : (PI_HI_I - l_i[i]);
        if (r_i[i+1] > cap) r_i[i+1] = cap;
    }
    for (int i = 0; i < 5; i++) {
        if (r_i[i] < l_i[i]) return 0;
        l[i] = (double)l_i[i] * INV_S;
        r[i] = (double)r_i[i] * INV_S;
    }
    double qE = fmax(0.0, 0.5 * (cos(l[0]) + cos(l[1])));
    double rE = qE * reach_law(cfg->kE, -cos(r[0]), 1.0);
    if (cfg->sym) {
        if (rE < 1.0/3.0 - 1e-4) return 0;
    } else if (g_rE_min > 0.0) {
        if (rE < g_rE_min - 1e-4) return 0;
    } else {
        double qF = fmax(0.0, 0.5 * (cos(l[2]) + cos(l[3])));
        double rF = qF * reach_law(cfg->kF, -cos(r[2]), 1.0);
        if (fmax(rE, rF) < 1.0/3.0 - 1e-4) return 0;
    }
    if (g_x2cap) {
        double c = fmax(0.0, cos(r[0]));
        double h = fmax(0.0, cos(r[1]));
        if (2.0 * c * (c + h) >= 3.0 + 1e-4) return 0;
    }
    return 1;
}

static int g_leaves = 0, g_open = 0, g_max_leaves = 300000, g_max_depth = 30, g_failfast = 0;
static double g_worst_sum = -1e9, g_worst_box[10];

static inline i128 ceil_s_from_d(double x) {
    /* Tiny +5e-6 headroom (exact verifier uses exact rE[0] and handles rmid>=hE cleanly) */
    double y = (x + 5e-6) * (double)(1LL << 30) * (double)(1LL << 30);
    return (i128)y + 1;
}

static int rec_box(const TwoArmCfg *cfg, const i128 l_in[5], const i128 r_in[5], int dep, int hint_pi, int *bnode_out) {
    if (g_failfast > 0 && g_open >= g_failfast) return 0;
    if (g_leaves + g_open >= g_max_leaves) { g_open++; return 0; }
    i128 l_i[5], r_i[5];
    double l[5], r[5];
    memcpy(l_i, l_in, sizeof(l_i)); memcpy(r_i, r_in, sizeof(r_i));
    if (!trim_box_i128(cfg, l_i, r_i, l, r)) {
        g_leaves++;
        if (g_want_cert && bnode_out) *bnode_out = alloc_bnode('T', 0, 0, 0, 0, -1, -1);
        return 1;
    }
    int bti = 0, bji = 0;
    if (dep >= 3 && basic_prune(cfg, l, r, &bti, &bji)) {
        g_leaves++;
        if (g_want_cert && bnode_out) *bnode_out = alloc_bnode('B', bti, bji, 0, 0, -1, -1);
        return 1;
    }
    double best_ls = 1e9;
    int best_pi = hint_pi;
    if (dep >= 7) {
        const Policy *pols = (cfg->kE >= 5) ? POLICIES7 : POLICIES6;
        int np_try = (dep < 15) ? 4 : (dep < 23) ? 12 : NPOL;
        int max_r  = (dep < 15) ? 2 : (dep < 23) ? 10 : 40;
        int order[NPOL], no = 0;
        int pol_hitcap[NPOL];
        for (int i = 0; i < NPOL; i++) pol_hitcap[i] = 0;
        if (hint_pi >= 0 && hint_pi < NPOL) order[no++] = hint_pi;
        for (int i = 0; i < np_try; i++) {
            if (i != hint_pi) order[no++] = i;
        }
        int n_hitcap = 0;
        for (int oi = 0; oi < no; oi++) {
            int pi = order[oi];
            PairData pd;
            compute_pair_data(cfg, l, r, &pols[pi], &pd);
            int mr = (oi == 0 && dep >= 23) ? 80 : max_r;
            double ls = -1e9; int rcnt = 0, hc = 0, rn = -1;
            int saved_rn = g_nrnodes;
            i128 hE0 = ceil_s_from_d(pd.rE[0]), hF0 = ceil_s_from_d(pd.rF[0]);
            if (rec_rect(cfg, &pd, -3 * S, hE0, -3 * S, hF0, 0, mr, &rcnt, &ls, &hc, &rn)) {
                g_leaves++;
                if (g_want_cert && bnode_out)
                    *bnode_out = alloc_bnode('P', pols[pi].kind, pols[pi].m_num, pols[pi].t_pct, 0, rn, -1);
                if (g_leaves % 2000 == 0)
                    fprintf(stderr, "  progress: leaves=%d open=%d dep=%d\n", g_leaves, g_open, dep);
                return 1;
            }
            g_nrnodes = saved_rn;
            pol_hitcap[pi] = hc;
            if (hc) n_hitcap++;
            if (!hc && ls < best_ls) { best_ls = ls; best_pi = pi; }
        }
        if (n_hitcap > 0 && dep >= 20) {
            int mr_hi = (dep >= g_max_depth) ? 450 : (dep >= 26 ? 220 : 120);
            int max_esc = (dep >= g_max_depth) ? NPOL : 4;
            int done_esc = 0;
            for (int oi = 0; oi < no && done_esc < max_esc; oi++) {
                int pi = order[oi];
                if (!pol_hitcap[pi]) continue;
                done_esc++;
                PairData pd;
                compute_pair_data(cfg, l, r, &pols[pi], &pd);
                double ls = -1e9; int rcnt = 0, hc = 0, rn = -1;
                int saved_rn = g_nrnodes;
                i128 hE0 = ceil_s_from_d(pd.rE[0]), hF0 = ceil_s_from_d(pd.rF[0]);
                if (rec_rect(cfg, &pd, -3 * S, hE0, -3 * S, hF0, 0, mr_hi, &rcnt, &ls, &hc, &rn)) {
                    g_leaves++;
                    if (g_want_cert && bnode_out)
                        *bnode_out = alloc_bnode('P', pols[pi].kind, pols[pi].m_num, pols[pi].t_pct, 0, rn, -1);
                    if (g_leaves % 2000 == 0)
                        fprintf(stderr, "  progress: leaves=%d open=%d dep=%d\n", g_leaves, g_open, dep);
                    return 1;
                }
                g_nrnodes = saved_rn;
                if (hc) best_pi = pi;
                else if (ls < best_ls) { best_ls = ls; best_pi = pi; }
            }
        }
        if (dep >= g_max_depth) {
            g_open++;
            if (g_open <= 8) {
                fprintf(stderr, "  OPEN #%d dep=%d pi=%d(%d,%d,%d) hc=%d ws=%+.5f box=[aE=%.2f..%.2f gE=%.2f..%.2f aF=%.2f..%.2f gF=%.2f..%.2f v=%.4f..%.4f]\n",
                        g_open, dep, best_pi,
                        best_pi>=0?pols[best_pi].kind:0, best_pi>=0?pols[best_pi].m_num:0, best_pi>=0?pols[best_pi].t_pct:0,
                        n_hitcap, best_ls,
                        l[0]*180/M_PI, r[0]*180/M_PI, l[1]*180/M_PI, r[1]*180/M_PI,
                        l[2]*180/M_PI, r[2]*180/M_PI, l[3]*180/M_PI, r[3]*180/M_PI,
                        l[4], r[4]);
            }
            if (best_ls < 100.0 && best_ls > g_worst_sum) {
                g_worst_sum = best_ls;
                for (int i = 0; i < 5; i++) { g_worst_box[2*i] = l[i]; g_worst_box[2*i+1] = r[i]; }
            }
            return 0;
        }
    }
    static const double W[5] = {100.0, 62.0, 95.0, 52.0, 136.0};
    int ax = 0; double best_sc = -1.0;
    for (int i = 0; i < 5; i++) {
        double sc = W[i] * (r[i] - l[i]);
        if (sc > best_sc) { best_sc = sc; ax = i; }
    }
    i128 mid = l_i[ax] + ((r_i[ax] - l_i[ax]) >> 1);
    if (mid <= l_i[ax] || mid >= r_i[ax]) { g_open++; return 0; }
    i128 rL[5], lR[5];
    memcpy(rL, r_i, sizeof(rL)); memcpy(lR, l_i, sizeof(lR));
    rL[ax] = mid; lR[ax] = mid;
    int ch0 = -1, ch1 = -1;
    int ok1 = rec_box(cfg, l_i, rL, dep + 1, best_pi, &ch0);
    int ok2 = rec_box(cfg, lR, r_i, dep + 1, best_pi, &ch1);
    if (ok1 && ok2) {
        if (g_want_cert && bnode_out) *bnode_out = alloc_bnode('S', ax, 0, 0, mid, ch0, ch1);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <label> <kE> <kF> [sym=0|1] [ex=arm:dep] [x2cap=0|1] [maxd=46] [maxl=500000] [margin=60] [tid=N] [word=W] [cert=path.json]\n", argv[0]);
        return 1;
    }
    init_tables();
    const char *label = argv[1];
    TwoArmCfg cfg = {atoi(argv[2]), atoi(argv[3]), 0, 0, 0};
    if (cfg.kE == cfg.kF) cfg.sym = 1;
    int tid_val = -1;
    const char *word_str = "";
    const char *cert_path = NULL;
    for (int i = 4; i < argc; i++) {
        if (strncmp(argv[i], "sym=", 4) == 0) cfg.sym = atoi(argv[i] + 4);
        else if (strncmp(argv[i], "ex=", 3) == 0) sscanf(argv[i] + 3, "%d:%d", &cfg.ex_arm, &cfg.ex_dep);
        else if (strncmp(argv[i], "maxd=", 5) == 0) g_max_depth = atoi(argv[i] + 5);
        else if (strncmp(argv[i], "maxl=", 5) == 0) g_max_leaves = atoi(argv[i] + 5);
        else if (strncmp(argv[i], "margin=", 7) == 0) g_margin = atoi(argv[i] + 7) * 1e-6;
        else if (strncmp(argv[i], "aEmin=", 6) == 0) g_aE_min = atof(argv[i] + 6);
        else if (strncmp(argv[i], "aEmax=", 6) == 0) g_aE_max = atof(argv[i] + 6);
        else if (strncmp(argv[i], "aFmin=", 6) == 0) g_aF_min = atof(argv[i] + 6);
        else if (strncmp(argv[i], "rEmin=", 6) == 0) g_rE_min = atof(argv[i] + 6);
        else if (strncmp(argv[i], "x2cap=", 6) == 0) g_x2cap = atoi(argv[i] + 6);
        else if (strncmp(argv[i], "failfast=", 9) == 0) g_failfast = atoi(argv[i] + 9);
        else if (strncmp(argv[i], "tid=", 4) == 0) tid_val = atoi(argv[i] + 4);
        else if (strncmp(argv[i], "word=", 5) == 0) word_str = argv[i] + 5;
        else if (strncmp(argv[i], "cert=", 5) == 0) { cert_path = argv[i] + 5; g_want_cert = 1; }
    }
    setvbuf(stdout, NULL, _IOLBF, 0);
    setvbuf(stderr, NULL, _IOLBF, 0);
    i128 l0[5] = {
        (i128)(g_aE_min * (double)(1LL << 30) * (double)(1LL << 30)),
        0,
        (i128)(g_aF_min * (double)(1LL << 30) * (double)(1LL << 30)),
        0, 0
    };
    i128 r0[5] = {
        (g_aE_max > 0.0) ? (i128)(g_aE_max * (double)(1LL << 30) * (double)(1LL << 30)) : PI_HI_I,
        HALF_HI_I, PI_HI_I, HALF_HI_I, S
    };
    double t0 = (double)clock() / CLOCKS_PER_SEC;
    int root_bn = -1;
    int ok = rec_box(&cfg, l0, r0, 0, 0, &root_bn);
    double dt = (double)clock() / CLOCKS_PER_SEC - t0;
    printf("=== %s (kE=%d kF=%d sym=%d ex=%d:%d x2cap=%d maxd=%d) === leaves=%d open=%d rnodes=%d dt=%.2fs %s",
           label, cfg.kE, cfg.kF, cfg.sym, cfg.ex_arm, cfg.ex_dep, g_x2cap, g_max_depth,
           g_leaves, g_open, g_nrnodes, dt, ok ? "CLOSED!!" : "OPEN");
    if (!ok) {
        printf(" ws=%+.4f box=[aE=%.1f..%.1f gE=%.1f..%.1f aF=%.1f..%.1f gF=%.1f..%.1f v=%.2f..%.2f]",
               g_worst_sum,
               g_worst_box[0]*180/M_PI, g_worst_box[1]*180/M_PI,
               g_worst_box[2]*180/M_PI, g_worst_box[3]*180/M_PI,
               g_worst_box[4]*180/M_PI, g_worst_box[5]*180/M_PI,
               g_worst_box[6]*180/M_PI, g_worst_box[7]*180/M_PI,
               g_worst_box[8], g_worst_box[9]);
    }
    printf("\n");
    if (ok && cert_path && root_bn >= 0) {
        FILE *f = fopen(cert_path, "w");
        if (!f) { fprintf(stderr, "Failed to open cert %s\n", cert_path); return 4; }
        fprintf(f, "{\"format\":\"topic23_twoarm_cert_v1\",\"scale_bits\":60,\"label\":\"%s\",\"tid\":%d,\"word\":\"%s\","
                   "\"kE\":%d,\"kF\":%d,\"sym\":%d,\"ex_arm\":%d,\"ex_dep\":%d,\"x2cap\":%d,\"rEmin_10k\":%d,",
                label, tid_val, word_str, cfg.kE, cfg.kF, cfg.sym, cfg.ex_arm, cfg.ex_dep, g_x2cap,
                (int)llround(g_rE_min * 10000.0));
        fputs("\"root_l\":[", f);
        for (int i = 0; i < 5; i++) { if (i) fputc(',', f); fprint_i128(f, l0[i]); }
        fputs("],\"root_r\":[", f);
        for (int i = 0; i < 5; i++) { if (i) fputc(',', f); fprint_i128(f, r0[i]); }
        fputs("],\"tree\":", f);
        write_box_json(f, root_bn);
        fputs("}\n", f);
        fclose(f);
        printf("WROTE CERT %s (bnodes=%d rnodes=%d)\n", cert_path, g_nbnodes, g_nrnodes);
    }
    return ok ? 0 : 2;
}
