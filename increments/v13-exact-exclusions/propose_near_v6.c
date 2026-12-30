/*
 * Wave-1 v4 fast C proposer for Topic 23 (12-vertex calibrations + 13-vertex d=12, d=11, d=10 closures).
 *
 * Exact root-cause fixes & upgrades over v3:
 *   1. Fixed `Before` mode completely (matching 0thomas `ref_0thomas_run.py` lines 4888-4939):
 *      - Uses exact `/64` directional grid (JJ0 = {7,11,17,23,31,42,54,73,96,128,173}/64 for Before,
 *        plus fine `/64` directions for Solo), and REMOVES the bogus `if (tv > 8.0) return 0;` & `T0_0 > 1.5` aborts!
 *      - Fixes `T0_0` sign bug at `j = -m` (`ny0 = -m < 0` for `m > 0` uses `yd`, NOT `yu`; `band_cut > 0` uses `max(0, m)*yd - 1`).
 *      - Implements exact `m < 0 && has_W` primary-mark `minus(W) = (1 - m*c, -c)` coning + direct + cut tests!
 *      - Fixes `compute_pred` backward reach to include `ash` and optional `extra_pos` extra leaf!
 *   2. Implements TRUE whole-projection direct convex-layer comparison `direct_pt_c` (with optional U-cut AND V-cap),
 *      replacing v3's broken `orient_both` (which always returned 0 when q > 0)!
 *   3. Implements 0thomas `cliptest` / `Capped` (`clipping` using certified opposite-side slope `-w` or `-g`)
 *      and `extras`, plus higher shears up to `m = 512/256 = 2.0`, `NG = 1024`, `PENS` with both 9 and 16,
 *      and unconditional reach caps from R on `sup_from_box_law` and `arc_support`.
 *   4. Supports optional extra 1-step leaf `extra=E` attached at `P_E` (`1 <= E <= al-1`), or 2-step side branch,
 *      enabling direct testing of `d=11 h=11` (10 trees), `d=11 h=10` (11 trees), `d=10 h=10` (21 trees), `d=10 h=9` (4 trees)!
 *
 * Compile: gcc -O3 -Wall -o propose_fast_v4 propose_fast_v4.c -lm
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
static double g_margin = 0.0025; /* safety cushion so every C leaf passes zero-float exact integer verification! */

static i128 dbl_to_S(double x) {
    double hi = (double)((int64_t)(1LL << 30));
    return (i128)llround(x * hi * hi);
}

/* Exact /64 directional grids: JJ0 (11 pts, 0thomas exact) and J64_SOLO (17 pts in /64) */
static const int JJ0[11] = {7, 11, 17, 23, 31, 42, 54, 73, 96, 128, 173};
#define NJJ 11
static const int J64_SOLO[17] = {5, 7, 11, 15, 17, 23, 31, 42, 54, 73, 96, 128, 173, 216, 272, 352, 480};
#define NJ_MAX 17

static const double WEIGHTS[14] = {0.125, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0};
#define NW 14
static const double PENS[6] = {1.0/16.0, 0.25, 1.0, 4.0, 9.0, 16.0};
#define NP 6

/* 0thomas PathTest.moves + higher shears (410, 448, 480, 512) + negative shears */
static const int MOVES_MAIN[] = {
    320, 265, 366, 210, 140, 80, 0, 292, 238, 167, 118, 346, 380, 183, 312, 253,
    410, 448, 480, 512, 282, 296, 240, 307, 192, -40, -64, -80, -112
};
static const int NMOVES_MAIN = 29;
static const int MOVES_BEF0[] = {
    320, 265, 366, 210, 140, 80, 0, 292, 238, 167, 118, 346, 380, 183, 312, 253,
    410, 448, 480
};
static const int NMOVES_BEF0 = 19;
static const int MOVES_MID[]  = {160, 224, 112, 80, 180, 144, 0, 64, 256, 312, 40, 96, 124, 206, 270, 240, 350};
static const int NMOVES_MID = 17;
static const int MOVES_HI[]   = {64, 0, 128, 40, -80, -112, 96, 160, -40, -64, 145, 192, 52, 224, 70, -96, -144};
static const int NMOVES_HI = 17;
static const int MOVES_HI4[]  = {100, 64, 125, 90, 30, 40, 120, 0, -40, -64, -80, -112, 175, 155, -96, 145, 192};
static const int NMOVES_HI4 = 17;
static const int MOVES_NEAR[] = {
    194, 138, 245, 112, 290, 0, 162, 94, 219, 125, 320, 265, 203, 175, 149, 80,
    366, 238, 183, 64, 40, -40, -80, -112, 346, 380, 410
};
static const int NMOVES_NEAR = 27;

/* Precomputed exact law tables at NG=1024 (matching 0thomas COUNT=1024) */
#define NG 1024
#define NG_MIX 256
#define NRC 64
typedef struct { double A, B; } AB;
typedef struct { double Z, P, Q; } ZPQ;
static AB LAW_UNC[14][NG];
static AB LAW_J1[14][NW][NG];
static AB LAW_J2[14][NW][NG];
static ZPQ MIX_TAB[14][NRC][NG_MIX];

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
    for (int k = 0; k <= 13; k++) {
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
        if (k >= 1 && k <= 12) {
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

static inline int ang_bin(double x, double y, int nbins) {
    if (y <= 1e-15) return 0;
    double c = x / y;
    if (c >= 1.0) return 0;
    if (c <= -1.0) return nbins - 1;
    int b = (int)(acos(c) * nbins / M_PI);
    return b < 0 ? 0 : (b >= nbins ? nbins - 1 : b);
}

static double reach_law(int k, double x, double L) {
    if (k <= 0) return x > 0.0 ? x : 0.0;
    if (k == 1) { double v = 0.5 * (x + L); return v > 0.0 ? v : 0.0; }
    int b = ang_bin(x, L, NG);
    double v = LAW_UNC[k][b].A * L + LAW_UNC[k][b].B * x;
    return v > 0.0 ? v : 0.0;
}

static double joint_law_1(int k, int wi, double x, double L) {
    if (k < 2) return 1e18;
    int b = ang_bin(x, L, NG);
    double v = LAW_J1[k][wi][b].A * L + LAW_J1[k][wi][b].B * x;
    return v > 0.0 ? v : 0.0;
}

static double joint_law_2(int k, int wi, double x, double L) {
    if (k < 3) return 1e18;
    int b = ang_bin(x, L, NG);
    double v = LAW_J2[k][wi][b].A * L + LAW_J2[k][wi][b].B * x;
    return v > 0.0 ? v : 0.0;
}

static double combine_mix(int k, double x, double B2, double C2) {
    if (k <= 0) return 1e18;
    double norm = sqrt(B2);
    int ri = (int)(NRC * sqrt(C2 / B2));
    if (ri < 0) ri = 0;
    if (ri >= NRC) ri = NRC - 1;
    int gi = ang_bin(x, norm, NG_MIX);
    ZPQ e = MIX_TAB[k][ri][gi];
    double v = e.Z * x + sqrt(e.P * B2 + e.Q * C2);
    return v > 0.0 ? v : 0.0;
}

typedef struct {
    int n_pos;
    double pl, ph, gl, gh;
    double c0, c1, y0, y1, r_lo, r_hi, rad0, rad1, err;
    double x_lo, x_hi, y_lo, y_hi;
} Box;

static void make_box(int n_pos, double pl, double ph, double gl, double gh, Box *bx) {
    bx->n_pos = n_pos;
    bx->pl = pl; bx->ph = ph; bx->gl = gl; bx->gh = gh;
    bx->c0 = cos(pl); bx->c1 = cos(ph);
    bx->y0 = sin(pl); bx->y1 = sin(ph);
    bx->rad0 = pow(cos(pl / n_pos), n_pos) * cos(gl);
    bx->rad1 = pow(cos(ph / n_pos), n_pos) * cos(gl);
    bx->r_hi = bx->rad0;
    bx->r_lo = pow(cos(ph / n_pos), n_pos) * cos(gh);
    bx->err = 0.25 * (ph - pl) * (ph - pl);
    bx->x_hi = bx->c0 >= 0 ? bx->r_hi * bx->c0 : bx->r_lo * bx->c0;
    bx->x_lo = bx->c1 >= 0 ? bx->r_lo * bx->c1 : bx->r_hi * bx->c1;
    double sl = fmin(bx->y0, bx->y1);
    double sh = (pl <= M_PI * 0.5 && M_PI * 0.5 <= ph) ? 1.0 : fmax(bx->y0, bx->y1);
    bx->y_lo = bx->r_lo * sl; bx->y_hi = bx->r_hi * sh;
}

static inline void box_dots(const Box *bx, double b, double j, double *v0, double *v1) {
    *v0 = -b * bx->c0 + bx->y0 * j;
    *v1 = -b * bx->c1 + bx->y1 * j;
}

static double sup_from_R_law(int k, double nx, double ny) {
    if (k <= 0) return nx;
    return reach_law(k, nx, hypot(nx, ny));
}

static double sup_from_box_law(const Box *bx, int k, double nx, double ny) {
    double L = hypot(nx, ny);
    double res;
    if (k <= 0) {
        res = (nx >= 0 ? nx * bx->x_hi : nx * bx->x_lo) + (ny >= 0 ? ny * bx->y_hi : ny * bx->y_lo);
        if (k < 0) return res > 0.0 ? res : 0.0;
    } else {
        double v0 = nx * bx->c0 + ny * bx->y0;
        double v1 = nx * bx->c1 + ny * bx->y1;
        double a0 = bx->rad0 * reach_law(k, v0, L);
        double a1 = bx->rad1 * reach_law(k, v1, L);
        res = fmax(a0, a1) + L * bx->err;
    }
    /* Cap by unconditional (n_pos + k)-step reach from R (matching 0thomas PathTest.raw) */
    double rcap = sup_from_R_law(bx->n_pos + (k > 0 ? k : 0), nx, ny);
    return res < rcap ? res : rcap;
}

typedef struct { double xl, xh, Mh, yl, yh; } Seg;
typedef struct { Seg segs[20]; int n; } Arc;

static int earlier_arc_enclosure(int n_pos, int i, double pl, double ph, double gl, double gh,
                                 double x_lb, Arc *out) {
    int b = n_pos - i;
    if (i == 2 && n_pos >= 4 && x_lb < -0.125) x_lb = -0.125;
    double th_max = (double)i * M_PI / (i + 1);
    double pk_l = (double)i * pl / n_pos, pk_h = (double)i * ph / n_pos;
    double cgh = cos(gh), cn_pl = pow(cos(pl / n_pos), n_pos), cn_ph = pow(cos(ph / n_pos), n_pos);
    double r_lo = cn_ph * cgh;
    #define OK_EQ6(th) ({ \
        double _t = (th); int _ok = 1; \
        if (_t < 0.0 || _t > th_max) _ok = 0; \
        else { \
            double _M = pow(cos(_t / i), i); \
            if (_t < pk_l) { double _ad = pl - _t; _ok = (_ad < b * M_PI * 0.5 && _M * pow(cos(_ad / b), b) >= cn_pl * cgh - 1e-11); } \
            else if (_t > pk_h) { double _ad = _t - ph; _ok = (_ad < b * M_PI * 0.5 && _M * pow(cos(_ad / b), b) >= cn_ph * cgh - 1e-11); } \
        } _ok; })
    #define OK_X(th) (pow(cos((th) / i), i) * cos(th) >= x_lb - 1e-11)

    double hi_l = fmin(th_max, pk_l), tlo = 0.0;
    if (hi_l > 0.0 && !OK_EQ6(hi_l)) return 0;
    if (!OK_EQ6(0.0)) {
        double lo = 0.0, hi = hi_l;
        for (int it = 0; it < 28; it++) { double m = 0.5*(lo+hi); if (OK_EQ6(m)) hi = m; else lo = m; }
        tlo = lo;
    }
    double lo_r = fmax(0.0, pk_h), thi = th_max;
    if (lo_r <= th_max) {
        if (!OK_EQ6(lo_r)) return 0;
        if (!OK_EQ6(th_max)) {
            double lo = lo_r, hi = th_max;
            for (int it = 0; it < 28; it++) { double m = 0.5*(lo+hi); if (OK_EQ6(m)) lo = m; else hi = m; }
            thi = hi;
        }
    }
    if (!OK_X(tlo)) return 0;
    if (!OK_X(thi)) {
        double lo = tlo, hi = thi;
        for (int it = 0; it < 28; it++) { double m = 0.5*(lo+hi); if (OK_X(m)) lo = m; else hi = m; }
        thi = hi;
    }
    if (tlo > thi + 1e-12) return 0;
    int M_seg = 20;
    double dt = (thi - tlo) / M_seg, pmid = 0.5*(pl+ph), dphi = 0.5*(ph-pl), cp = cos(pmid), sp = sin(pmid);
    double pad = 0.25 * dt * dt;
    out->n = 0;
    for (int k = 0; k < M_seg; k++) {
        double ta = tlo + k*dt, tb = tlo + (k+1)*dt;
        double Ma = pow(cos(ta/i), i), Mb = pow(cos(tb/i), i);
        double xa = fmin(1.0, Ma*cos(ta) + pad), xb = fmax(x_lb, Mb*cos(tb) - pad);
        double Mh = fmin(1.0, Ma + 0.5 * pad);
        double ym = fmin(fmax(Ma*sin(ta), Mb*sin(tb)) + pad, Mh);
        double yl = sp >= (1.0/32.0) ? fmax(-ym, (b*r_lo - (b - 1.0 + dphi)*Mh - cp*(cp>=0 ? xa : xb))/sp) : -2.0;
        out->segs[out->n++] = (Seg){xb, xa, Mh, yl, ym};
    }
    return 1;
}

/* Support of P_i (extra_steps=0) or S_{extra_steps}(P_i) (extra_steps=1 or 2) from arc enclosure, capped by R reach */
static double arc_support_ext(const Arc *a, int i_pos, int extra_steps, double nx, double ny) {
    double L = hypot(nx, ny);
    double best = -1e18;
    for (int k = 0; k < a->n; k++) {
        const Seg *s = &a->segs[k];
        double dot_hi = (nx >= 0 ? nx * s->xh : nx * s->xl) + (ny >= 0 ? ny * s->yh : ny * s->yl);
        double v;
        if (extra_steps <= 0) {
            v = dot_hi;
        } else if (extra_steps == 1) {
            v = 0.5 * (dot_hi + L * s->Mh);
            if (v < 0.0) v = 0.0;
        } else {
            v = s->Mh * reach_law(extra_steps, dot_hi / fmax(1e-12, s->Mh), L);
        }
        if (v > best) best = v;
    }
    double rcap = sup_from_R_law(i_pos + (extra_steps > 0 ? extra_steps : 0), nx, ny);
    return best < rcap ? best : rcap;
}

static inline double arc_support(const Arc *a, int i_pos, double nx, double ny) {
    return arc_support_ext(a, i_pos, 0, nx, ny);
}

typedef struct { double x, y; } Pt;

static int two_line_landmarks(int n_pos, const Arc *arcs, double x_lo_q, double x_hi_q, double y_lo_q, Pt *out) {
    int cnt = 0;
    out[cnt++] = (Pt){1.0, 0.0};
    double p = 0.0, q = 0.0;
    if (y_lo_q > 0.0 && x_hi_q < 1.0 - 1e-4) {
        p = x_hi_q > 0.0 ? x_hi_q : 0.0;
        q = y_lo_q * (1.0 - p) / fmax(1e-9, 1.0 - x_lo_q);
        if (q > 1.0) q = 1.0;
        if (q > 1e-5) out[cnt++] = (Pt){p, q};
    }
    for (int i = n_pos - 1; i >= 1; i--) {
        const Arc *a = &arcs[i];
        int skip = 0; double s = 10.0;
        for (int m = 0; m < a->n; m++) {
            if (1.0 - a->segs[m].xl <= 1e-5) { skip = 1; break; }
            double sv = a->segs[m].yl / (1.0 - a->segs[m].xl);
            if (sv < s) s = sv;
        }
        if (skip || s <= 1e-5) continue;
        if (s > 10.0) s = 10.0;
        double LH[2][2] = {{p, q}, {0.0, 0.0}};
        for (int t = 0; t < 2; t++) {
            double L = LH[t][0], H = LH[t][1], k = 10.0;
            for (int m = 0; m < a->n; m++) {
                double dy = a->segs[m].yl - H;
                double sp = (dy >= 0 ? a->segs[m].xh : a->segs[m].xl) - L;
                if (sp > 0.0) { double kv = dy / sp; if (kv < k) k = kv; }
            }
            if (k < -10.0) k = -10.0;
            if (k > 10.0) k = 10.0;
            if (s + k > 1e-3) {
                double v = ((s - H) + k * L) / (s + k);
                if (v <= p + 5e-4 || v >= 1.0 - 5e-4) continue;
                double w = fmin(s * (1.0 - v), H + k * (v - L));
                if (w > 0.0 && w <= 1.0 && w * (1.0 - p) > q * (1.0 - v)) {
                    p = v; q = w;
                    out[cnt++] = (Pt){p, q};
                    break;
                }
            }
        }
    }
    return cnt;
}

static double row_val(int rid, double j, int n_pos, const Box *bx, const Arc *arcs,
                      int has_c, double delta, double a, const Pt *orig, int norig) {
    if (rid == 0) return j;
    if (rid == 1) return -j / 3.0;
    if (rid == 2) return (j >= 0 ? j * bx->x_lo : j * bx->x_hi) + bx->y_lo;
    if (rid >= 3 && rid < 3 + n_pos - 1) {
        int i = rid - 2;
        const Arc *ar = &arcs[i];
        double mn = 1e18;
        for (int k = 0; k < ar->n; k++) {
            double v = (j >= 0 ? j * ar->segs[k].xl : j * ar->segs[k].xh) + ar->segs[k].yl;
            if (v < mn) mn = v;
        }
        return mn < -260.0 ? -260.0 : mn;
    }
    if (rid >= 3 + n_pos - 1 && rid < 3 + n_pos - 1 + norig) {
        int idx = rid - (3 + n_pos - 1);
        return orig[idx].y + j * orig[idx].x;
    }
    if (!has_c) return -260.0;
    int qi = rid - (3 + n_pos - 1 + norig);
    double q = (qi + 1) * 4.0 / 64.0;
    double kv = j - delta;
    if (kv <= 1e-6) return -12.0;
    double v;
    if (n_pos == 3) {
        v = a - kv / 8.0 + 0.5 * q * j - q * q * (1.0 + j * j) / (2.0 * kv);
    } else {
        double g = hypot(kv - 2.0 * q * j, -2.0 * q);
        v = a - (kv + g) * (kv + g) / (16.0 * kv);
    }
    v /= (1.0 - q);
    return v < -260.0 ? -260.0 : v;
}

/* Exact 0thomas Gen.init for n_pos <= 5 (pack(4) + combos at n=3,4), else two_line_landmarks */
static int build_gen_marks(int n_pos, const Box *bx, const Arc *arcs, Pt *out) {
    Pt orig[16];
    int norig = two_line_landmarks(n_pos, arcs, bx->x_lo, bx->x_hi, bx->y_lo, orig);
    if (n_pos > 5) {
        for (int i = 0; i < norig; i++)
            for (int j = i + 1; j < norig; j++)
                if (orig[j].x < orig[i].x) { Pt t = orig[i]; orig[i] = orig[j]; orig[j] = t; }
        memcpy(out, orig, norig * sizeof(Pt));
        return norig;
    }
    int has_c = 0; double delta = 0.0, a = 0.0;
    if ((n_pos == 3 || n_pos == 4) && bx->y0 > 0.125 && bx->y1 > 0.125) {
        double r_eff = bx->r_lo - 0.25 * (bx->ph - bx->pl) * (bx->ph - bx->pl);
        if (r_eff > 0.0) {
            double yl = fmin((r_eff - bx->c0*(-0.125))/bx->y0, (r_eff - bx->c1*(-0.125))/bx->y1);
            double yr = fmin((r_eff - bx->c0*1.0)/bx->y0, (r_eff - bx->c1*1.0)/bx->y1);
            if (yl >= -5.0 && yr >= -5.0) {
                delta = (yl - yr) / 1.125;
                a = yr + delta;
                if (fabs(delta) <= 5.0 && fabs(a) <= 6.0) has_c = 1;
            }
        }
    }
    double js[170]; int njs = 0;
    js[njs++] = -6.0;
    for (int k = -48; k < -4; k += 2) js[njs++] = (k * 8) / 128.0;
    for (int k = -32; k <= 80; k++) js[njs++] = (k * 4) / 128.0;
    for (int k = 84; k <= 192; k += 6) js[njs++] = (k * 4) / 128.0;
    /* deduplicate js */
    int ujs = 0;
    for (int i = 0; i < njs; i++) {
        if (ujs == 0 || js[i] > js[ujs - 1] + 1e-9) js[ujs++] = js[i];
    }
    njs = ujs;

    int nrows = 3 + (n_pos - 1) + norig + (has_c ? 8 : 0);
    int winr[170]; double winv[170];
    for (int k = 0; k < njs; k++) {
        int br = 0; double bv = row_val(0, js[k], n_pos, bx, arcs, has_c, delta, a, orig, norig);
        for (int r = 1; r < nrows; r++) {
            double v = row_val(r, js[k], n_pos, bx, arcs, has_c, delta, a, orig, norig);
            if (v > bv) { bv = v; br = r; }
        }
        winr[k] = br; winv[k] = bv;
    }
    double kj[360], kv[360]; int nk = 0;
    for (int k = 0; k < njs - 1; k++) {
        kj[nk] = js[k]; kv[nk] = winv[k]; nk++;
        if (winr[k] != winr[k + 1]) {
            double r0j1 = row_val(winr[k], js[k+1], n_pos, bx, arcs, has_c, delta, a, orig, norig);
            double r1j0 = row_val(winr[k+1], js[k], n_pos, bx, arcs, has_c, delta, a, orig, norig);
            double den = (winv[k] - r0j1) - (r1j0 - winv[k+1]);
            double t = (fabs(den) > 1e-9) ? (winv[k] - r1j0) / den : 0.5;
            if (t <= 0.0 || t >= 1.0) t = 0.5;
            kj[nk] = js[k] + t * (js[k+1] - js[k]);
            kv[nk] = fmin(winv[k] + t * (r0j1 - winv[k]), r1j0 + t * (winv[k+1] - r1j0));
            nk++;
        }
    }
    kj[nk] = js[njs - 1]; kv[nk] = winv[njs - 1]; nk++;
    double xs[164], ys[164]; int nx = 0;
    for (int xi = -35; xi < 128; xi++) {
        double x = xi / 128.0;
        double y = fmin(1.0, fmin(6.0 * (1.0 - x), 2.0 + 6.0 * x));
        for (int k = 0; k < nk; k++) { double v = kv[k] - kj[k] * x; if (v < y) y = v; }
        if (y < 0.0) y = 0.0;
        xs[nx] = x; ys[nx] = y; nx++;
    }
    double bot[164], top[164], bv[164], tv[164];
    for (int i = 0; i < nx; i++) { bot[i] = -1.0/3.0; top[i] = 1.0; bv[i] = 0.0; tv[i] = 0.0; }
    int cnt = 0;
    out[cnt++] = (Pt){1.0, 0.0};
    for (int it = 0; it < 4; it++) {
        double best = 0.0; int bi = -1;
        for (int i = 0; i < nx; i++) {
            double sc = (top[i] - xs[i]) * (ys[i] - bv[i]) - (xs[i] - bot[i]) * (tv[i] - ys[i]);
            if (sc > best) { best = sc; bi = i; }
        }
        if (bi < 0) break;
        double qx = xs[bi], qy = ys[bi];
        out[cnt++] = (Pt){qx, qy};
        for (int i = 0; i < nx; i++) {
            if (qx < xs[i] && qx > bot[i]) { bot[i] = qx; bv[i] = qy; }
            else if (qx > xs[i] && qx < top[i]) { top[i] = qx; tv[i] = qy; }
            else if (qx == xs[i]) { bot[i] = qx; bv[i] = qy; top[i] = qx; tv[i] = qy; }
        }
    }
    /* Sort by x ascending */
    for (int i = 0; i < cnt; i++)
        for (int j = i + 1; j < cnt; j++)
            if (out[j].x < out[i].x) { Pt t = out[i]; out[i] = out[j]; out[j] = t; }
    return cnt;
}

static double cap_zmax(double d_max, double e_max, double a_cap) {
    if (a_cap >= d_max || e_max <= a_cap) return 1.0;
    double zm = 2.0 * (d_max + 2.0 * a_cap) / (d_max + 3.0 * a_cap);
    if (e_max < d_max) {
        double Fe = sqrt(fmax(0.0, pow(e_max - a_cap, 3) * (e_max + 3.0 * a_cap)));
        double Fd = sqrt(fmax(0.0, pow(d_max - a_cap, 3) * (d_max + 3.0 * a_cap)));
        if (Fd > 0.0) zm = fmin(zm, fmax(1.0, (d_max - a_cap) / (d_max - e_max) * (1.0 - Fe / Fd)));
    }
    return zm;
}

static void side_pair_j64(const int *j64, int nj, const double *sp, int has_cut, double bx, double by, double g,
                          double tl, double th, double *ul, double *uh) {
    double tm = 0.5 * (tl + th);
    int bi = 0; double bv = (sp[0] - tm) * 64.0 / j64[0];
    for (int k = 1; k < nj; k++) {
        double v = (sp[k] - tm) * 64.0 / j64[k];
        if (v < bv) { bv = v; bi = k; }
    }
    double invj = 64.0 / j64[bi];
    *ul = (sp[bi] - tl) * invj;
    *uh = (sp[bi] - th) * invj;
    if (has_cut) {
        double cl = by + g * (bx + tl), ch = by + g * (bx + th);
        if (cl + ch < *ul + *uh) { *ul = cl; *uh = ch; }
    }
}

static void side_pair_z_j64(const int *j64, int nj, const double *sp, int has_cut, double bx, double by, double g,
                            double d_max, double ac, double zl, double zh, double *ul2, double *uh2) {
    double zfl = d_max * zl - (d_max - ac), zfh = d_max * zh - (d_max - ac);
    double fm = d_max - (d_max - ac) / (0.5 * (zl + zh));
    int bi = 0; double bv = (sp[0] - fm) * 64.0 / j64[0];
    for (int k = 1; k < nj; k++) {
        double v = (sp[k] - fm) * 64.0 / j64[k];
        if (v < bv) { bv = v; bi = k; }
    }
    double invj = 64.0 / j64[bi];
    *ul2 = (sp[bi] * zl - zfl) * invj;
    *uh2 = (sp[bi] * zh - zfh) * invj;
    if (has_cut) {
        double cl2 = by * zl + g * (bx * zl + zfl), ch2 = by * zh + g * (bx * zh + zfh);
        if (cl2 + ch2 < *ul2 + *uh2) { *ul2 = cl2; *uh2 = ch2; }
    }
}

static int slope_pt_j64(double A, double a, double B, double b, double d_max, double e_max,
                        double ac_base, const int *j64, int nj, const double *sp,
                        int has_cut, double bx, double by, double cg, double *g_out) {
    if (A <= B + 1e-6 || B < -1e-12) return 0;
    if (B < 0.0) B = 0.0;
    if (A * b <= B * a + 1e-7) return 0;
    double lam = (b - a) / (A - B);
    double t0 = A / 3.0;
    if (d_max <= t0) { *g_out = -12.0; return 1; }
    double ac = fmax(ac_base, t0);
    int cap_on = (ac < d_max - 1e-12);
    for (int idx = 0; idx < 20; idx++) {
        double tl = t0 + (d_max - t0) * idx / 20.0, th = t0 + (d_max - t0) * (idx + 1) / 20.0;
        double ul, uh; side_pair_j64(j64, nj, sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
        if (a + lam*(A + tl) - ul <= 0.5 * g_margin || a + lam*(A + th) - uh <= 0.5 * g_margin) return 0;
    }
    double G = 0.0, t_g0 = fmin(t0, B / 3.0);
    int ng = 16;
    if (t0 > t_g0 + 1e-12) {
        for (int idx = 0; idx < ng; idx++) {
            double tl = t_g0 + (t0 - t_g0)*idx/ng, th = t_g0 + (t0 - t_g0)*(idx+1)/ng;
            double ul, uh; side_pair_j64(j64, nj, sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
            double p = a + lam*(A + tl) - ul, q = a + lam*(A + th) - uh;
            if (p > 0.0 && q > 0.0) {
                double L = th - tl;
                G += L * ((3*tl+th)*p*p + 2*(tl+th)*p*q + (tl+3*th)*q*q);
            }
        }
    }
    double D = 0.0, mr = 10000.0;
    if (ac > t0 + 1e-12) {
        for (int idx = 0; idx < ng; idx++) {
            double tl = t0 + (ac - t0)*idx/ng, th = t0 + (ac - t0)*(idx+1)/ng;
            double ul, uh; side_pair_j64(j64, nj, sp, has_cut, bx, by, cg, tl, th, &ul, &uh);
            double p = a + lam*(A + tl) - ul, q = a + lam*(A + th) - uh;
            if (p < 0.0 || q < 0.0) { p = 0.0; q = 0.0; }
            double L = th - tl;
            double g0 = G, g1 = G + 3*L*tl*p*p, g2 = G + L*((3*tl+th)*p*p + 2*tl*p*q);
            double g3 = G + L*((3*tl+th)*p*p + 2*(tl+th)*p*q + tl*q*q);
            double g4 = G + L*((3*tl+th)*p*p + 2*(tl+th)*p*q + (tl+3*th)*q*q);
            double Pu = A + tl, Qu = A + th;
            double d0 = D, d1 = D + 3*L*tl*Pu*Pu, d2 = D + L*((3*tl+th)*Pu*Pu + 2*tl*Pu*Qu);
            double d3 = D + L*((3*tl+th)*Pu*Pu + 2*(tl+th)*Pu*Qu + tl*Qu*Qu);
            double d4 = D + L*((3*tl+th)*Pu*Pu + 2*(tl+th)*Pu*Qu + (tl+3*th)*Qu*Qu);
            double gv[5] = {g0,g1,g2,g3,g4}, dv[5] = {d0,d1,d2,d3,d4};
            for (int m = 0; m < 5; m++) if (dv[m] > 0.0) { double r = gv[m]/dv[m]; if (r < mr) mr = r; }
            G = g4; D = d4;
        }
    }
    if (cap_on) {
        double zm = cap_zmax(d_max, e_max, ac), wb = (d_max - ac)*(d_max + 3.0*ac);
        int nz = 12;
        for (int idx = 0; idx < nz; idx++) {
            double zl = 1.0 + (zm - 1.0)*idx/nz, zh = 1.0 + (zm - 1.0)*(idx+1)/nz;
            double ul2, uh2;
            side_pair_z_j64(j64, nj, sp, has_cut, bx, by, cg, d_max, ac, zl, zh, &ul2, &uh2);
            double zfl = d_max*zl - (d_max - ac), zfh = d_max*zh - (d_max - ac);
            double l0 = a*zl + lam*(A*zl + zfl) - ul2, l1 = a*zh + lam*(A*zh + zfh) - uh2;
            if (l0 < 0.0 || l1 < 0.0) { l0 = 0.0; l1 = 0.0; }
            double u0 = A*zl + zfl, u1 = A*zh + zfh;
            double r0 = (G + wb*l0*l0)/(D + wb*u0*u0), r1 = (G + wb*l0*l1)/(D + wb*u0*u1), r2 = (G + wb*l1*l1)/(D + wb*u1*u1);
            if (r0 < mr) mr = r0;
            if (r1 < mr) mr = r1;
            if (r2 < mr) mr = r2;
        }
    }
    double g_lo = fmax(-12.0, lam - sqrt(fmax(0.0, mr)) + 1e-6);
    if (g_lo > lam - 1e-9 || g_lo > 12.0) return 0;
    *g_out = g_lo;
    return 1;
}

/* TRUE 0thomas whole-projection direct convex-layer comparison orient(P, Q, U, C, cut_u, V_or_CappedV) */
static int direct_pt_j64(double A, double p, double B, double q, double d_max, double e_max, double ac_base,
                         const int *j64, int nj,
                         const double *sp_u, int has_cut_u, double ux, double uy, double ug,
                         const double *sp_v, int has_cap_v, double vx, double vy, double vg) {
    /* Note: for Capped(V, (PA, Pp), slope_g), -y <= -Pp + (-slope_g)*(PA + t),
     * so pass vx = PA, vy = -Pp, vg = -slope_g into side_pair_j64 for sp_v! */
    if (A <= B + 1e-6 || B < -1e-12) return 0;
    if (B < 0.0) B = 0.0;
    if (A * q <= B * p + 1e-7) return 0;
    double lam = (q - p) / (A - B);
    double t0 = A / 3.0;
    if (d_max <= t0) return 1;
    double ac = fmax(ac_base, t0);
    int cap_on = (ac < d_max - 1e-12);
    double t_end = cap_on ? ac : d_max;

    for (int idx = 0; idx < 24; idx++) {
        double tl = t0 + (d_max - t0) * idx / 24.0, th = t0 + (d_max - t0) * (idx + 1) / 24.0;
        double ul, uh; side_pair_j64(j64, nj, sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
        if (p + lam*(A + tl) - ul <= 0.5 * g_margin || p + lam*(A + th) - uh <= 0.5 * g_margin) return 0;
    }

    double G = 0.0, t_g0 = fmin(t0, B / 3.0);
    int ng = 16;
    if (t0 > t_g0 + 1e-12) {
        for (int idx = 0; idx < ng; idx++) {
            double tl = t_g0 + (t0 - t_g0)*idx/ng, th = t_g0 + (t0 - t_g0)*(idx+1)/ng;
            double ul, uh; side_pair_j64(j64, nj, sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
            double l0 = p + lam*(A + tl) - ul, l1 = p + lam*(A + th) - uh;
            if (l0 > 0.0 && l1 > 0.0) {
                double L = th - tl;
                G += L * ((3*tl+th)*l0*l0 + 2*(tl+th)*l0*l1 + (tl+3*th)*l1*l1);
            }
        }
    }

    double Loss = 0.0;
    if (t_end > t0 + 1e-12) {
        for (int idx = 0; idx < ng; idx++) {
            double tl = t0 + (t_end - t0)*idx/ng, th = t0 + (t_end - t0)*(idx+1)/ng;
            double ul, uh, vl, vh;
            side_pair_j64(j64, nj, sp_u, has_cut_u, ux, uy, ug, tl, th, &ul, &uh);
            side_pair_j64(j64, nj, sp_v, has_cap_v, vx, vy, vg, tl, th, &vl, &vh);
            double u0 = p + lam*(A + tl) - ul, u1 = p + lam*(A + th) - uh;
            if (u0 < 0.0 || u1 < 0.0) { u0 = 0.0; u1 = 0.0; }
            double w0 = fmax(u0, fmax(0.0, p + lam*(A + tl) + vl));
            double w1 = fmax(u1, fmax(0.0, p + lam*(A + th) + vh));
            double c0 = w0*w0 - u0*u0, c1 = w0*w1 - u0*u1, c2 = w1*w1 - u1*u1;
            double L = th - tl;
            Loss += L * ((3*tl+th)*c0 + 2*(tl+th)*c1 + (tl+3*th)*c2);
        }
    }
    if (!cap_on) return G > Loss * (1.0 + 2.0 * g_margin) + g_margin;

    double zm = cap_zmax(d_max, e_max, ac), wb = (d_max - ac)*(d_max + 3.0*ac);
    int nz = 16;
    for (int idx = 0; idx < nz; idx++) {
        double zl = 1.0 + (zm - 1.0)*idx/nz, zh = 1.0 + (zm - 1.0)*(idx+1)/nz;
        double ul2, uh2, vl2, vh2;
        side_pair_z_j64(j64, nj, sp_u, has_cut_u, ux, uy, ug, d_max, ac, zl, zh, &ul2, &uh2);
        side_pair_z_j64(j64, nj, sp_v, has_cap_v, vx, vy, vg, d_max, ac, zl, zh, &vl2, &vh2);
        double zfl = d_max*zl - (d_max - ac), zfh = d_max*zh - (d_max - ac);
        double u0 = p*zl + lam*(A*zl + zfl) - ul2, u1 = p*zh + lam*(A*zh + zfh) - uh2;
        if (u0 < 0.0 || u1 < 0.0) { u0 = 0.0; u1 = 0.0; }
        double w0 = fmax(u0, fmax(0.0, p*zl + lam*(A*zl + zfl) + vl2));
        double w1 = fmax(u1, fmax(0.0, p*zh + lam*(A*zh + zfh) + vh2));
        double c0 = w0*w0 - u0*u0, c1 = w0*w1 - u0*u1, c2 = w1*w1 - u1*u1;
        double atom_hi = wb * fmax(c0, fmax(c1, c2));
        if (G <= (Loss + atom_hi) * (1.0 + 2.0 * g_margin) + g_margin) return 0;
    }
    return 1;
}

static int clipping_side(double A, double p, const Pt *rest, int nrest, double d_max, double e_max, double ac,
                         const int *j64, int nj, const double *sp_u, const double *sp_v, double g_clip) {
    if (g_clip < -12.0 || g_clip > 12.0) return 0;
    /* Capped(V, (A, p), g_clip): -y <= -p + (-g_clip)*(A + t) => vx = A, vy = -p, vg = -g_clip */
    for (int i = 0; i < nrest; i++) {
        double B = rest[i].x, q = rest[i].y;
        if (g_clip * (A - B) > (q - p) - 1e-5) continue;
        if (direct_pt_j64(A, p, B, q, d_max, e_max, ac, j64, nj, sp_u, 0,0,0,0, sp_v, 1, A, -p, -g_clip))
            return 1;
        for (int j = 0; j < nrest; j++) {
            if (j == i) continue;
            double C = rest[j].x, r = rest[j].y;
            if (B <= C + 1e-3) continue;
            if (g_clip * (A - C) > (r - p) - 1e-5) continue;
            double lam_o = (r - q) / (B - C), go;
            if (!slope_pt_j64(B, q, C, r, d_max, e_max, fmax(ac, B/3.0), j64, nj, sp_u, 0,0,0,0, &go)) continue;
            if (go > lam_o - 1e-6 || go * (A - B) > (q - p) - 1e-5) continue;
            if (direct_pt_j64(A, p, B, q, d_max, e_max, ac, j64, nj, sp_u, 1, B, q, fmin(go, 12.0), sp_v, 1, A, -p, -g_clip))
                return 1;
        }
    }
    return 0;
}

static void apply_terminal_filter_j64(const int *j64, int nj, const double *top, double tl, double th, double *out) {
    double gl[NJ_MAX], gh[NJ_MAX], run = 1e18;
    for (int k = 0; k < nj; k++) {
        double j = j64[k] / 64.0, x = (top[k] - tl) / j;
        if (x < run) run = x;
        gl[k] = tl + run * j;
    }
    run = 1e18;
    for (int k = nj - 1; k >= 0; k--) {
        double j = j64[k] / 64.0, x = (top[k] - th) / j;
        if (x < run) run = x;
        gh[k] = th + run * j;
    }
    for (int k = 0; k < nj; k++) out[k] = fmin(top[k], fmin(gl[k], gh[k]));
}

/* Upper-edge-only terminal filter for twin leaf L2 with -X(L2) <= th (no lower bound tl) */
static void apply_upper_filter_j64(const int *j64, int nj, const double *top, double th, double *out) {
    double run = 1e18;
    for (int k = nj - 1; k >= 0; k--) {
        double j = j64[k] / 64.0, x = (top[k] - th) / j;
        if (x < run) run = x;
        out[k] = fmin(top[k], th + run * j);
    }
}

typedef struct {
    int kind;   /* 0=TS (tau split), 1=W (tau leaf) */
    char wtag;  /* 'P'=pred_cut, 'W'=before_W, 'C'=cone, 'S'=sec, 'K'=clip, 'D'=direct */
    i128 mid_i;
    int lo, hi; /* indices into g_tnodes */
} TauNode;

typedef struct {
    char kind;  /* 'S'=split, 'T'=thr, 'R'=reach, 'A'=arc_empty, 'P'=pred_cut, 'M'=move */
    int axis;   /* 0=phi, 1=G */
    int m_num;
    int tau;    /* root index into g_tnodes */
    i128 mid_i;
    int lo, hi; /* indices into g_bnodes */
} BoxNode;

#define MAX_TNODES 4000000
#define MAX_BNODES 1200000
static TauNode *g_tnodes = NULL;
static BoxNode *g_bnodes = NULL;
static int g_nt = 0, g_nb = 0;
static int g_emit_cert = 0;

static void print_i128(FILE *f, i128 x) {
    if (x == 0) { fputc('0', f); return; }
    if (x < 0) { fputc('-', f); x = -x; }
    char buf[64]; int n = 0;
    while (x > 0) { buf[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    while (n > 0) fputc(buf[--n], f);
}

static void write_tau_json(FILE *f, int idx) {
    const TauNode *t = &g_tnodes[idx];
    if (t->kind == 0) {
        fputs("[\"TS\",\"", f); print_i128(f, t->mid_i); fputs("\",", f);
        write_tau_json(f, t->lo); fputc(',', f); write_tau_json(f, t->hi); fputc(']', f);
    } else {
        fprintf(f, "[\"W\",\"%c\"]", t->wtag);
    }
}

static void write_box_json(FILE *f, int idx) {
    const BoxNode *b = &g_bnodes[idx];
    if (b->kind == 'S') {
        fprintf(f, "[\"S\",%d,\"", b->axis); print_i128(f, b->mid_i); fputs("\",", f);
        write_box_json(f, b->lo); fputc(',', f); write_box_json(f, b->hi); fputc(']', f);
    } else if (b->kind == 'M') {
        fprintf(f, "[\"M\",%d,", b->m_num); write_tau_json(f, b->tau); fputc(']', f);
    } else {
        fprintf(f, "[\"%c\"]", b->kind);
    }
}

static int alloc_tnode(int kind, char wtag, i128 mid_i, int lo, int hi) {
    if (!g_emit_cert || g_nt >= MAX_TNODES) return -1;
    int id = g_nt++;
    g_tnodes[id] = (TauNode){kind, wtag, mid_i, lo, hi};
    return id;
}

static int alloc_bnode(char kind, int axis, int m_num, int tau, i128 mid_i, int lo, int hi) {
    if (!g_emit_cert || g_nb >= MAX_BNODES) return -1;
    int id = g_nb++;
    g_bnodes[id] = (BoxNode){kind, axis, m_num, tau, mid_i, lo, hi};
    return id;
}

static int try_sectors_and_direct(const Pt *marks_xy, int nmarks, int m_num, double d_max, double e_max, double a_slot,
                                  const int *j64, int nj, const double *sp_p, const double *sp_m,
                                  int has_W, Pt W_ext, int has_W2, Pt W_ext2, double *best_sum, char *wtag_out) {
    double m = m_num / 256.0;
    /* Snap y to multiple of 1/65536? No, float proposer; exact verifier snaps to 3*256 ULPs at 2^60 (~1e-15). */
    Pt M[24]; int up = 0;
    for (int i = 0; i < nmarks; i++) {
        M[i] = (Pt){marks_xy[i].x + m * marks_xy[i].y, marks_xy[i].y};
        if (M[i].x > M[up].x) up = i;
    }

    /* Exact 0thomas Before.test branch when m < 0 and W_ext is present: minus(W_ext) = (W_ext.x, -W_ext.y) has X > 1! */
    if (m_num < 0 && has_W) {
        double AW = W_ext.x, pW = -W_ext.y;
        if (d_max + e_max + a_slot < AW - g_margin) { if (wtag_out) *wtag_out = 'W'; return 1; }
        double acW = fmax(a_slot, AW / 3.0);
        if (direct_pt_j64(AW, pW, 1.0, 0.0, d_max, e_max, acW, j64, nj, sp_p, 0,0,0,0, sp_m, 0,0,0,0))
            { if (wtag_out) *wtag_out = 'W'; return 1; }
        for (int i = 0; i < nmarks; i++) {
            double B = M[i].x, q = M[i].y;
            if (B >= 1.0 - 1e-4 || B < 0.0 || q <= 1e-7) continue;
            double g;
            if (!slope_pt_j64(1.0, 0.0, B, q, d_max, e_max, acW, j64, nj, sp_p, 0,0,0,0, &g)) continue;
            if (g * (AW - 1.0) <= -pW - 1e-5) {
                if (direct_pt_j64(AW, pW, 1.0, 0.0, d_max, e_max, acW, j64, nj, sp_p, 1, 1.0, 0.0, fmin(g, 12.0), sp_m, 0,0,0,0))
                    { if (wtag_out) *wtag_out = 'W'; return 1; }
            }
        }
        return 0;
    }

    double A = M[up].x, p = M[up].y;
    if (d_max + e_max + a_slot < A - g_margin) { if (wtag_out) *wtag_out = 'C'; return 1; }
    double ac = fmax(a_slot, A / 3.0);

    int ntop = 0, nbot = 0; Pt top_pt[24], bot_pt[28];
    double wy = 0.0;
    for (int i = 0; i < nmarks; i++) {
        if (M[i].x >= 0.0 && M[i].y > 0.0) { double v = M[i].y / (3.0 + M[i].x); if (v > wy) wy = v; }
        if (i == up) continue;
        if (M[i].x >= 0.0 && M[i].x < A - 1e-4) {
            if (i > up) top_pt[ntop++] = M[i];
            else        bot_pt[nbot++] = (Pt){M[i].x, -M[i].y};
        }
    }
    /* Note: Marks in `marks_xy` are sorted by unsheared x! Under shear m >= 0, M[i].x need not be monotone in i,
     * and any mark with 0 <= M[i].x < A is valid in BOTH top (+y) and bot (-y, reflected? NO! Wait:
     * STOP AND CHECK! Can an upper mark (X, +y) with y > 0 be used in `bot` as `(X, -y)`?!
     * ONLY IF `(X, -y)` IS ACTUALLY IN THE PROJECTION!! Wait: is `(X, -y)` in the projection? NO! The projection is NOT y-symmetric!!
     * In `Z = (A, -p)`, `Z` is the SAME physical mark `(A, p)` viewed in the REFLECTED coordinate `y' = -y`!!
     * In the reflected coordinate `y' = -y`, EVERY physical mark `(X, y)` has coordinate `(X, -y)`!!
     * YES!! `bot` is NOT claiming `(X, -y)` is in `(X, y)`-projection — `bot` is testing the `-y` side of the common line
     * in reflected coordinate `y' = -y`, where EVERY physical point `(X, y) in K` becomes `(X, -y) in K_reflected`!!
     * AND why did 0thomas split `top = M[up+1:]` and `bot = M[:up]`? Because for `m >= 0` on convex hull boundary marks sorted by x,
     * points to the left of `up` have `y < p` (so in `y' = -y`, `-y > -p`, giving `A*(-y) > X*(-p)`!), while points to the right of `up`
     * have larger `y` (`A*y > X*p`)! Checking ALL `i != up` with `0 <= X < A` in both `top` and `bot` (since `slope_pt_j64` checks `A*b > B*a`!)
     * automatically selects ONLY the marks on the proper side of the ray from origin through `(A, p)`!! */
    ntop = 0; nbot = 0;
    for (int i = 0; i < nmarks; i++) {
        if (i == up) continue;
        if (M[i].x >= 0.0 && M[i].x < A - 1e-4) {
            top_pt[ntop++] = M[i];
            bot_pt[nbot++] = (Pt){M[i].x, -M[i].y};
        }
    }
    if (has_W) {
        if (W_ext.x >= 0.0 && W_ext.x < A - 1e-4) bot_pt[nbot++] = W_ext;
    }
    if (has_W2) {
        if (W_ext2.x >= 0.0 && W_ext2.x < A - 1e-4) bot_pt[nbot++] = W_ext2;
    }
    if (!has_W && !has_W2 && wy > 1e-6) {
        bot_pt[nbot++] = (Pt){0.0, wy};
    } else if (wy > 1e-6 && nbot < 27) {
        bot_pt[nbot++] = (Pt){0.0, wy};
    }

    struct { double g, u; } tlist[256], blist[256];
    int n_tp = 0, n_bp = 0;
    double g_min = 1e9, w_min = 1e9;

    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < ntop; i++) {
            double B = top_pt[i].x, q = top_pt[i].y, u = (q - p) / (A - B), g;
            if (pass == 0 && slope_pt_j64(A, p, B, q, d_max, e_max, ac, j64, nj, sp_p, 0,0,0,0, &g) && g <= u - 1e-6) {
                if (n_tp < 256) { tlist[n_tp].g = g; tlist[n_tp].u = u; n_tp++; }
                if (g < g_min) g_min = g;
            }
            if (pass == 1) {
                for (int j = 0; j < ntop; j++) {
                    if (j == i) continue;
                    double C = top_pt[j].x, r = top_pt[j].y;
                    if (B <= C + 1e-3) continue;
                    double lam_o = (r - q) / (B - C), go;
                    if (!slope_pt_j64(B, q, C, r, d_max, e_max, fmax(ac, B/3.0), j64, nj, sp_p, 0,0,0,0, &go)) continue;
                    if (go > lam_o - 1e-6 || p > q + go*(B - A) - 1e-5) continue;
                    double gi, ul = fmin(u, (r - p) / (A - C));
                    if (slope_pt_j64(A, p, B, q, d_max, e_max, ac, j64, nj, sp_p, 1, B, q, fmin(go, 12.0), &gi) && gi <= ul - 1e-6) {
                        if (n_tp < 256) { tlist[n_tp].g = gi; tlist[n_tp].u = ul; n_tp++; }
                        if (gi < g_min) g_min = gi;
                    }
                }
            }
        }
        for (int i = 0; i < nbot; i++) {
            double B = bot_pt[i].x, q = bot_pt[i].y, z = (q + p) / (A - B), w;
            if (pass == 0 && slope_pt_j64(A, -p, B, q, d_max, e_max, ac, j64, nj, sp_m, 0,0,0,0, &w) && w <= z - 1e-6) {
                if (n_bp < 256) { blist[n_bp].g = w; blist[n_bp].u = z; n_bp++; }
                if (w < w_min) w_min = w;
            }
            if (pass == 1) {
                for (int j = 0; j < nbot; j++) {
                    if (j == i) continue;
                    double C = bot_pt[j].x, r = bot_pt[j].y;
                    if (B <= C + 1e-3) continue;
                    double lam_o = (r - q) / (B - C), go;
                    if (!slope_pt_j64(B, q, C, r, d_max, e_max, fmax(ac, B/3.0), j64, nj, sp_m, 0,0,0,0, &go)) continue;
                    if (go > lam_o - 1e-6 || -p > q + go*(B - A) - 1e-5) continue;
                    double wi, zl = fmin(z, (r + p) / (A - C));
                    if (slope_pt_j64(A, -p, B, q, d_max, e_max, ac, j64, nj, sp_m, 1, B, q, fmin(go, 12.0), &wi) && wi <= zl - 1e-6) {
                        if (n_bp < 256) { blist[n_bp].g = wi; blist[n_bp].u = zl; n_bp++; }
                        if (wi < w_min) w_min = wi;
                    }
                }
            }
        }
        for (int i = 0; i < n_tp; i++) {
            for (int j = 0; j < n_bp; j++) {
                if (tlist[i].u + blist[j].u < 0.0) continue;
                double sm = tlist[i].g + blist[j].g;
                if (sm < *best_sum) *best_sum = sm;
                if (sm < -g_margin) { if (wtag_out) *wtag_out = 'S'; return 1; }
            }
        }
    }

    /* 0thomas cliptest / Capped: use certified -w_min on V to test top, or -g_min on U to test bot! */
    if (w_min <= 12.0 && clipping_side(A, p, top_pt, ntop, d_max, e_max, ac, j64, nj, sp_p, sp_m, -w_min))
        { if (wtag_out) *wtag_out = 'K'; return 1; }
    if (g_min <= 12.0 && clipping_side(A, -p, bot_pt, nbot, d_max, e_max, ac, j64, nj, sp_m, sp_p, -g_min))
        { if (wtag_out) *wtag_out = 'K'; return 1; }

    /* 0thomas PathTest.strict TRUE whole-projection direct + cut fallback from R=(1,0) */
    double acR = fmax(a_slot, 1.0 / 3.0);
    if (d_max + e_max + a_slot < 1.0 - g_margin) { if (wtag_out) *wtag_out = 'C'; return 1; }
    for (int i = 0; i < nmarks; i++) {
        double B = M[i].x, q = M[i].y;
        if (B >= 1.0 - 1e-4 || B < 0.0 || q <= 1e-7) continue;
        if (direct_pt_j64(1.0, 0.0, B, q, d_max, e_max, acR, j64, nj, sp_p, 0,0,0,0, sp_m, 0,0,0,0))
            { if (wtag_out) *wtag_out = 'D'; return 1; }
        for (int j = 0; j < nmarks; j++) {
            if (j == i) continue;
            double C = M[j].x, r = M[j].y;
            if (B <= C + 1e-3 || C < 0.0) continue;
            double lam_o = (r - q) / (B - C), go;
            if (!slope_pt_j64(B, q, C, r, d_max, e_max, fmax(acR, B/3.0), j64, nj, sp_p, 0,0,0,0, &go)) continue;
            if (go > lam_o - 1e-6 || go * (1.0 - B) > q - 1e-5) continue;
            if (direct_pt_j64(1.0, 0.0, B, q, d_max, e_max, acR, j64, nj, sp_p, 1, B, q, fmin(go, 12.0), sp_m, 0,0,0,0))
                { if (wtag_out) *wtag_out = 'D'; return 1; }
        }
    }
    /* Also allow primary P=(A,p) whole-projection direct test when A > 1! */
    if (A > 1.0 + 1e-4) {
        for (int i = 0; i < ntop; i++) {
            if (direct_pt_j64(A, p, top_pt[i].x, top_pt[i].y, d_max, e_max, ac, j64, nj, sp_p, 0,0,0,0, sp_m, 0,0,0,0))
                { if (wtag_out) *wtag_out = 'D'; return 1; }
        }
        for (int i = 0; i < nbot; i++) {
            if (direct_pt_j64(A, -p, bot_pt[i].x, bot_pt[i].y, d_max, e_max, ac, j64, nj, sp_m, 0,0,0,0, sp_p, 0,0,0,0))
                { if (wtag_out) *wtag_out = 'D'; return 1; }
        }
    }
    return 0;
}

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (db > da) - (db < da);
}

typedef struct {
    int n_pos, al, ash;
    double x_lbs[13], t_req;
    int max_tau_depth;
    int use_before; /* 0=none, 1=Before (|T|<=3, T.R>=1) */
    int use_near;   /* 0=none, 1=Near short-arm conditioning on W_1 (omega, v) */
    int use_ej;     /* 0=none, 1=2-tier extra_joint_bound fallback */
    int band_cut, band_high, band_idx;
    /* Optional extra vertices attached to P_{extra1} (len extra1_len in {1,2,3}) and P_{extra2} (len 1) */
    int extra1_pos, extra1_len; /* -1 = none; pos in 0..al-1 (0 means attached at R!) */
    int extra2_pos;             /* -1 = none; pos in 0..al-1 (len 1) */
    int short_extra;            /* 0 = none; >= 2 = extra leaf at depth short_extra on the short arm (child of W_{short_extra-1}) */
    int short_extra2;           /* 0 = none; >= 2 = second extra vertex at depth short_extra2 in the short-arm subtree */
} StepCfg;

typedef struct {
    int active;
    double wl, wr, vl, vh;
    double c0, c1, s0, s1, err_w, w_lo, w_hi;
} NearBox;

static void make_near_box(double wl, double wr, double vl, double vh, NearBox *nb) {
    nb->active = 1;
    nb->wl = wl; nb->wr = wr; nb->vl = vl; nb->vh = vh;
    nb->c0 = cos(wl); nb->c1 = cos(wr);
    nb->s0 = sin(wl); nb->s1 = sin(wr);
    nb->err_w = 0.25 * (wr - wl) * (wr - wl);
    nb->w_lo = 1.0 - 2.0 * vh;
    nb->w_hi = 1.0 - 2.0 * vl;
}

/* Exact 0thomas Near.marks(m): W_1 has x = cos^2(om), -y = w*cos(om)*sin(om), om in [wl,wr], w >= w_lo.
 * Returns guaranteed reflected sheared mark W_ext2 = (Xw, yw) in bot coords! */
static int near_mark(const NearBox *nb, double m, Pt *out) {
    if (!nb || !nb->active) return 0;
    double w0 = nb->w_lo;
    if (w0 <= 1e-6 || nb->wl <= 1e-6 || nb->wr >= M_PI * 0.5 - 1e-6) return 0;
    double u = fmin(10.0, w0 * (nb->s0 / fmax(1e-9, nb->c0)));
    double r = fmin(10.0, w0 * (nb->c1 / fmax(1e-9, nb->s1)));
    if (u <= 1e-6 || r <= 1e-6) return 0;
    double xw = r / (r + u);
    double yw = u * xw;
    if (yw <= 1e-6) return 0;
    double Xw = xw - m * yw;
    if (Xw >= 0.0) {
        *out = (Pt){Xw, yw};
        return 1;
    }
    /* Interpolate along segment [W_1_mark, R=(1,0)] to X = 0 (strictly inside proj(K)!) */
    double y0 = yw / (1.0 - Xw);
    if (y0 > 1e-6) {
        *out = (Pt){0.0, y0};
        return 1;
    }
    return 0;
}

/* Exact 0thomas Near.fields(j): upper bound on (-1, ny) . S_{k_rem}(W_1) for k_rem >= 0 */
static double near_field(const NearBox *nb, int k_rem, double ny) {
    if (!nb || !nb->active) return sup_from_R_law(k_rem + 1, -1.0, ny);
    double L = hypot(1.0, ny);
    double eta_hi = fmax(-ny * nb->w_lo, -ny * nb->w_hi);
    double v0 = -nb->c0 + eta_hi * nb->s0;
    double v1 = -nb->c1 + eta_hi * nb->s1;
    double a0 = nb->c0 * reach_law(k_rem, v0, L);
    double a1 = nb->c1 * reach_law(k_rem, v1, L);
    double res = fmax(a0, a1) + L * nb->err_w;
    double rcap = sup_from_R_law(k_rem + 1, -1.0, ny);
    return res < rcap ? res : rcap;
}

/* Precompute constant part of extra_joint_bound(bx, k_back, gap, ny, m, tl) for all NP penalties (before -pen*tl) */
static void precompute_extra_joint_ub(const Box *bx, int k_back, int gap, double ny, double m, double out_ub[NP]) {
    for (int pi = 0; pi < NP; pi++) out_ub[pi] = 1e18;
    if (gap < 1 || gap > 3 || k_back < 0) return;
    double bg[4], ag[4];
    int np = 0;
    if (gap == 1) {
        bg[0] = 0.5; ag[0] = 0.5; np = 1;
    } else if (gap == 2) {
        bg[0] = 0.375; ag[0] = 0.375 * sqrt(3.0);
        bg[1] = 0.500; ag[1] = 0.500 * sqrt(2.0);
        bg[2] = 0.750; ag[2] = 0.750 * sqrt(1.5);
        bg[3] = 1.000; ag[3] = sqrt(4.0 / 3.0);
        np = 4;
    } else {
        bg[0] = 0.375;  ag[0] = 0.750;
        bg[1] = 0.500;  ag[1] = sqrt(0.75);
        bg[2] = 0.625;  ag[2] = 1.25 * sqrt(0.25 + 0.5 / 1.5);
        bg[3] = 0.9375; ag[3] = 1.25 * sqrt(1.125);
        np = 4;
    }
    double L_n = hypot(1.0, ny), L_u = hypot(1.0, m);
    for (int pi = 0; pi < NP; pi++) {
        double pen = PENS[pi], best = 1e18;
        for (int gi = 0; gi < np; gi++) {
            double bx_v = -(0.5 + pen * bg[gi]);
            double by_v = 0.5 * ny - pen * bg[gi] * m;
            double B2 = bx_v * bx_v + by_v * by_v;
            double C = 0.5 * L_n + pen * ag[gi] * L_u;
            double C2 = C * C;
            double cv;
            if (k_back == 0) {
                cv = (bx_v >= 0.0 ? bx_v * bx->x_hi : bx_v * bx->x_lo)
                   + (by_v >= 0.0 ? by_v * bx->y_hi : by_v * bx->y_lo)
                   + C * bx->r_hi;
            } else {
                if (B2 > 250.0 || C2 > 200.0 || B2 < 1e-12) continue;
                double v0 = bx_v * bx->c0 + by_v * bx->y0;
                double v1 = bx_v * bx->c1 + by_v * bx->y1;
                double r0 = bx->rad0 * combine_mix(k_back, v0, B2, C2);
                double r1 = bx->rad1 * combine_mix(k_back, v1, B2, C2);
                cv = fmax(r0, r1) + bx->err * (sqrt(B2) + C);
            }
            if (cv < best) best = cv;
        }
        out_ub[pi] = best;
    }
}

/* Fast 2-tier exact sound joint-penalty upper bound on (-1, ny) . W' given (-1, -m) . P_al >= tl,
 * where W' is 1 step from X = P_{al - gap} (gap in {1,2,3}) and X is k_back steps from P_{n_pos}. */
static double extra_joint_bound(const Box *bx, int k_back, int gap, double ny, double m, double tl) {
    if (gap < 1 || gap > 3 || k_back < 0 || tl <= -2.5) return 1e18;
    double ub[NP];
    precompute_extra_joint_ub(bx, k_back, gap, ny, m, ub);
    double best = 1e18;
    for (int pi = 0; pi < NP; pi++) {
        if (ub[pi] < 1e17) {
            double cv = ub[pi] - PENS[pi] * tl;
            if (cv < best) best = cv;
        }
    }
    return best;
}

typedef struct {
    int valid;
    double v_hi, fw[11], yu, yd;
} PredInfo;

/* Evaluate extra branch(es) axial slots and directional support at (-1, ny) */
static double eval_extras_dir(const StepCfg *cfg, const Box *bx, const Arc *arcs, int b_long,
                              double ny, int has_th, double tl, double th, double m, int do_ej,
                              const double *twin_fil, int k_idx,
                              double *extra_slots, int *n_es) {
    double sup_mx = -1e18;
    int nes = 0;
    int pos_arr[2] = {cfg->extra1_pos, cfg->extra2_pos};
    int len_arr[2] = {cfg->extra1_len, cfg->extra2_pos >= 0 ? 1 : 0};
    for (int ei = 0; ei < 2; ei++) {
        int ep = pos_arr[ei], el = len_arr[ei];
        if (ep < 0 || el <= 0) continue;
        for (int step = 1; step <= el; step++) {
            double v;
            if (ep == 0) {
                v = sup_from_R_law(step, -1.0, ny);
            } else if (ep < cfg->n_pos) {
                v = arc_support_ext(&arcs[ep], ep, step, -1.0, ny);
            } else {
                int kw = (ep - cfg->n_pos) + step;
                if (has_th && kw == b_long && el == 1) {
                    /* Twin leaf with P_al under common parent P_{al-1}: WLOG -X(W') <= -X(P_al) <= th! */
                    v = (twin_fil != NULL) ? twin_fil[k_idx] : fmin(th, sup_from_box_law(bx, kw, -1.0, ny));
                } else {
                    v = sup_from_box_law(bx, kw, -1.0, ny);
                }
                if (do_ej && has_th && step == 1) {
                    int gap = cfg->al - ep;
                    if (gap >= 1 && gap <= 3) {
                        double jb = extra_joint_bound(bx, ep - cfg->n_pos, gap, ny, m, tl);
                        if (jb < v) v = jb;
                    }
                }
            }
            if (extra_slots) extra_slots[nes++] = v;
            if (v > sup_mx) sup_mx = v;
        }
    }
    if (n_es) *n_es = nes;
    return sup_mx;
}

static void compute_pred(const StepCfg *cfg, const Box *bx, const NearBox *nb, int b_long, const Arc *arcs, PredInfo *pi) {
    double d_at_j[1 + 2 * NJJ], e_at_j[1 + 2 * NJJ], a_at_j[1 + 2 * NJJ];
    double jv[1 + 2 * NJJ];
    jv[0] = 0.0;
    for (int i = 0; i < NJJ; i++) { jv[1 + i] = JJ0[i] / 64.0; jv[1 + NJJ + i] = -JJ0[i] / 64.0; }
    for (int idx = 0; idx < 1 + 2 * NJJ; idx++) {
        double j = jv[idx];
        double sl[36]; int ns = 0;
        for (int r = 0; r <= b_long; r++) sl[ns++] = sup_from_box_law(bx, b_long - r, -1.0, j);
        for (int r = 0; r < cfg->ash; r++) {
            sl[ns++] = (nb && nb->active) ? near_field(nb, cfg->ash - 1 - r, j) : sup_from_R_law(cfg->ash - r, -1.0, j);
        }
        if (cfg->short_extra >= 2) {
            sl[ns++] = (nb && nb->active) ? near_field(nb, cfg->short_extra - 1, j) : sup_from_R_law(cfg->short_extra, -1.0, j);
        }
        if (cfg->short_extra2 >= 2) {
            sl[ns++] = (nb && nb->active) ? near_field(nb, cfg->short_extra2 - 1, j) : sup_from_R_law(cfg->short_extra2, -1.0, j);
        }
        for (int i = 1; i < cfg->n_pos; i++) sl[ns++] = arc_support(&arcs[i], i, -1.0, j);
        double es[8]; int nes = 0;
        eval_extras_dir(cfg, bx, arcs, b_long, j, 0, -3.0, 0.0, 0.0, 0, NULL, 0, es, &nes);
        for (int r = 0; r < nes; r++) sl[ns++] = es[r];
        sl[ns++] = -1.0; /* R = (1,0) */
        qsort(sl, ns, sizeof(double), cmp_desc);
        d_at_j[idx] = sl[0];
        e_at_j[idx] = ns > 1 ? sl[1] : sl[0];
        a_at_j[idx] = ns > 2 ? sl[2] : e_at_j[idx];
    }
    for (int i = 0; i < NJJ; i++) pi->fw[i] = d_at_j[1 + i] + e_at_j[1 + i] + a_at_j[1 + i];
    pi->v_hi = fmin(3.0, fmax(1.0, d_at_j[0] + e_at_j[0] + a_at_j[0]));

    double o = d_at_j[0];
    double d = fmax(1.0 / 3.0, o);
    double A = d*d/2.0 + d*d*d/3.0 - (1.0/18.0 + 1.0/81.0);
    double B = d*d*d/3.0 + d*d*d*d/4.0 - (1.0/81.0 + 1.0/324.0);
    double vp = 3.0, wp = 3.0;
    for (int i = 0; i < NJJ; i++) {
        double j = JJ0[i] / 64.0;
        double ta = fmax(0.0, fmin(3.0, (2*d_at_j[1+i] + e_at_j[1+i] - 1.0) / j));
        double tb = fmax(0.0, fmin(3.0, (2*d_at_j[1+NJJ+i] + e_at_j[1+NJJ+i] - 1.0) / j));
        if (tb < vp) vp = tb;
        if (ta < wp) wp = ta;
    }
    for (int it = 0; it < 3; it++) {
        double lim = 1e9;
        for (int i = 0; i < NJJ; i++) {
            double j = JJ0[i] / 64.0;
            double h = d_at_j[1+i], k = d_at_j[1+NJJ+i];
            double C = fmax(2*d, fmax(h + k, fmax(h - 1.0 + wp*j, k - 1.0 + vp*j)));
            double ratio = fmax(0.0, 81.0 * (C * A - 2.0 * B) / (8.0 * j));
            double cand = ratio * fmin(3.0, 3.0 * d);
            if (cand < lim) lim = cand;
        }
        if (lim < vp) vp = lim;
        if (lim < wp) wp = lim;
    }
    pi->yu = vp; pi->yd = wp;
    pi->valid = 1;
}

/* Precomputed per-(box, m) constants hoisted out of make_tau_tree for ~30x speedup! */
typedef struct {
    int m_num, b_long, nj;
    const int *j64;
    double raw_slots[3], rest_slots[14];
    int n_rest;
    double sho_slots[16];
    int n_sho;
    double d_pre[13];
    double j_du1[14], j_du2[14], earlier_3;
    int has_W, has_W2, pred_prune_P;
    Pt W_ext, W_ext2;
    double T0_0;
    double raw_p[NJ_MAX], raw_m[NJ_MAX];
    double q1[2][NJ_MAX], q2[2][NJ_MAX];
    double pen_ub[2][NJ_MAX][NP];
    double base_dir[2][NJ_MAX];
    int has_twin;
    int n_ev, ej_ready;
    int ev_is_twin[4], ev_has_ej[4], ev_kback[4], ev_gap[4];
    double ev_ax_raw[4], ev_ej_ax[4][NP];
    double ev_dir_raw[4][2][NJ_MAX], ev_ej_dir[4][2][NJ_MAX][NP];
} PreM;

static void build_prem_base(const StepCfg *cfg, const Box *bx, const NearBox *nb, const Arc *arcs,
                            const PredInfo *pred, int m_num, int b_long, PreM *pm) {
    double m = m_num / 256.0;
    pm->m_num = m_num; pm->b_long = b_long;
    pm->j64 = cfg->use_before ? JJ0 : J64_SOLO;
    pm->nj = cfg->use_before ? NJJ : NJ_MAX;
    pm->raw_slots[0] = sup_from_box_law(bx, b_long, -1.0, -m);
    pm->raw_slots[1] = b_long >= 1 ? sup_from_box_law(bx, b_long - 1, -1.0, -m) : pm->raw_slots[0];
    pm->raw_slots[2] = b_long >= 2 ? sup_from_box_law(bx, b_long - 2, -1.0, -m) : pm->raw_slots[1];
    pm->n_rest = 0;
    for (int r = 3; r <= b_long; r++) pm->rest_slots[pm->n_rest++] = sup_from_box_law(bx, b_long - r, -1.0, -m);
    double L = hypot(1.0, m), v0, v1;
    box_dots(bx, 1.0, -m, &v0, &v1);
    for (int wi = 0; wi < NW; wi++) {
        pm->j_du1[wi] = fmax(bx->rad0 * joint_law_1(b_long, wi, v0, L), bx->rad1 * joint_law_1(b_long, wi, v1, L)) + bx->err * L * (1.0 + WEIGHTS[wi]);
        pm->j_du2[wi] = fmax(bx->rad0 * joint_law_2(b_long, wi, v0, L), bx->rad1 * joint_law_2(b_long, wi, v1, L)) + bx->err * L * (1.0 + WEIGHTS[wi]);
    }
    pm->earlier_3 = b_long >= 3 ? sup_from_box_law(bx, b_long - 3, -1.0, -m) : 0.0;
    pm->n_sho = 0;
    for (int r = 0; r < cfg->ash; r++) {
        pm->sho_slots[pm->n_sho++] = (nb && nb->active) ? near_field(nb, cfg->ash - 1 - r, -m) : sup_from_R_law(cfg->ash - r, -1.0, -m);
    }
    if (cfg->short_extra >= 2) {
        pm->sho_slots[pm->n_sho++] = (nb && nb->active) ? near_field(nb, cfg->short_extra - 1, -m) : sup_from_R_law(cfg->short_extra, -1.0, -m);
    }
    if (cfg->short_extra2 >= 2) {
        pm->sho_slots[pm->n_sho++] = (nb && nb->active) ? near_field(nb, cfg->short_extra2 - 1, -m) : sup_from_R_law(cfg->short_extra2, -1.0, -m);
    }
    for (int i = 1; i < cfg->n_pos; i++) pm->d_pre[i - 1] = arc_support(&arcs[i], i, -1.0, -m);

    pm->has_W = 0; pm->W_ext = (Pt){0, 0}; pm->pred_prune_P = 0;
    pm->has_W2 = 0; pm->W_ext2 = (Pt){0, 0};
    if (nb && nb->active) pm->has_W2 = near_mark(nb, m, &pm->W_ext2);
    pm->T0_0 = -1.0; double pred_bound = 3.0;
    if (cfg->use_before && pred && pred->valid) {
        double yu = pred->yu, yd = pred->yd;
        pred_bound = pred->v_hi;
        double ny0 = -m, t0;
        if (cfg->band_cut <= 0) {
            t0 = ny0 * (ny0 >= 0.0 ? yu : -yd) - 1.0;
        } else {
            double c = cfg->band_cut / 256.0;
            if (yd < c - g_margin) { pm->pred_prune_P = 1; return; }
            for (int i = 0; i < NJJ; i++) {
                double cand = pred->fw[i] / (1.0 + (JJ0[i] / 64.0) * c);
                if (cand < pred_bound) pred_bound = cand;
            }
            if (pred_bound < 1.0 - g_margin) { pm->pred_prune_P = 1; return; }
            t0 = fmax(0.0, -ny0) * yd - 1.0;
            pm->W_ext = (Pt){1.0 - m * c, c};
            pm->has_W = 1;
        }
        double high = cfg->band_high / 256.0;
        double y0 = fmax(1.0, pred_bound) * fmax(0.0, -ny0 * high - 1.0);
        pm->T0_0 = (ny0 > 0.0) ? t0 : fmin(y0, t0);
    }

    pm->has_twin = (cfg->extra1_pos == cfg->al - 1 && cfg->extra1_len == 1) || (cfg->extra2_pos == cfg->al - 1);
    int pos_arr[2] = {cfg->extra1_pos, cfg->extra2_pos};
    int len_arr[2] = {cfg->extra1_len, cfg->extra2_pos >= 0 ? 1 : 0};
    pm->n_ev = 0; pm->ej_ready = 0;
    for (int ei = 0; ei < 2; ei++) {
        int ep = pos_arr[ei], el = len_arr[ei];
        if (ep < 0 || el <= 0) continue;
        for (int step = 1; step <= el; step++) {
            int ev = pm->n_ev++;
            int kw = (ep - cfg->n_pos) + step;
            pm->ev_is_twin[ev] = (ep >= cfg->n_pos && kw == b_long && el == 1);
            pm->ev_has_ej[ev] = (ep >= cfg->n_pos && step == 1 && cfg->al - ep >= 1 && cfg->al - ep <= 3);
            pm->ev_kback[ev] = ep - cfg->n_pos;
            pm->ev_gap[ev] = cfg->al - ep;
            if (ep == 0) pm->ev_ax_raw[ev] = sup_from_R_law(step, -1.0, -m);
            else if (ep < cfg->n_pos) pm->ev_ax_raw[ev] = arc_support_ext(&arcs[ep], ep, step, -1.0, -m);
            else pm->ev_ax_raw[ev] = sup_from_box_law(bx, kw, -1.0, -m);
            for (int k = 0; k < pm->nj; k++) {
                double j = pm->j64[k] / 64.0;
                for (int side = 0; side < 2; side++) {
                    double ny = (side == 0 ? j : -j) - m;
                    if (ep == 0) pm->ev_dir_raw[ev][side][k] = sup_from_R_law(step, -1.0, ny);
                    else if (ep < cfg->n_pos) pm->ev_dir_raw[ev][side][k] = arc_support_ext(&arcs[ep], ep, step, -1.0, ny);
                    else pm->ev_dir_raw[ev][side][k] = sup_from_box_law(bx, kw, -1.0, ny);
                }
            }
        }
    }

    double nlen = L;
    for (int k = 0; k < pm->nj; k++) {
        double j = pm->j64[k] / 64.0;
        pm->raw_p[k] = sup_from_box_law(bx, b_long, -1.0, j - m);
        pm->raw_m[k] = sup_from_box_law(bx, b_long, -1.0, -j - m);
        for (int side = 0; side < 2; side++) {
            double sj = (side == 0 ? j : -j), ny = sj - m;
            pm->q1[side][k] = (b_long >= 1) ? sup_from_box_law(bx, b_long - 1, -1.0, ny) : -1e18;
            pm->q2[side][k] = (b_long >= 2) ? sup_from_box_law(bx, b_long - 2, -1.0, ny) : -1e18;
            if (b_long >= 2) {
                double D = hypot(1.0, ny);
                for (int pi = 0; pi < NP; pi++) {
                    double pen = PENS[pi], b = 1.0 + 0.5 * pen, yy = sj - m * b;
                    double B2 = b*b + yy*yy, C2 = (1.0 + m*m) * (0.25 * pen * pen);
                    if (B2 > 250.0 || C2 > 200.0) { pm->pen_ub[side][k][pi] = 1e18; continue; }
                    double r0 = bx->rad0 * combine_mix(b_long - 1, -b * bx->c0 + bx->y0 * yy, B2, C2);
                    double r1 = bx->rad1 * combine_mix(b_long - 1, -b * bx->c1 + bx->y1 * yy, B2, C2);
                    pm->pen_ub[side][k][pi] = fmax(r0, r1) + bx->err * (D + 0.5 * pen * nlen);
                }
            }
            double s = -1e18;
            if (cfg->ash > 0) {
                double sh_sup = (nb && nb->active) ? near_field(nb, cfg->ash - 1, ny) : sup_from_R_law(cfg->ash, -1.0, ny);
                if (sh_sup > s) s = sh_sup;
            }
            if (cfg->short_extra >= 2) {
                double sh_ex = (nb && nb->active) ? near_field(nb, cfg->short_extra - 1, ny) : sup_from_R_law(cfg->short_extra, -1.0, ny);
                if (sh_ex > s) s = sh_ex;
            }
            if (cfg->short_extra2 >= 2) {
                double sh_ex2 = (nb && nb->active) ? near_field(nb, cfg->short_extra2 - 1, ny) : sup_from_R_law(cfg->short_extra2, -1.0, ny);
                if (sh_ex2 > s) s = sh_ex2;
            }
            for (int i = 1; i < cfg->n_pos; i++) s = fmax(s, arc_support(&arcs[i], i, -1.0, ny));
            if (cfg->use_before && pred && pred->valid) {
                double yu = pred->yu, yd = pred->yd;
                double t0 = (cfg->band_cut <= 0) ? (ny * (ny >= 0.0 ? yu : -yd) - 1.0) : (fmax(0.0, -ny) * yd - 1.0);
                double high = cfg->band_high / 256.0;
                double y0 = fmax(1.0, pred_bound) * fmax(0.0, -ny * high - 1.0);
                double tv = (ny > 0.0) ? t0 : fmin(y0, t0);
                if (tv > s) s = tv;
            }
            pm->base_dir[side][k] = s;
        }
    }
}

static void populate_prem_ej(const Box *bx, PreM *pm) {
    if (pm->ej_ready) return;
    double m = pm->m_num / 256.0;
    for (int ev = 0; ev < pm->n_ev; ev++) {
        if (!pm->ev_has_ej[ev]) continue;
        precompute_extra_joint_ub(bx, pm->ev_kback[ev], pm->ev_gap[ev], -m, m, pm->ev_ej_ax[ev]);
        for (int k = 0; k < pm->nj; k++) {
            double j = pm->j64[k] / 64.0;
            precompute_extra_joint_ub(bx, pm->ev_kback[ev], pm->ev_gap[ev],  j - m, m, pm->ev_ej_dir[ev][0][k]);
            precompute_extra_joint_ub(bx, pm->ev_kback[ev], pm->ev_gap[ev], -j - m, m, pm->ev_ej_dir[ev][1][k]);
        }
    }
    pm->ej_ready = 1;
}

static int make_tau_tree(const StepCfg *cfg, const PreM *pm, const Pt *marks, int nmarks,
                         int do_ej, double tl, double th,
                         int dep, int *tau_cnt, double *best_sum, double *worst_tl, double *worst_th, int *tnode_out) {
    (*tau_cnt)++;
    if (pm->pred_prune_P) { if (tnode_out) *tnode_out = alloc_tnode(1, 'P', 0, -1, -1); return 1; }
    int b_long = pm->b_long;
    double x1 = pm->raw_slots[0], x2 = pm->raw_slots[1], x3 = pm->raw_slots[2];
    if (b_long >= 2) {
        double b2 = 1e18, b3 = 1e18;
        for (int wi = 0; wi < NW; wi++) {
            double v2 = pm->j_du1[wi] - tl * WEIGHTS[wi];
            double v3 = pm->j_du2[wi] - tl * WEIGHTS[wi];
            if (v2 < b2) b2 = v2;
            if (v3 < b3) b3 = v3;
        }
        if (b_long >= 3) x3 = fmin(x3, fmax(pm->earlier_3, b3));
        x2 = fmin(x2, fmax(x3, b2));
    }
    double d_suf = fmin(x1, th);

    double slots[40]; int ns = 0;
    slots[ns++] = d_suf;
    if (b_long >= 1) slots[ns++] = x2;
    if (b_long >= 2) slots[ns++] = x3;
    for (int r = 0; r < pm->n_rest; r++) slots[ns++] = pm->rest_slots[r];
    for (int r = 0; r < pm->n_sho; r++) slots[ns++] = pm->sho_slots[r];
    for (int i = 0; i < cfg->n_pos - 1; i++) slots[ns++] = pm->d_pre[i];
    if (cfg->use_before) slots[ns++] = pm->T0_0;
    for (int ev = 0; ev < pm->n_ev; ev++) {
        double v = pm->ev_is_twin[ev] ? fmin(d_suf, pm->ev_ax_raw[ev]) : pm->ev_ax_raw[ev];
        if (do_ej && pm->ev_has_ej[ev] && tl > -2.5) {
            for (int pi = 0; pi < NP; pi++) {
                double ub = pm->ev_ej_ax[ev][pi];
                if (ub < 1e17) { double cv = ub - PENS[pi] * tl; if (cv < v) v = cv; }
            }
        }
        slots[ns++] = v;
    }
    qsort(slots, ns, sizeof(double), cmp_desc);
    double d_max = slots[0], e_max = ns > 1 ? slots[1] : -1.0, a_slot = ns > 2 ? slots[2] : -1.0;

    int nj = pm->nj;
    const int *j64 = pm->j64;
    double sp_p[NJ_MAX], sp_m[NJ_MAX], fil_p[NJ_MAX], fil_m[NJ_MAX], twin_p[NJ_MAX], twin_m[NJ_MAX];
    apply_terminal_filter_j64(j64, nj, pm->raw_p, tl, th, fil_p);
    apply_terminal_filter_j64(j64, nj, pm->raw_m, tl, th, fil_m);
    if (pm->has_twin) {
        apply_upper_filter_j64(j64, nj, pm->raw_p, th, twin_p);
        apply_upper_filter_j64(j64, nj, pm->raw_m, th, twin_m);
    }

    for (int k = 0; k < nj; k++) {
        for (int side = 0; side < 2; side++) {
            double s = (side == 0 ? fil_p[k] : fil_m[k]);
            if (pm->base_dir[side][k] > s) s = pm->base_dir[side][k];
            if (b_long >= 2) {
                double pen_min = 1e18;
                for (int pi = 0; pi < NP; pi++) {
                    double ub = pm->pen_ub[side][k][pi];
                    if (ub < 1e17) { double cv = ub - PENS[pi] * tl; if (cv < pen_min) pen_min = cv; }
                }
                double prev = fmax(pm->q2[side][k], fmin(pm->q1[side][k], pen_min));
                if (prev > s) s = prev;
            } else if (b_long == 1) {
                if (pm->q1[side][k] > s) s = pm->q1[side][k];
            }
            for (int ev = 0; ev < pm->n_ev; ev++) {
                double v = pm->ev_is_twin[ev] ? (side == 0 ? twin_p[k] : twin_m[k]) : pm->ev_dir_raw[ev][side][k];
                if (do_ej && pm->ev_has_ej[ev] && tl > -2.5) {
                    for (int pi = 0; pi < NP; pi++) {
                        double ub = pm->ev_ej_dir[ev][side][k][pi];
                        if (ub < 1e17) { double cv = ub - PENS[pi] * tl; if (cv < v) v = cv; }
                    }
                }
                if (v > s) s = v;
            }
            if (side == 0) sp_p[k] = s; else sp_m[k] = s;
        }
    }

    double lsum = 1e9; char wtag = 'X';
    int ok = try_sectors_and_direct(marks, nmarks, pm->m_num, d_max, e_max, a_slot, j64, nj, sp_p, sp_m,
                                    pm->has_W, pm->W_ext, pm->has_W2, pm->W_ext2, &lsum, &wtag);
    if (ok) {
        if (tnode_out) *tnode_out = alloc_tnode(1, wtag, 0, -1, -1);
        return 1;
    }
    if (dep >= cfg->max_tau_depth || *tau_cnt > 220 || (th - tl) < 0.001) {
        if (lsum > *best_sum) { *best_sum = lsum; *worst_tl = tl; *worst_th = th; }
        return 0;
    }
    double w = fmin(0.5 * (th - tl), 1.0 / 24.0);
    double invS = 1.0 / ((double)(1LL << 30) * (double)(1LL << 30));
    i128 mid_i = dbl_to_S(th - w);
    double mid = (double)mid_i * invS;
    if (!(mid > tl + 1e-9 && mid < th - 1e-9)) {
        mid_i = dbl_to_S(0.5 * (tl + th));
        mid = (double)mid_i * invS;
    }
    int nt_save = g_nt;
    int hi_node = -1, lo_node = -1;
    if (!make_tau_tree(cfg, pm, marks, nmarks, do_ej, mid, th, dep+1, tau_cnt, best_sum, worst_tl, worst_th, &hi_node))
        { g_nt = nt_save; return 0; }
    if (!make_tau_tree(cfg, pm, marks, nmarks, do_ej, tl, mid, dep+1, tau_cnt, best_sum, worst_tl, worst_th, &lo_node))
        { g_nt = nt_save; return 0; }
    if (tnode_out) *tnode_out = alloc_tnode(0, 0, mid_i, lo_node, hi_node);
    return 1;
}

static int solve_box(const StepCfg *cfg, i128 pl_i, i128 ph_i, i128 gl_i, i128 gh_i,
                     i128 wl_i, i128 wr_i, i128 vl_i, i128 vh_i, int box_dep,
                     double *best_sum, int *best_m, double *wtl, double *wth, int *bnode_out) {
    double invS = 1.0 / ((double)(1LL << 30) * (double)(1LL << 30));
    Box bx; make_box(cfg->n_pos, (double)pl_i * invS, (double)ph_i * invS, (double)gl_i * invS, (double)gh_i * invS, &bx);
    NearBox nb; memset(&nb, 0, sizeof(nb));
    if (cfg->use_near && cfg->ash >= 1) {
        make_near_box((double)wl_i * invS, (double)wr_i * invS, (double)vl_i * invS, (double)vh_i * invS, &nb);
    }
    int b_long = cfg->al - cfg->n_pos;
    if (sup_from_box_law(&bx, b_long, -1.0, 0.0) < cfg->t_req - 1e-5) {
        if (bnode_out) *bnode_out = alloc_bnode('R', 0, 0, -1, 0, -1, -1);
        return 1;
    }
    Arc arcs[13];
    for (int i = 1; i < cfg->n_pos; i++)
        if (!earlier_arc_enclosure(cfg->n_pos, i, bx.pl, bx.ph, bx.gl, bx.gh, cfg->x_lbs[i], &arcs[i])) {
            if (bnode_out) *bnode_out = alloc_bnode('A', 0, 0, -1, 0, -1, -1);
            return 1;
        }

    PredInfo pred; pred.valid = 0;
    if (cfg->use_before) {
        compute_pred(cfg, &bx, &nb, b_long, arcs, &pred);
        if (cfg->band_cut > 0) {
            double c = cfg->band_cut / 256.0;
            if (pred.yd < c - g_margin) {
                if (bnode_out) *bnode_out = alloc_bnode('P', 0, 0, -1, 0, -1, -1);
                return 1;
            }
            double bound = pred.v_hi;
            for (int i = 0; i < NJJ; i++) bound = fmin(bound, pred.fw[i] / (1.0 + (JJ0[i]/64.0)*c));
            if (bound < 1.0 - g_margin) {
                if (bnode_out) *bnode_out = alloc_bnode('P', 0, 0, -1, 0, -1, -1);
                return 1;
            }
        }
    }

    Pt marks[24];
    int nmarks = build_gen_marks(cfg->n_pos, &bx, arcs, marks);

    const int *moves = MOVES_MAIN; int nmoves = NMOVES_MAIN;
    if (cfg->use_before) {
        if (cfg->band_cut <= 0) { moves = MOVES_BEF0; nmoves = NMOVES_BEF0; }
        else if (cfg->band_cut <= 170) { moves = MOVES_MID; nmoves = NMOVES_MID; }
        else if (cfg->band_idx >= 4 && cfg->n_pos > 3) { moves = MOVES_HI4; nmoves = NMOVES_HI4; }
        else { moves = MOVES_HI; nmoves = NMOVES_HI; }
    } else if (cfg->use_near) {
        moves = MOVES_NEAR; nmoves = NMOVES_NEAR;
    }

    double min_ls = 1e9; int min_m = 0; double min_tl = 0, min_th = 0;
    int is_twin = (cfg->extra1_pos == cfg->al - 1 && cfg->extra1_len == 1) || (cfg->extra2_pos == cfg->al - 1);
    int max_tier = (cfg->use_ej && box_dep >= (is_twin ? 4 : 10)) ? 2 : 1;
    static PreM pm_cache[40];
    int pm_built[40];
    double tier0_ls[40];
    for (int mi = 0; mi < nmoves; mi++) { pm_built[mi] = 0; tier0_ls[mi] = 1e9; }
    for (int tier = 0; tier < max_tier; tier++) {
        int do_ej = (tier == 1);
        int order[40], ntry = nmoves;
        for (int mi = 0; mi < nmoves; mi++) order[mi] = mi;
        if (do_ej && box_dep < (is_twin ? 16 : 22) && nmoves > 6) {
            /* Sort moves by tier-0 residual and try only the top 6 closest moves! */
            for (int a = 0; a < nmoves; a++) {
                for (int b = a + 1; b < nmoves; b++) {
                    if (tier0_ls[order[b]] < tier0_ls[order[a]]) {
                        int tmp = order[a]; order[a] = order[b]; order[b] = tmp;
                    }
                }
            }
            ntry = 6;
        }
        for (int oi = 0; oi < ntry; oi++) {
            int mi = order[oi];
            int m_num = moves[mi];
            if (!pm_built[mi]) {
                build_prem_base(cfg, &bx, &nb, arcs, &pred, m_num, b_long, &pm_cache[mi]);
                pm_built[mi] = 1;
            }
            if (do_ej) populate_prem_ej(&bx, &pm_cache[mi]);
            double ls = -1e9, tl0 = 0, th0 = 0;
            int tau_cnt = 0, nt_save = g_nt, tnode = -1;
            if (make_tau_tree(cfg, &pm_cache[mi], marks, nmarks, do_ej, -3.0, pm_cache[mi].raw_slots[0],
                              0, &tau_cnt, &ls, &tl0, &th0, &tnode)) {
                if (bnode_out) *bnode_out = alloc_bnode('M', 0, m_num, tnode, 0, -1, -1);
                return 1;
            }
            g_nt = nt_save;
            if (!do_ej) tier0_ls[mi] = ls;
            if (ls < min_ls) { min_ls = ls; min_m = m_num; min_tl = tl0; min_th = th0; }
        }
    }
    *best_sum = min_ls; *best_m = min_m; *wtl = min_tl; *wth = min_th;
    return 0;
}

static int g_leaves = 0, g_open = 0, g_max_leaves = 450000, g_max_depth = 28;

static int rec_solve(const StepCfg *cfg, double thr, i128 pl_i, i128 ph_i, i128 gl_i, i128 gh_i,
                     i128 wl_i, i128 wr_i, i128 vl_i, i128 vh_i, int dep,
                     double *worst_sum, double *oex, int *om, double *otl, double *oth, int *bnode_out) {
    if (g_leaves + g_open >= g_max_leaves) { g_open++; return 0; }
    double invS = 1.0 / ((double)(1LL << 30) * (double)(1LL << 30));
    Box bx; make_box(cfg->n_pos, (double)pl_i * invS, (double)ph_i * invS, (double)gl_i * invS, (double)gh_i * invS, &bx);
    if (bx.x_lo >= thr + 1e-5) {
        g_leaves++;
        if (bnode_out) *bnode_out = alloc_bnode('T', 0, 0, -1, 0, -1, -1);
        return 1;
    }
    if (sup_from_box_law(&bx, cfg->al - cfg->n_pos, -1.0, 0.0) < cfg->t_req - 1e-5) {
        g_leaves++;
        if (bnode_out) *bnode_out = alloc_bnode('R', 0, 0, -1, 0, -1, -1);
        return 1;
    }
    if (dep >= 2) {
        double bs = 1e9, tl = 0, th = 0; int bm = 0, bn = -1;
        int nb_save = g_nb, nt_save = g_nt;
        if (solve_box(cfg, pl_i, ph_i, gl_i, gh_i, wl_i, wr_i, vl_i, vh_i, dep, &bs, &bm, &tl, &th, &bn)) {
            g_leaves++;
            if (bnode_out) *bnode_out = bn;
            return 1;
        }
        g_nb = nb_save; g_nt = nt_save;
        if (dep >= g_max_depth) {
            g_open++;
            if (bs < 100.0 && bs > *worst_sum) {
                *worst_sum = bs; *om = bm; *otl = tl; *oth = th;
                oex[0] = bx.pl*180/M_PI; oex[1] = bx.ph*180/M_PI; oex[2] = bx.gl; oex[3] = bx.gh;
            }
            return 0;
        }
    }
    int axis = 0;
    if (!cfg->use_near) {
        axis = (100.0 * (bx.ph - bx.pl) >= 59.0 * (bx.gh - bx.gl)) ? 0 : 1;
    } else {
        double w_om = (dep >= 18) ? 18.0 : 4.0;
        double w_v  = (dep >= 18) ? 14.0 : 3.0;
        double sc[4] = {
            100.0 * (bx.ph - bx.pl),
            69.0  * (bx.gh - bx.gl),
            w_om  * ((double)(wr_i - wl_i) * invS),
            w_v   * ((double)(vh_i - vl_i) * invS)
        };
        for (int k = 1; k < 4; k++) if (sc[k] > sc[axis]) axis = k;
    }
    i128 mid = (axis == 0) ? (pl_i + ph_i)/2 : (axis == 1) ? (gl_i + gh_i)/2 : (axis == 2) ? (wl_i + wr_i)/2 : (vl_i + vh_i)/2;
    int nb_save = g_nb, nt_save = g_nt, lo_n = -1, hi_n = -1;
    if (!rec_solve(cfg, thr,
                   pl_i, axis==0?mid:ph_i, gl_i, axis==1?mid:gh_i,
                   wl_i, axis==2?mid:wr_i, vl_i, axis==3?mid:vh_i,
                   dep+1, worst_sum, oex, om, otl, oth, &lo_n))
        { g_nb = nb_save; g_nt = nt_save; return 0; }
    if (!rec_solve(cfg, thr,
                   axis==0?mid:pl_i, ph_i, axis==1?mid:gl_i, gh_i,
                   axis==2?mid:wl_i, wr_i, axis==3?mid:vl_i, vh_i,
                   dep+1, worst_sum, oex, om, otl, oth, &hi_n))
        { g_nb = nb_save; g_nt = nt_save; return 0; }
    if (bnode_out) *bnode_out = alloc_bnode('S', axis, 0, -1, mid, lo_n, hi_n);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <label> <al> <ash> [before] [near] [ej] [extra=pos[:len]] [extra2=pos] [cert=file.json] [word=w] [tid=id] [shifted=0|1] [margin=u] <n:thr:treq ...>\n", argv[0]);
        return 1;
    }
    init_tables();
    const char *label = argv[1]; int al = atoi(argv[2]), ash = atoi(argv[3]);
    int use_before = 0, use_near = 0, use_ej = 0, extra1_pos = -1, extra1_len = 0, extra2_pos = -1, short_extra = 0, short_extra2 = 0, argi = 4;
    const char *cert_path = NULL, *word_str = "";
    int tid_val = -1, shifted_val = 0;
    while (argi < argc) {
        if (strcmp(argv[argi], "before") == 0) { use_before = 1; argi++; }
        else if (strcmp(argv[argi], "near") == 0) { use_near = 1; argi++; }
        else if (strcmp(argv[argi], "ej") == 0) { use_ej = 1; argi++; }
        else if (strncmp(argv[argi], "extra=", 6) == 0) {
            extra1_len = 1;
            if (sscanf(argv[argi] + 6, "%d:%d", &extra1_pos, &extra1_len) < 1) return 1;
            argi++;
        } else if (strncmp(argv[argi], "extra2=", 7) == 0) {
            extra2_pos = atoi(argv[argi] + 7);
            argi++;
        } else if (strncmp(argv[argi], "short_extra=", 12) == 0) {
            short_extra = atoi(argv[argi] + 12);
            argi++;
        } else if (strncmp(argv[argi], "short_extra2=", 13) == 0) {
            short_extra2 = atoi(argv[argi] + 13);
            argi++;
        } else if (strncmp(argv[argi], "maxd=", 5) == 0) {
            g_max_depth = atoi(argv[argi] + 5);
            argi++;
        } else if (strncmp(argv[argi], "cert=", 5) == 0) {
            cert_path = argv[argi] + 5;
            argi++;
        } else if (strncmp(argv[argi], "word=", 5) == 0) {
            word_str = argv[argi] + 5;
            argi++;
        } else if (strncmp(argv[argi], "tid=", 4) == 0) {
            tid_val = atoi(argv[argi] + 4);
            argi++;
        } else if (strncmp(argv[argi], "shifted=", 8) == 0) {
            shifted_val = atoi(argv[argi] + 8);
            argi++;
        } else if (strncmp(argv[argi], "margin=", 7) == 0) {
            g_margin = atoi(argv[argi] + 7) * 1e-6;
            argi++;
        } else break;
    }
    i128 pi_hi = ((i128)3622009729038561536LL), g_hi = (13 * S + 9) / 10;
    i128 om_hi = pi_hi / 2, v_hi = S;
    FILE *fcert = NULL;
    if (cert_path) {
        g_emit_cert = 1;
        g_tnodes = (TauNode *)calloc(MAX_TNODES, sizeof(TauNode));
        g_bnodes = (BoxNode *)calloc(MAX_BNODES, sizeof(BoxNode));
        if (!g_tnodes || !g_bnodes) { fprintf(stderr, "OOM alloc arena\n"); return 3; }
        fcert = fopen(cert_path, "w");
        if (!fcert) { fprintf(stderr, "Cannot open %s\n", cert_path); return 3; }
        fprintf(fcert, "{\"format\":\"%s\",\"label\":\"%s\",\"tid\":%d,\"word\":\"%s\",\"shifted\":%d,\"al\":%d,\"ash\":%d,\"use_before\":%d,\"use_near\":%d,\"use_ej\":%d,\"extra1_pos\":%d,\"extra1_len\":%d,\"extra2_pos\":%d,\"short_extra\":%d,\"short_extra2\":%d,\"pi_hi\":\"",
                (use_near || use_ej || short_extra >= 2 || short_extra2 >= 2) ? "topic23_near_cert_v1" : "topic23_before_cert_v1",
                label, tid_val, word_str, shifted_val, al, ash, use_before, use_near, use_ej, extra1_pos, extra1_len, extra2_pos, short_extra, short_extra2);
        print_i128(fcert, pi_hi);
        fputs("\",\"g_hi\":\"", fcert);
        print_i128(fcert, g_hi);
        fputs("\",\"om_hi\":\"", fcert);
        print_i128(fcert, om_hi);
        fputs("\",\"v_hi\":\"", fcert);
        print_i128(fcert, v_hi);
        fputs("\",\"j64\":", fcert);
        fputs(use_before ? "[7,11,17,23,31,42,54,73,96,128,173]" : "[5,7,11,15,17,23,31,42,54,73,96,128,173,216,272,352,480]", fcert);
        fputs(",\"stages\":[", fcert);
    }
    double x_lbs[13]; for (int i = 0; i < 13; i++) x_lbs[i] = -1.0;
    x_lbs[1] = 0.0; x_lbs[2] = -0.125;
    printf("\n=== %s (al=%d, ash=%d, before=%d, near=%d, ej=%d, e1=%d:%d, e2=%d, shex=%d) ===\n",
           label, al, ash, use_before, use_near, use_ej, extra1_pos, extra1_len, extra2_pos, short_extra);
    fflush(stdout);
    double t_all = (double)clock() / CLOCKS_PER_SEC; int tot = 0;
    for (int s = argi; s < argc; s++) {
        int n_pos, thr_n, treq_n;
        if (sscanf(argv[s], "%d:%d:%d", &n_pos, &thr_n, &treq_n) != 3) return 1;
        static const int BC3[5] = {-768, 122, 170, 218, 256}, BH3[5] = {122, 170, 218, 256, 768};
        static const int BC4[9] = {-768, 122, 170, 218, 256, 290, 340, 390, 512}, BH4[9] = {122, 170, 218, 256, 290, 340, 390, 512, 768};
        int nb = use_before ? (n_pos <= 3 ? 5 : 9) : 1;
        if (fcert) {
            if (s > argi) fputc(',', fcert);
            fprintf(fcert, "{\"n_pos\":%d,\"thr_num\":%d,\"thr_den\":100,\"t_req_num\":%d,\"t_req_den\":10000,\"bands\":[",
                    n_pos, thr_n, treq_n);
        }
        double t0 = (double)clock() / CLOCKS_PER_SEC; int stage_leaves = 0;
        for (int bi = 0; bi < nb; bi++) {
            StepCfg cfg; memset(&cfg, 0, sizeof(cfg));
            cfg.n_pos = n_pos; cfg.al = al; cfg.ash = ash;
            memcpy(cfg.x_lbs, x_lbs, sizeof(x_lbs));
            cfg.t_req = treq_n / 10000.0; cfg.max_tau_depth = 15;
            cfg.use_before = use_before; cfg.use_near = use_near; cfg.use_ej = use_ej; cfg.band_idx = bi;
            cfg.extra1_pos = extra1_pos; cfg.extra1_len = extra1_len; cfg.extra2_pos = extra2_pos; cfg.short_extra = short_extra; cfg.short_extra2 = short_extra2;
            if (use_before) { cfg.band_cut = (n_pos <= 3 ? BC3[bi] : BC4[bi]); cfg.band_high = (n_pos <= 3 ? BH3[bi] : BH4[bi]); }
            g_leaves = 0; g_open = 0; g_nb = 0; g_nt = 0;
            double ws = -1e9, oex[4] = {0}, tl = 0, th = 0; int om = 0, root_b = -1;
            int ok = rec_solve(&cfg, thr_n / 100.0, 0, pi_hi, 0, g_hi, 0, om_hi, 0, v_hi, 0, &ws, oex, &om, &tl, &th, &root_b);
            stage_leaves += g_leaves + g_open;
            if (!ok) {
                printf("  n=%d band=%d/%d (x>=%.2f): leaves=%5d open=%d dt=%.2fs FAIL ws=%+.4f m=%d tau=[%.3f,%.3f] box=(%.2f,%.2f,%.3f,%.3f)\n",
                       n_pos, bi, nb, thr_n/100.0, g_leaves, g_open, (double)clock()/CLOCKS_PER_SEC - t0, ws, om, tl, th, oex[0], oex[1], oex[2], oex[3]);
                fflush(stdout);
                if (fcert) { fclose(fcert); remove(cert_path); }
                return 2;
            }
            if (fcert) {
                if (bi > 0) fputc(',', fcert);
                fprintf(fcert, "{\"bi\":%d,\"cut\":%d,\"high\":%d,\"leaves\":%d,\"tree\":",
                        bi, cfg.band_cut, cfg.band_high, g_leaves);
                write_box_json(fcert, root_b);
                fputc('}', fcert);
            }
        }
        if (fcert) fputs("]}", fcert);
        tot += stage_leaves;
        printf("  n=%d (x>=%.2f, t_req=%.4f, bands=%d): leaves=%5d dt=%.2fs OK!\n",
               n_pos, thr_n/100.0, treq_n/10000.0, nb, stage_leaves, (double)clock()/CLOCKS_PER_SEC - t0);
        fflush(stdout);
        x_lbs[n_pos] = thr_n / 100.0;
    }
    if (fcert) {
        fprintf(fcert, "],\"total_leaves\":%d}\n", tot);
        fclose(fcert);
    }
    printf("  *** %s CLOSED ALL STAGES IN %d LEAVES (%.2fs)!! ***\n", label, tot, (double)clock()/CLOCKS_PER_SEC - t_all);
    fflush(stdout);
    return 0;
}
