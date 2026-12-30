#include <bits/stdc++.h>
using namespace std;
using i128 = __int128_t;

struct PermEvalEven {
    int n, half;
    vector<int> popcnt;
    PermEvalEven(int n_) : n(n_), half(n_/2) {
        int M = 1 << half;
        popcnt.resize(M);
        for (int m = 0; m < M; ++m) popcnt[m] = __builtin_popcount(m);
    }
    i128 eval(const int* c) const {
        int M = 1 << half;
        int64_t H[16][256];
        for (int r = 0; r < n; ++r) {
            int64_t w[8];
            for (int j = 0; j < half; ++j) w[j] = c[abs(r - j)];
            int64_t s0 = 0;
            for (int j = 0; j < half; ++j) s0 += w[j];
            H[r][0] = s0;
            for (int m = 1; m < M; ++m) {
                int bit = __builtin_ctz(m);
                H[r][m] = H[r][m ^ (1 << bit)] - 2 * w[bit];
            }
        }
        int mask_all = M - 1;
        i128 sum = 0;
        for (int a = 0; a < M; ++a) {
            int na = a ^ mask_all;
            if (a < na) {
                i128 p = 1;
                for (int r = 0; r < n; ++r) p *= (H[r][a] + H[n - 1 - r][a]);
                sum += 2 * p;
            }
            for (int b = a + 1; b < M; ++b) {
                int nb = b ^ mask_all;
                int lo = min(na, nb), hi = max(na, nb);
                if (a > lo || (a == lo && b > hi)) continue;
                int mult = (a == lo && b == hi) ? 2 : 4;
                i128 q = 1;
                for (int r = 0; r < n; ++r) q *= (H[r][a] + H[n - 1 - r][b]);
                if ((popcnt[a] ^ popcnt[b]) & 1) sum -= mult * q;
                else sum += mult * q;
            }
        }
        return sum >> n;
    }
};

void test_n(const string& name, vector<int> L, int samples) {
    int n = L.size();
    PermEvalEven pe(n);
    mt19937_64 rng(42 + n);
    int pos = 0, neg = 0, zero = 0;
    double min_rel = 1e9;
    for (int s = 0; s < samples; ++s) {
        shuffle(L.begin(), L.end(), rng);
        if (L[0] > L[n/2]) swap(L[0], L[n/2]); // force c_0 < c_{n/2}
        i128 p1 = pe.eval(L.data());
        swap(L[0], L[n/2]);
        i128 p2 = pe.eval(L.data());
        i128 d = p2 - p1; // per(bigger c_0) - per(bigger c_{n/2})
        if (d > 0) pos++;
        else if (d < 0) neg++;
        else zero++;
        double rel = fabs((double)d) / (double)p1;
        if (rel < min_rel) min_rel = rel;
    }
    cout << name << " n=" << n << " (c_0 < c_{n/2}, d=per(swapped)-per(orig)): pos=" << pos
         << " neg=" << neg << " zero=" << zero << " min_rel=" << setprecision(4) << min_rel << "\n";
}

int main() {
    vector<int> primes = {2,3,5,7,11,13,17,19,23,29,31,37,41,43};
    for (int n : {4, 6, 8, 10, 12, 14}) {
        vector<int> L(n); iota(L.begin(), L.end(), 1);
        test_n("A369831", L, n <= 10 ? 5000 : 1000);
        vector<int> P(primes.begin(), primes.begin() + n);
        test_n("A369833", P, n <= 10 ? 5000 : 1000);
    }
}
