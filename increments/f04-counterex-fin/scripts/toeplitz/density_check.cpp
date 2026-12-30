#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using i64 = int64_t;
using i128 = __int128_t;

// Fast Glynn permanent for n <= 16 (symmetric Toeplitz)
// Uses 2^{n-1} Gray code steps with reversal optimization? Simple Gray code over x_0=+1, x_1..x_{n-1} in {-1,+1}
i128 perm_glynn(int n, const int* c) {
    int M[20][20];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            M[i][j] = c[abs(i - j)];
    int rs[20];
    for (int i = 0; i < n; ++i) {
        int s = 0;
        for (int j = 0; j < n; ++j) s += M[i][j];
        rs[i] = s;
    }
    i128 sum = 0;
    auto add_prod = [&](int sign) {
        i128 p = 1;
        for (int i = 0; i < n; ++i) p *= rs[i];
        sum += sign * p;
    };
    add_prod(1);
    int gray = 0;
    int sign = 1;
    int total = 1 << (n - 1);
    for (int step = 1; step < total; ++step) {
        int g = step ^ (step >> 1);
        int diff = g ^ gray;
        int col = __builtin_ctz(diff) + 1; // 1..n-1
        if (g & diff) {
            // flipped from +1 to -1
            for (int i = 0; i < n; ++i) rs[i] -= 2 * M[i][col];
        } else {
            // flipped from -1 to +1
            for (int i = 0; i < n; ++i) rs[i] += 2 * M[i][col];
        }
        gray = g;
        sign = -sign;
        add_prod(sign);
    }
    return sum >> (n - 1);
}

void analyze_exact(const string& name, vector<int> L) {
    int n = L.size();
    sort(L.begin(), L.end());
    vector<pair<i128, vector<int>>> vals;
    do {
        vals.push_back({perm_glynn(n, L.data()), L});
    } while (next_permutation(L.begin(), L.end()));
    sort(vals.begin(), vals.end(), [](auto& a, auto& b){ return a.first < b.first; });
    i128 min_gap = -1;
    size_t best_i = 0;
    int collisions = 0;
    // Also check log-binned density: in each octave [v, 2v], compute count^2 / (2 * v)
    double max_local_expect = 0;
    size_t l = 0;
    for (size_t i = 0; i < vals.size(); ++i) {
        if (i > 0) {
            i128 g = vals[i].first - vals[i-1].first;
            if (g == 0) collisions++;
            if (min_gap < 0 || g < min_gap) { min_gap = g; best_i = i; }
        }
        while (vals[l].first * 2 < vals[i].first) l++;
        double cnt = (double)(i - l + 1);
        double span = (double)(vals[i].first - vals[l].first);
        if (cnt > 10 && span > 0) {
            double ex = cnt * cnt / (2.0 * span);
            if (ex > max_local_expect) max_local_expect = ex;
        }
    }
    // Check total sum of local expected collisions across 50 quantile bins
    double sum_bin_expect = 0;
    int B = min((int)vals.size() / 20, 50);
    if (B > 0) {
        for (int b = 0; b < B; ++b) {
            size_t s = b * vals.size() / B;
            size_t e = (b + 1) * vals.size() / B - 1;
            double cnt = (double)(e - s + 1);
            double span = (double)(vals[e].first - vals[s].first);
            if (span > 0) sum_bin_expect += cnt * cnt / (2.0 * span);
        }
    }
    cout << name << " n=" << n << " N=" << vals.size()
         << " coll=" << collisions
         << " min_gap=" << (long long)min_gap
         << " sum_E[coll]=" << setprecision(4) << sum_bin_expect
         << " max_oct_E=" << max_local_expect
         << " min_v=" << (double)vals.front().first
         << " max_v=" << (double)vals.back().first << "\n";
    if (min_gap <= 100) {
        cout << "  closest pair: [";
        for (int x : vals[best_i-1].second) cout << x << " ";
        cout << "] vs [";
        for (int x : vals[best_i].second) cout << x << " ";
        cout << "] diff=" << (long long)min_gap << " val=" << (double)vals[best_i].first << "\n";
    }
}

int main() {
    vector<int> primes = {2,3,5,7,11,13,17,19,23,29};
    for (int n = 4; n <= 9; ++n) {
        vector<int> L(n); iota(L.begin(), L.end(), 1);
        analyze_exact("A369831", L);
    }
    for (int n = 4; n <= 9; ++n) {
        vector<int> L(primes.begin(), primes.begin() + n);
        analyze_exact("A369833", L);
    }
}
