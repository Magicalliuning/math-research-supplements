#include <bits/stdc++.h>
using namespace std;

// Fast sieve up to MAXV
const int MAXV = 40000000;
vector<uint8_t> is_prime(MAXV + 1, 1);
vector<int> spf(MAXV + 1, 0);

void init_sieve() {
    is_prime[0] = is_prime[1] = 0;
    for (int i = 2; i <= MAXV; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            if (1LL * i * i <= MAXV) {
                for (int j = i * i; j <= MAXV; j += i) {
                    if (spf[j] == 0) spf[j] = i;
                    is_prime[j] = 0;
                }
            }
        }
    }
}

vector<int> prime_factors(int n) {
    vector<int> res;
    while (n > 1) {
        int p = spf[n];
        res.push_back(p);
        while (n % p == 0) n /= p;
    }
    return res;
}

void run_ekg(int c, int N) {
    // a(1) = 2+c, a(2) = 3+c
    // Maintain for each prime q the smallest candidate m = q*k (with m-c prime, unused)
    // Better: maintain next_k[q] such that we scan k = next_k[q], next_k[q]+1, ...
    // Actually since q*k - c must be prime, for odd q and even c, k must be odd (unless q*k - c == 2)
    unordered_set<int> used;
    used.reserve(N * 2);
    unordered_map<int, int> next_k;
    next_k.reserve(N);

    vector<int> seq;
    seq.reserve(N + 2);
    seq.push_back(2 + c);
    seq.push_back(3 + c);
    used.insert(2 + c);
    used.insert(3 + c);

    int max_val = 3 + c;
    int cnt3 = 0, cnt5 = 0, cnt7 = 0, cnt11 = 0;
    int max_gap3 = 0, last3 = -1;
    int max_gap5 = 0, last5 = -1;
    int max_min_pf = 0;
    // Track how many times a(n+1) > p * X etc., and track consecutive steps without 3,5,7
    int max_no_small_11 = 0, cur_no_small_11 = 0;
    int max_no_small_31 = 0, cur_no_small_31 = 0;

    for (int step = 2; step < N; ++step) {
        int prev = seq.back();
        auto pfs = prime_factors(prev);
        int best = INT_MAX;
        for (int q : pfs) {
            int &k = next_k[q];
            if (k == 0) k = 1;
            while (true) {
                long long cand = 1LL * q * k;
                if (cand > MAXV) { best = -1; break; }
                int m = (int)cand;
                if (m > c + 1 && is_prime[m - c] && !used.count(m)) {
                    if (m < best) best = m;
                    break;
                }
                k++;
            }
            if (best == -1) break;
        }
        if (best == -1 || best == INT_MAX) {
            cout << "c=" << c << " hit MAXV at step=" << step << "\n";
            break;
        }
        seq.push_back(best);
        used.insert(best);
        if (best > max_val) max_val = best;
        if (best % 3 == 0) { cnt3++; if (last3 >= 0) max_gap3 = max(max_gap3, step - last3); last3 = step; }
        if (best % 5 == 0) { cnt5++; if (last5 >= 0) max_gap5 = max(max_gap5, step - last5); last5 = step; }
        if (best % 7 == 0) cnt7++;
        if (best % 11 == 0) cnt11++;
        int mpf = spf[best];
        if (mpf > max_min_pf) max_min_pf = mpf;
        if (mpf > 11) { cur_no_small_11++; max_no_small_11 = max(max_no_small_11, cur_no_small_11); } else cur_no_small_11 = 0;
        if (mpf > 31) { cur_no_small_31++; max_no_small_31 = max(max_no_small_31, cur_no_small_31); } else cur_no_small_31 = 0;
    }

    // Smallest missing prime p (i.e. p+c not in used)
    int smallest_missing = -1;
    for (int p = 2; p + c <= MAXV; ++p) {
        if (is_prime[p] && !used.count(p + c)) { smallest_missing = p; break; }
    }
    cout << "c=" << setw(2) << c
         << " N=" << seq.size()
         << " max_val=" << max_val
         << " smallest_missing_p=" << smallest_missing
         << " | cnt3=" << cnt3 << "(maxgap=" << max_gap3 << ")"
         << " cnt5=" << cnt5 << "(maxgap=" << max_gap5 << ")"
         << " cnt7=" << cnt7 << " cnt11=" << cnt11
         << " | max_spf=" << max_min_pf
         << " run>11=" << max_no_small_11
         << " run>31=" << max_no_small_31 << "\n";
}

// Test Clear(c, B, p, X): does ANY prime p <= X satisfy Clear(c, B, p, X)?
// Wait: Clear(c, B, p, X) means: for ALL r <= X with (p*r - c) prime, all prime factors of r are > B.
void test_clear(int c, int B, int X) {
    // Check primes p in [B+1, X] (for speed check up to X where p*X <= MAXV? Wait: for X=5000, p*X <= 2.5e7 <= MAXV!)
    int clear_cnt = 0;
    int max_clear_p = -1;
    int forced_empty_clear = 0;
    for (int p = 3; p <= X; ++p) {
        if (!is_prime[p]) continue;
        bool ok = true;
        // Check if there exists r <= X with some prime factor d <= B such that p*r - c is prime
        for (int r = 2; r <= X; ++r) {
            if (spf[r] <= B) {
                int v = p * r - c;
                if (v >= 2 && is_prime[v]) { ok = false; break; }
            }
        }
        if (ok) {
            clear_cnt++;
            max_clear_p = p;
        }
    }
    cout << "Clear test c=" << c << " B=" << B << " X=" << X << ": count=" << clear_cnt << " max_p=" << max_clear_p << "\n";
}

int main() {
    init_sieve();
    cout << "=== EKG TRAJECTORIES (N=200000) ===\n" << flush;
    for (int c : {2, 4, 8, 16, 32}) run_ekg(c, 200000);
    cout << "\n=== CLEAR(c, B, p, X) TESTS ===\n" << flush;
    for (int B : {3, 5, 7, 11}) {
        for (int X : {100, 500, 2000, 6000}) {
            test_clear(2, B, X);
        }
    }
    for (int c : {4, 8, 16, 32}) test_clear(c, 5, 6000);
}
