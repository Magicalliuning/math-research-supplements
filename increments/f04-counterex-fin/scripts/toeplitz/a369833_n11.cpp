#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

// Ultra-fast Glynn mod 2^64 (actually exact since for n=11 primes 2..31,
// wait: max perm at n=11 for primes is ~3.5e21 > 2^64 = 1.84e19, so use u64 mod 2^64
// with division by 2^10? Wait: Glynn sum is 2^{n-1} * per.
// Even better: compute Glynn modulo TWO large 64-bit primes OR compute in u128!
// Wait: u128 mul is just 2 instructions on x86_64! Let's check speed of u64 mod P1 + u64 mod 2^64,
// or just exact i128! At n=11, 2^10 = 1024 iterations; 40M * 1024 = 4e10 ops.
// Wait: with reversal symmetry on n=11 (center index 5 fixed x_5 = +1):
// Split {0..4} and {6..10} into 5-bit masks (32 values each).
// Unordered pairs (a <= b) = 32*33/2 = 528 pairs instead of 1024!
// Even better: precompute row_half[r][mask] for r=0..10, mask=0..31!
// Notice by Toeplitz symmetry:
// row_sum[r](a, b) = half_L[r][a] + M[r][5] + half_R[r][b]
// And by reversal: half_R[r][b_rev] = half_L[10-r][b]!
// So ONLY compute H[r][a] for r=0..10, a=0..31 (352 entries, fits in L1 cache)!
// Then for each pair (a <= b): prod = prod_{r=0}^{10} (H[r][a] + M[r][5] + H[10-r][b])!
// Wait: for n=11, each row sum is <= 31*11 = 341 (signed in [-341, 341]).
// Product of 11 numbers <= 341^11 ~ 7.5e27 < 2^93, fits comfortably in signed __int128!!
// And for a != b, multiply contribution by 2 (or add separately and double at end).
// Wait: sign of (a, b) is (-1)^{popcount(a) + popcount(b)}!
// Let's split H into even-popcount a (16 masks) and odd-popcount a (16 masks)!
// EVEN FASTER: compute modulo 2^64 directly in u64 (no 128-bit mul!), divide by 2^10 at the end -> 54 exact low bits!
// Wait: 54 bits for 40M items gives expected false collisions = (4e7)^2 / (2 * 2^54) = 0.044!!
// ZERO false positives practically, AND any candidate is checked with exact i128!!

static int popcnt5[32];
static int even_masks[16], odd_masks[16];

// Compute (2^10 * per(T)) mod 2^64 using reversal folding
inline u64 perm11_shifted_u64(const int c[11]) {
    int64_t H[11][32];
    int64_t mid[11];
    for (int r = 0; r < 11; ++r) {
        mid[r] = c[abs(r - 5)];
        int64_t w[5];
        for (int j = 0; j < 5; ++j) w[j] = c[abs(r - j)];
        int64_t s0 = w[0] + w[1] + w[2] + w[3] + w[4];
        H[r][0] = s0;
        for (int m = 1; m < 32; ++m) {
            int bit = __builtin_ctz(m);
            H[r][m] = H[r][m ^ (1 << bit)] - 2 * w[bit];
        }
    }
    u64 sum_same = 0;
    u64 sum_diff = 0;
    // a == b: always even total popcount -> sign +1
    for (int a = 0; a < 32; ++a) {
        u64 p = 1;
        for (int r = 0; r < 11; ++r) {
            p *= (u64)(H[r][a] + mid[r] + H[10 - r][a]);
        }
        sum_same += p;
    }
    // a < b: if popcnt(a) == popcnt(b) mod 2 -> +1, else -1
    for (int a = 0; a < 32; ++a) {
        int pa = popcnt5[a];
        for (int b = a + 1; b < 32; ++b) {
            u64 p = 1;
            for (int r = 0; r < 11; ++r) {
                p *= (u64)(H[r][a] + mid[r] + H[10 - r][b]);
            }
            if ((pa ^ popcnt5[b]) & 1) sum_diff -= p;
            else sum_diff += p;
        }
    }
    return sum_same + 2 * sum_diff;
}

__int128 perm11_exact(const int c[11]) {
    int64_t H[11][32];
    int64_t mid[11];
    for (int r = 0; r < 11; ++r) {
        mid[r] = c[abs(r - 5)];
        int64_t w[5];
        for (int j = 0; j < 5; ++j) w[j] = c[abs(r - j)];
        int64_t s0 = w[0] + w[1] + w[2] + w[3] + w[4];
        H[r][0] = s0;
        for (int m = 1; m < 32; ++m) {
            int bit = __builtin_ctz(m);
            H[r][m] = H[r][m ^ (1 << bit)] - 2 * w[bit];
        }
    }
    __int128 sum = 0;
    for (int a = 0; a < 32; ++a) {
        __int128 p = 1;
        for (int r = 0; r < 11; ++r) p *= (H[r][a] + mid[r] + H[10 - r][a]);
        sum += p;
        for (int b = a + 1; b < 32; ++b) {
            __int128 q = 1;
            for (int r = 0; r < 11; ++r) q *= (H[r][a] + mid[r] + H[10 - r][b]);
            if ((popcnt5[a] ^ popcnt5[b]) & 1) sum -= 2 * q;
            else sum += 2 * q;
        }
    }
    return sum >> 10;
}

int main() {
    for (int m = 0; m < 32; ++m) popcnt5[m] = __builtin_popcount(m);
    int P[11] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    // Sanity check exact vs shifted_u64
    u64 sh = perm11_shifted_u64(P);
    __int128 ex = perm11_exact(P);
    assert((sh >> 10) == ((u64)ex & ((1ULL << 54) - 1)));
    cout << "Sanity OK: per(2..31) mod 2^54 = " << (sh >> 10) << " exact approx = " << (double)ex << "\n" << flush;

    // 11! = 39,916,800. Store (hash54, perm_idx) -> 39.9M * 12 bytes ~ 480 MB!
    // Use 11 threads? Hard constraint: OMP_NUM_THREADS=1, wait: single thread benchmark first!
    // Wait: let's benchmark 100k perms first to check speed, then run all 39.9M in 1 thread or 6 threads!
    // Wait: user constraint: "显式设置 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 LEAN_NUM_THREADS=1，单任务内存 ≤ 8 GiB" -> stick to single-threaded C++!
    auto t0 = chrono::steady_clock::now();
    constexpr size_t N = 39916800;
    vector<pair<u64, uint32_t>> arr;
    arr.reserve(N);
    int cur[11];
    memcpy(cur, P, sizeof(P));
    uint32_t idx = 0;
    do {
        u64 h = perm11_shifted_u64(cur) >> 10;
        arr.push_back({h, idx++});
    } while (next_permutation(cur, cur + 11));
    auto t1 = chrono::steady_clock::now();
    cout << "Computed " << idx << " perms in "
         << chrono::duration<double>(t1 - t0).count() << "s\n" << flush;

    sort(arr.begin(), arr.end());
    auto t2 = chrono::steady_clock::now();
    cout << "Sorted in " << chrono::duration<double>(t2 - t1).count() << "s\n" << flush;

    // Helper to recover permutation from rank idx
    auto unrank = [&](uint32_t r, int out[11]) {
        vector<int> avail(P, P + 11);
        static const uint32_t fact[11] = {1,1,2,6,24,120,720,5040,40320,362880,3628800};
        for (int i = 0; i < 11; ++i) {
            uint32_t f = fact[10 - i];
            uint32_t q = r / f;
            r %= f;
            out[i] = avail[q];
            avail.erase(avail.begin() + q);
        }
    };

    size_t mod_hits = 0, exact_hits = 0;
    for (size_t i = 1; i < arr.size(); ++i) {
        if (arr[i].first == arr[i - 1].first) {
            mod_hits++;
            int a[11], b[11];
            unrank(arr[i - 1].second, a);
            unrank(arr[i].second, b);
            __int128 ea = perm11_exact(a);
            __int128 eb = perm11_exact(b);
            if (ea == eb) {
                exact_hits++;
                cout << "!!! EXACT COLLISION FOUND AT n=11 (A369833) !!!\n";
                cout << "a = ["; for (int x : a) cout << x << " "; cout << "]\n";
                cout << "b = ["; for (int x : b) cout << x << " "; cout << "]\n";
            }
        }
    }
    cout << "Done A369833 n=11: mod54_hits=" << mod_hits << " exact_hits=" << exact_hits << "\n";
}
