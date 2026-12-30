#include <bits/stdc++.h>
using namespace std;

// Exact hitting set B&B: prove no hitting set of size <= B exists for all axis-parallel squares in N x N
struct BnB {
    int N, V, NS;
    vector<array<int,4>> sq;
    vector<vector<int>> v2sq;
    long long nodes = 0;
    bool found = false;
    chrono::steady_clock::time_point t0;
    double limit_s = 15.0;
    bool timed_out = false;

    BnB(int n) : N(n), V(n*n), v2sq(n*n) {
        for (int d = 1; d < N; ++d)
            for (int x = 0; x + d < N; ++x)
                for (int y = 0; y + d < N; ++y) {
                    array<int,4> s = {y*N+x, y*N+(x+d), (y+d)*N+x, (y+d)*N+(x+d)};
                    int id = sq.size();
                    sq.push_back(s);
                    for (int k = 0; k < 4; ++k) v2sq[s[k]].push_back(id);
                }
        NS = sq.size();
    }

    // state[v]: 0=undecided, 1=IN S (kept), 2=HOLE (deleted)
    void dfs(int budget, vector<uint8_t>& st, vector<int>& hit_cnt, vector<int>& rem_cnt) {
        if (found || timed_out) return;
        nodes++;
        if ((nodes & 8191) == 0) {
            if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > limit_s) {
                timed_out = true; return;
            }
        }
        // Unit propagation: if an unhit square has rem_cnt == 0 -> prune; rem_cnt == 1 -> force hole!
        vector<int> forced;
        int cur_b = budget;
        bool ok = true;
        bool changed = true;
        while (changed && ok) {
            changed = false;
            for (int s = 0; s < NS; ++s) {
                if (hit_cnt[s] > 0) continue;
                if (rem_cnt[s] == 0) { ok = false; break; }
                if (rem_cnt[s] == 1) {
                    // Find the unique undecided vertex
                    int u = -1;
                    for (int k = 0; k < 4; ++k) if (st[sq[s][k]] == 0) { u = sq[s][k]; break; }
                    if (u != -1) {
                        if (cur_b == 0) { ok = false; break; }
                        st[u] = 2; cur_b--; forced.push_back(u); changed = true;
                        for (int id : v2sq[u]) { hit_cnt[id]++; rem_cnt[id]--; }
                    }
                }
            }
        }
        auto undo_forced = [&]() {
            for (int u : forced) {
                st[u] = 0;
                for (int id : v2sq[u]) { hit_cnt[id]--; rem_cnt[id]++; }
            }
        };
        if (!ok) { undo_forced(); return; }

        // Greedy disjoint packing of unhit squares (shortest rem_cnt first!)
        // Also pick branching vertex with highest weighted incidence in unhit squares
        static uint8_t used[256];
        memset(used, 0, V);
        int pack = 0;
        int unhit = 0;
        int score[256]{};
        int wtab[5] = {0, 0, 128, 8, 2};
        for (int rsz = 2; rsz <= 4; ++rsz) {
            for (int s = 0; s < NS; ++s) {
                if (hit_cnt[s] > 0 || rem_cnt[s] != rsz) continue;
                unhit++;
                bool disj = true;
                for (int k = 0; k < 4; ++k) {
                    int u = sq[s][k];
                    if (st[u] == 0) {
                        score[u] += wtab[rsz];
                        if (used[u]) disj = false;
                    }
                }
                if (disj) {
                    pack++;
                    if (pack > cur_b) { undo_forced(); return; }
                    for (int k = 0; k < 4; ++k) if (st[sq[s][k]] == 0) used[sq[s][k]] = 1;
                }
            }
        }
        if (unhit == 0) { found = true; undo_forced(); return; }
        if (cur_b == 0) { undo_forced(); return; }

        // Branch on highest-score undecided vertex
        int best_v = -1, best_sc = -1;
        for (int v = 0; v < V; ++v) if (st[v] == 0 && score[v] > best_sc) { best_sc = score[v]; best_v = v; }
        if (best_v == -1) { undo_forced(); return; }

        // Branch 1: best_v is HOLE
        st[best_v] = 2;
        for (int id : v2sq[best_v]) { hit_cnt[id]++; rem_cnt[id]--; }
        dfs(cur_b - 1, st, hit_cnt, rem_cnt);
        for (int id : v2sq[best_v]) { hit_cnt[id]--; rem_cnt[id]++; }

        // Branch 2: best_v is IN S
        if (!found && !timed_out) {
            st[best_v] = 1;
            for (int id : v2sq[best_v]) rem_cnt[id]--;
            dfs(cur_b, st, hit_cnt, rem_cnt);
            for (int id : v2sq[best_v]) rem_cnt[id]++;
        }
        st[best_v] = 0;
        undo_forced();
    }

    void solve(int max_holes, double lim) {
        limit_s = lim;
        t0 = chrono::steady_clock::now();
        vector<uint8_t> st(V, 0);
        vector<int> hit_cnt(NS, 0), rem_cnt(NS, 4);
        dfs(max_holes, st, hit_cnt, rem_cnt);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "BnB n=" << setw(2) << N << " max_holes=" << setw(2) << max_holes
             << " (|S|>=" << N*N - max_holes << "): "
             << (found ? "SAT" : (timed_out ? "TIMEOUT" : "UNSAT"))
             << " nodes=" << nodes << " time=" << fixed << setprecision(3) << dt << "s\n" << flush;
    }
};

int main() {
    BnB(7).solve(16, 15.0);
    BnB(8).solve(22, 15.0);
    BnB(9).solve(29, 15.0);
    BnB(10).solve(38, 15.0);
}
