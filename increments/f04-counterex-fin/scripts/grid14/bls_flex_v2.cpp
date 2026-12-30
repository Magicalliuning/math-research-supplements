#include <bits/stdc++.h>
using namespace std;

// Calibrated Breakout Local Search v2:
// - Fixed viol==0 escape (forces best addition when viol==0 & sz<target)
// - Dynamic clause weighting (PAWS) with smooth multiplicative decay
// - Guided kicks (Benlic-Hao BLS) before restarting
// - Saves every distinct (D4 distance > 24) (target-1) island and any target solution!
struct BLS2 {
    int N, V, NS;
    vector<array<int,4>> squares;
    vector<vector<int>> v2sq;
    vector<uint8_t> in;
    vector<int> sq_cnt, tabu, viol_rem, viol_add;
    vector<double> w, gain_rem, cost_add;
    int sz = 0, viol = 0;

    BLS2(int n) : N(n), V(n*n), v2sq(n*n), in(n*n), tabu(n*n), viol_rem(n*n), viol_add(n*n), gain_rem(n*n), cost_add(n*n) {
        for (int d = 1; d < N; ++d)
            for (int x = 0; x + d < N; ++x)
                for (int y = 0; y + d < N; ++y) {
                    array<int,4> s = {y*N+x, y*N+(x+d), (y+d)*N+x, (y+d)*N+(x+d)};
                    int id = squares.size();
                    squares.push_back(s);
                    for (int k = 0; k < 4; ++k) v2sq[s[k]].push_back(id);
                }
        NS = squares.size();
        sq_cnt.resize(NS);
        w.resize(NS);
    }

    void recompute() {
        viol = 0;
        fill(gain_rem.begin(), gain_rem.end(), 0.0);
        fill(cost_add.begin(), cost_add.end(), 0.0);
        fill(viol_rem.begin(), viol_rem.end(), 0);
        fill(viol_add.begin(), viol_add.end(), 0);
        for (int s = 0; s < NS; ++s) {
            int c = sq_cnt[s];
            if (c == 4) {
                viol++;
                for (int k = 0; k < 4; ++k) {
                    int u = squares[s][k];
                    gain_rem[u] += w[s];
                    viol_rem[u]++;
                }
            } else if (c == 3) {
                for (int k = 0; k < 4; ++k) {
                    int u = squares[s][k];
                    if (!in[u]) { cost_add[u] += w[s]; viol_add[u]++; break; }
                }
            }
        }
    }

    void flip(int v) {
        if (in[v]) {
            in[v] = 0; sz--;
            for (int s : v2sq[v]) {
                int oc = sq_cnt[s]--;
                if (oc == 4) {
                    viol--;
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        gain_rem[u] -= w[s];
                        viol_rem[u]--;
                    }
                    cost_add[v] += w[s];
                    viol_add[v]++;
                } else if (oc == 3) {
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        if (u != v && !in[u]) { cost_add[u] -= w[s]; viol_add[u]--; break; }
                    }
                }
            }
        } else {
            in[v] = 1; sz++;
            for (int s : v2sq[v]) {
                int oc = sq_cnt[s]++;
                if (oc == 3) {
                    cost_add[v] -= w[s];
                    viol_add[v]--;
                    viol++;
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        gain_rem[u] += w[s];
                        viol_rem[u]++;
                    }
                } else if (oc == 2) {
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        if (!in[u]) { cost_add[u] += w[s]; viol_add[u]++; break; }
                    }
                }
            }
        }
    }

    int min_d4_dist(const vector<uint8_t>& a, const vector<uint8_t>& b) const {
        int best = V;
        for (int sym = 0; sym < 8; ++sym) {
            int d = 0;
            for (int y = 0; y < N; ++y)
                for (int x = 0; x < N; ++x) {
                    int tx = x, ty = y;
                    if (sym & 1) tx = N - 1 - tx;
                    if (sym & 2) ty = N - 1 - ty;
                    if (sym & 4) swap(tx, ty);
                    if (a[y*N+x] != b[ty*N+tx]) d++;
                }
            if (d < best) best = d;
        }
        return best;
    }

    vector<uint16_t> canon(const vector<uint8_t>& b) const {
        vector<uint16_t> best(N, 0xFFFF);
        for (int sym = 0; sym < 8; ++sym) {
            vector<uint16_t> cur(N, 0);
            for (int y = 0; y < N; ++y)
                for (int x = 0; x < N; ++x)
                    if (b[y*N+x]) {
                        int tx = x, ty = y;
                        if (sym & 1) tx = N - 1 - tx;
                        if (sym & 2) ty = N - 1 - ty;
                        if (sym & 4) swap(tx, ty);
                        cur[ty] |= (1u << tx);
                    }
            if (cur < best) best = cur;
        }
        return best;
    }

    void run(int target_sz, int time_limit_s, uint64_t seed, const string& save_prefix = "") {
        mt19937_64 rng(seed);
        auto t0 = chrono::steady_clock::now();
        int best_sf = 0, restarts = 0;
        long long total_steps = 0;
        set<vector<uint16_t>> seen_m1;
        vector<vector<uint8_t>> islands;

        while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < time_limit_s) {
            restarts++;
            fill(in.begin(), in.end(), 0);
            fill(sq_cnt.begin(), sq_cnt.end(), 0);
            fill(w.begin(), w.end(), 1.0);
            fill(tabu.begin(), tabu.end(), 0);
            sz = 0; viol = 0;
            recompute();

            vector<int> ord(V); iota(ord.begin(), ord.end(), 0);
            shuffle(ord.begin(), ord.end(), rng);
            for (int u : ord) if (viol_add[u] == 0) flip(u);
            for (int u : ord) if (!in[u] && sz < target_sz) flip(u);

            // Effective alpha range where adding a vertex creating 2 squares is competitive!
            double alpha = 2.2 + 0.35 * (restarts % 7); // 2.2 .. 4.3
            double w_inc = 0.6 + 0.2 * ((restarts / 7) % 4);
            int local_best_gap = 999;
            int no_imp = 0, kicks = 0;

            for (int step = 1; step <= 250000; ++step) {
                total_steps++;
                if (viol == 0) {
                    if (sz > best_sf) {
                        best_sf = sz;
                        cout << "[v2 n=" << N << " t=" << fixed << setprecision(2)
                             << chrono::duration<double>(chrono::steady_clock::now() - t0).count()
                             << "s r=" << restarts << "] NEW BEST SF |S|=" << best_sf << " / " << target_sz << "\n" << flush;
                    }
                    if (sz >= target_sz) {
                        cout << "!!! BLS2 SOLVED n=" << N << " |S|=" << sz << " in "
                             << fixed << setprecision(2)
                             << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s !!!\n" << flush;
                        if (!save_prefix.empty()) {
                            ofstream f(save_prefix + "_SOL.txt");
                            f << "sz=" << sz << " rows:";
                            for (int y = 0; y < N; ++y) {
                                int m = 0;
                                for (int x = 0; x < N; ++x) if (in[y*N+x]) m |= (1 << x);
                                f << " " << m;
                            }
                            f << "\n";
                        }
                        return;
                    }
                    if (sz == target_sz - 1 && !save_prefix.empty()) {
                        auto c = canon(in);
                        if (seen_m1.insert(c).second) {
                            bool fresh = true;
                            for (auto& isl : islands) if (min_d4_dist(in, isl) <= 24) { fresh = false; break; }
                            if (fresh) {
                                islands.push_back(in);
                                ofstream f(save_prefix + "_islands.txt", ios::app);
                                f << "island=" << islands.size() << " sz=" << sz << " rows:";
                                for (int y = 0; y < N; ++y) {
                                    int m = 0;
                                    for (int x = 0; x < N; ++x) if (in[y*N+x]) m |= (1 << x);
                                    f << " " << m;
                                }
                                f << "\n";
                            }
                        }
                    }
                }
                int gap = viol + max(0, target_sz - sz);
                if (gap < local_best_gap) { local_best_gap = gap; no_imp = 0; }
                else no_imp++;

                // If viol == 0 and sz < target_sz, pick lowest cost_add absent vertex to push sz up!
                int best_u = -1;
                double best_d = 1e18;
                if (viol == 0 && sz < target_sz) {
                    int ties = 0;
                    for (int u = 0; u < V; ++u) {
                        if (in[u]) continue;
                        if (tabu[u] > step && viol_add[u] > 0) continue;
                        double d = cost_add[u];
                        if (d < best_d - 1e-9) { best_d = d; best_u = u; ties = 1; }
                        else if (fabs(d - best_d) <= 1e-9 && rng() % (++ties) == 0) best_u = u;
                    }
                    if (best_u == -1) {
                        do { best_u = rng() % V; } while (in[best_u]);
                    }
                    flip(best_u);
                    tabu[best_u] = step + 4 + (rng() % 7);
                    continue;
                }

                double cur_pen = alpha * max(0, target_sz - sz) + 0.3 * max(0, sz - target_sz);
                int ties = 0;
                for (int u = 0; u < V; ++u) {
                    double dw = in[u] ? -gain_rem[u] : cost_add[u];
                    int nv = viol + (in[u] ? -viol_rem[u] : viol_add[u]);
                    int nsz = sz + (in[u] ? -1 : 1);
                    if (nv == 0 && nsz >= target_sz) { best_u = u; best_d = -1e9; break; }
                    int ngap = nv + max(0, target_sz - nsz);
                    if (tabu[u] > step && ngap >= local_best_gap) continue;
                    double npen = alpha * max(0, target_sz - nsz) + 0.3 * max(0, nsz - target_sz);
                    double d = dw + (npen - cur_pen);
                    if (d < best_d - 1e-9) { best_d = d; best_u = u; ties = 1; }
                    else if (fabs(d - best_d) <= 1e-9 && rng() % (++ties) == 0) best_u = u;
                }
                if (best_u == -1) best_u = rng() % V;
                if (best_d >= -1e-9 && viol > 0) {
                    for (int s = 0; s < NS; ++s) {
                        if (sq_cnt[s] == 4) {
                            w[s] += w_inc;
                            for (int k = 0; k < 4; ++k) gain_rem[squares[s][k]] += w_inc;
                        }
                    }
                    if ((rng() & 63) == 0) {
                        for (int s = 0; s < NS; ++s) w[s] = 1.0 + 0.85 * (w[s] - 1.0);
                        recompute();
                    }
                }
                flip(best_u);
                tabu[best_u] = step + 5 + (rng() % 10);

                if (no_imp >= 6000) {
                    kicks++;
                    if (kicks > 4) break;
                    // Guided kick: flip 6-12 random cells to escape deep basin
                    int ksz = 6 + (rng() % 7);
                    for (int k = 0; k < ksz; ++k) {
                        int u = rng() % V;
                        flip(u);
                        tabu[u] = step + 6;
                    }
                    no_imp = 0;
                    local_best_gap = viol + max(0, target_sz - sz);
                }
            }
        }
        cout << "BLS2 n=" << N << " target=" << target_sz << ": restarts=" << restarts
             << " steps=" << total_steps << " best_sf=" << best_sf
             << " unique_(target-1)=" << seen_m1.size()
             << " distinct_islands=" << islands.size() << "\n" << flush;
    }
};

int main(int argc, char** argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 0;
    if (mode == 0) {
        BLS2(12).run(85, 20, 12345);
        BLS2(13).run(98, 20, 67890);
    } else {
        int secs = (argc > 2) ? stoi(argv[2]) : 180;
        uint64_t seed = (argc > 3) ? stoull(argv[3]) : 20261230113ULL;
        BLS2(14).run(113, secs, seed, "/nas/CodexData/agy-math/counterex-fin/grid14/bls2_14");
    }
}
