#include <bits/stdc++.h>
using namespace std;

// Parallel Tempering Simulated Annealing (12 replicas from T=0.05 to T=1.2, exact O(1) incremental updates)
// Energy E = lam * viol - sz (want viol==0 and sz==target!)
struct Replica {
    vector<uint8_t> in;
    vector<int> sq_cnt, viol_rem, viol_add;
    int sz = 0, viol = 0;
    double T, lam;
};

void run_pt(int N, int target_sz, int time_limit_s, uint64_t seed, const string& save_prefix = "") {
    int V = N * N;
    vector<array<int,4>> squares;
    vector<vector<int>> v2sq(V);
    for (int d = 1; d < N; ++d)
        for (int x = 0; x + d < N; ++x)
            for (int y = 0; y + d < N; ++y) {
                array<int,4> s = {y*N+x, y*N+(x+d), (y+d)*N+x, (y+d)*N+(x+d)};
                int id = squares.size();
                squares.push_back(s);
                for (int k = 0; k < 4; ++k) v2sq[s[k]].push_back(id);
            }
    int NS = squares.size();
    const int NR = 16;
    vector<Replica> reps(NR);
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);

    auto flip = [&](Replica& r, int v) {
        if (r.in[v]) {
            r.in[v] = 0; r.sz--;
            for (int s : v2sq[v]) {
                int oc = r.sq_cnt[s]--;
                if (oc == 4) {
                    r.viol--;
                    for (int k = 0; k < 4; ++k) r.viol_rem[squares[s][k]]--;
                    r.viol_add[v]++;
                } else if (oc == 3) {
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        if (u != v && !r.in[u]) { r.viol_add[u]--; break; }
                    }
                }
            }
        } else {
            r.in[v] = 1; r.sz++;
            for (int s : v2sq[v]) {
                int oc = r.sq_cnt[s]++;
                if (oc == 3) {
                    r.viol_add[v]--;
                    r.viol++;
                    for (int k = 0; k < 4; ++k) r.viol_rem[squares[s][k]]++;
                } else if (oc == 2) {
                    for (int k = 0; k < 4; ++k) {
                        int u = squares[s][k];
                        if (!r.in[u]) { r.viol_add[u]++; break; }
                    }
                }
            }
        }
    };

    for (int i = 0; i < NR; ++i) {
        auto& r = reps[i];
        r.in.assign(V, 0);
        r.sq_cnt.assign(NS, 0);
        r.viol_rem.assign(V, 0);
        r.viol_add.assign(V, 0);
        r.T = 0.04 * pow(25.0, (double)i / (NR - 1)); // 0.04 .. 1.00
        r.lam = 1.65; // key! penalty per square slightly > 1 so viol=1 costs 1.65 points, allowing 1-square bridges!
        for (int v = 0; v < V; ++v) if (U(rng) < 0.55) flip(r, v);
    }

    auto t0 = chrono::steady_clock::now();
    int best_sf = 0;
    long long sweeps = 0;
    vector<vector<uint8_t>> islands;
    auto min_d4_dist = [&](const vector<uint8_t>& a, const vector<uint8_t>& b) {
        int best = V;
        for (int sym = 0; sym < 8; ++sym) {
            int d = 0;
            for (int y = 0; y < N; ++y)
                for (int x = 0; x < N; ++x) {
                    int tx = x, ty = y;
                    if (sym & 1) tx = N-1-tx;
                    if (sym & 2) ty = N-1-ty;
                    if (sym & 4) swap(tx, ty);
                    if (a[y*N+x] != b[ty*N+tx]) d++;
                }
            if (d < best) best = d;
        }
        return best;
    };

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < time_limit_s) {
        sweeps++;
        for (int i = 0; i < NR; ++i) {
            auto& r = reps[i];
            double invT = 1.0 / r.T;
            for (int step = 0; step < 400; ++step) {
                int v = rng() % V;
                int dv = r.in[v] ? -r.viol_rem[v] : r.viol_add[v];
                int dsz = r.in[v] ? -1 : 1;
                double dE = r.lam * dv - dsz;
                if (dE <= 0.0 || U(rng) < exp(-dE * invT)) {
                    flip(r, v);
                    if (r.viol == 0) {
                        if (r.sz > best_sf) {
                            best_sf = r.sz;
                            cout << "[PT n=" << N << " t=" << fixed << setprecision(2)
                                 << chrono::duration<double>(chrono::steady_clock::now() - t0).count()
                                 << "s sw=" << sweeps << " rep=" << i << "] NEW BEST SF |S|=" << best_sf << " / " << target_sz << "\n" << flush;
                        }
                        if (r.sz >= target_sz) {
                            cout << "!!! PT-SA SOLVED n=" << N << " |S|=" << r.sz << " in "
                                 << fixed << setprecision(2)
                                 << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s !!!\n" << flush;
                            if (!save_prefix.empty()) {
                                ofstream f(save_prefix + "_SOL.txt");
                                f << "sz=" << r.sz << " rows:";
                                for (int y = 0; y < N; ++y) {
                                    int m = 0;
                                    for (int x = 0; x < N; ++x) if (r.in[y*N+x]) m |= (1 << x);
                                    f << " " << m;
                                }
                                f << "\n";
                            }
                            return;
                        }
                        if (r.sz == target_sz - 1 && !save_prefix.empty()) {
                            bool fresh = true;
                            for (auto& isl : islands) if (min_d4_dist(r.in, isl) <= 24) { fresh = false; break; }
                            if (fresh) {
                                islands.push_back(r.in);
                                ofstream f(save_prefix + "_islands.txt", ios::app);
                                f << "island=" << islands.size() << " sz=" << r.sz << " rows:";
                                for (int y = 0; y < N; ++y) {
                                    int m = 0;
                                    for (int x = 0; x < N; ++x) if (r.in[y*N+x]) m |= (1 << x);
                                    f << " " << m;
                                }
                                f << "\n";
                            }
                        }
                    }
                }
            }
        }
        // Replica exchange (Parallel Tempering swap!)
        for (int i = (sweeps & 1); i + 1 < NR; i += 2) {
            double E1 = reps[i].lam * reps[i].viol - reps[i].sz;
            double E2 = reps[i+1].lam * reps[i+1].viol - reps[i+1].sz;
            double d = (1.0 / reps[i].T - 1.0 / reps[i+1].T) * (E1 - E2);
            if (d >= 0.0 || U(rng) < exp(d)) {
                swap(reps[i].in, reps[i+1].in);
                swap(reps[i].sq_cnt, reps[i+1].sq_cnt);
                swap(reps[i].viol_rem, reps[i+1].viol_rem);
                swap(reps[i].viol_add, reps[i+1].viol_add);
                swap(reps[i].sz, reps[i+1].sz);
                swap(reps[i].viol, reps[i+1].viol);
            }
        }
    }
    cout << "PT-SA n=" << N << " target=" << target_sz << ": sweeps=" << sweeps
         << " best_sf=" << best_sf << " distinct_islands=" << islands.size() << "\n" << flush;
}

int main(int argc, char** argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 0;
    if (mode == 0) {
        run_pt(12, 85, 15, 11111);
        run_pt(13, 98, 15, 22222);
    } else {
        int secs = (argc > 2) ? stoi(argv[2]) : 180;
        uint64_t seed = (argc > 3) ? stoull(argv[3]) : 20261230777ULL;
        run_pt(14, 113, secs, seed, "/nas/CodexData/agy-math/counterex-fin/grid14/pt14");
    }
}
