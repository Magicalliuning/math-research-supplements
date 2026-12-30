#include <bits/stdc++.h>
using namespace std;

// Known exact a(k) for k=1..13
const int KNOWN_A[14] = {0, 1, 3, 7, 12, 17, 24, 32, 41, 51, 61, 73, 85, 98};

struct Subgrid {
    vector<int> cells;
    int cap; // max points allowed (a(k))
    int k, stride, x0, y0;
};

int main() {
    int n = 14;
    int V = n * n;
    vector<Subgrid> subs;
    for (int k = 2; k <= 13; ++k) {
        for (int s = 1; (k - 1) * s < n; ++s) {
            int max0 = n - 1 - (k - 1) * s;
            for (int x0 = 0; x0 <= max0; ++x0) {
                for (int y0 = 0; y0 <= max0; ++y0) {
                    Subgrid sg;
                    sg.k = k; sg.stride = s; sg.x0 = x0; sg.y0 = y0;
                    sg.cap = KNOWN_A[k];
                    sg.cells.reserve(k * k);
                    for (int dx = 0; dx < k; ++dx)
                        for (int dy = 0; dy < k; ++dy)
                            sg.cells.push_back((y0 + dy * s) * n + (x0 + dx * s));
                    subs.push_back(move(sg));
                }
            }
        }
    }
    cout << "Total strided square subgrids (k=2..13) in 14x14: " << subs.size() << "\n";

    // Primal LP: maximize sum_v x_v s.t. 0 <= x_v <= 1 and sum_{v in S} x_v <= cap(S)
    // Dual LP: minimize sum_v u_v + sum_S y_S * cap(S) s.t. u_v + sum_{S ni v} y_S >= 1, u_v, y_S >= 0
    // Equivalently minimize sum_S y_S * cap(S) + sum_v max(0, 1 - sum_{S ni v} y_S)!
    // That is a CONVEX UNCONSTRAINED minimization in y >= 0!!
    // And ANY y >= 0 immediately gives a RIGOROUS upper bound:
    //   UB(y) = sum_S y_S * cap(S) + sum_v max(0, 1 - load(v))!
    // Optimize UB(y) via coordinate descent + Nesterov / AdaGrad!
    int M = subs.size();
    vector<double> y(M, 0.0);
    vector<double> load(V, 0.0);
    // Also evaluate LP bound restricted to max_k = 2, 4, 7, 10, 13
    for (int max_k : {2, 5, 7, 10, 13}) {
        fill(y.begin(), y.end(), 0.0);
        fill(load.begin(), load.end(), 0.0);
        // Smooth objective: sum y_S cap_S + sum_v softplus(1 - load_v) -> coordinate descent on exact piecewise linear UB!
        // Actually exact coordinate descent / subgradient with decaying step:
        double best_ub = 1e9;
        // Initialize uniform small weights
        vector<double> g2(M, 1e-8);
        for (int iter = 0; iter < 15000; ++iter) {
            double ub = 0.0;
            double grad_v[196];
            for (int v = 0; v < V; ++v) {
                if (load[v] < 1.0) {
                    ub += (1.0 - load[v]);
                    grad_v[v] = -1.0;
                } else {
                    grad_v[v] = 0.0;
                }
            }
            for (int i = 0; i < M; ++i) ub += y[i] * subs[i].cap;
            if (ub < best_ub) best_ub = ub;

            double lr = 0.08 / sqrt(1.0 + iter * 0.01);
            for (int i = 0; i < M; ++i) {
                if (subs[i].k > max_k) continue;
                double g = subs[i].cap;
                for (int v : subs[i].cells) g += grad_v[v];
                if (g < 0 || y[i] > 0) {
                    g2[i] += g * g;
                    double ny = max(0.0, y[i] - lr * g / sqrt(g2[i]));
                    double dy = ny - y[i];
                    if (dy != 0.0) {
                        y[i] = ny;
                        for (int v : subs[i].cells) load[v] += dy;
                    }
                }
            }
        }
        // Final exact check
        double ub = 0.0;
        for (int v = 0; v < V; ++v) ub += max(0.0, 1.0 - load[v]);
        for (int i = 0; i < M; ++i) ub += y[i] * subs[i].cap;
        best_ub = min(best_ub, ub);
        cout << "max_k=" << setw(2) << max_k << ": dual UB on a(14) <= " << fixed << setprecision(5) << best_ub << "\n";
    }
}
