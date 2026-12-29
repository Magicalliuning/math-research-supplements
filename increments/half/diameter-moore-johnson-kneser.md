# Diameter Moore bounds, strongly regular / Johnson / Kneser finiteness, and exact order-7 half-connected witness

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 53, 30 December 2026 (UTC+8).

This establishes finite Moore-bound classifications for regular diameter-`≤ 2` graphs (including all connected strongly regular graphs), fixed-diameter vertex-transitive graphs, all Johnson graphs `J(n, k)` (including triangular / line-of-clique graphs `T(n) = L(K_n)`), and all Kneser graphs `KG(n, k)` (including all odd graphs `O_{k+1}`), together with a pure-kernel proof of existence of a half-connected graph of order `7` (`7` is the exact smallest non-complete half-connected order) in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([DiameterMooreAndJohnsonKneser.lean](DiameterMooreAndJohnsonKneser.lean)), building on [VertexTransitiveDirac.lean](VertexTransitiveDirac.lean) and [EdgeTransitiveAndSmallOrders.lean](EdgeTransitiveAndSmallOrders.lean), proves 21 public theorems:

1. **Diameter-`≤ 2` Moore bounds & regular/SRG finiteness** (`diam_two_order_le_one_add_mul`, `regular_diam_two_moore_bound`, `half_regular_diam_two_deg_le_21`, `half_srg_order_le_442`, `half_diam_two_bounded_ratio_bound`):
   - Every `d`-regular diameter-`≤ 2` graph satisfies `n ≤ d^2 + 1`; combined with Plesník + Karger, **every** half-connected regular diameter-`≤ 2` graph — and in particular **every** connected strongly regular graph `srg(n, d, λ, μ)` (`μ ≥ 1`) — satisfies `d ≤ 21` and `n ≤ 442`.
   - For non-regular diameter-`≤ 2` graphs with bounded degree ratio `Δ ≤ c · δ`, `2 ^ (δ + 1) ≤ (δ + 2) * (1 + c * δ^2)^2`.
2. **General-diameter Moore bound for vertex-transitive graphs** (`ball_card_le_pow`, `half_vertexTransitive_diam_moore_bound`, `half_vertexTransitive_diam_three_bound`):
   - Every vertex-transitive half-connected graph of diameter `≤ D` satisfies `2 ^ (d + 1) ≤ (d + 2) * (d + 1) ^ (2 * D)` (forcing diameter `D = Ω(log n / log log n)` along any infinite vertex-transitive sequence).
   - Every vertex-transitive half-connected graph of diameter `≤ 3` satisfies `d ≤ 35` and `n ≤ 46656`.
3. **Complete finiteness of all Johnson graphs `J(n, k)`** (`johnsonGraph_vertexTransitive`, `johnsonGraph_degree`, `half_johnsonGraph_bound`, `half_triangularGraph_order_le_8`, `half_johnsonGraph_order_le_8`):
   - Every half-connected Johnson graph `J(n, k)` (`2 ≤ k ≤ n − k`) satisfies `k ≤ 3` and `n ≤ 8` (in particular, every half-connected triangular graph `T(n) = L(K_n) = J(n, 2)` satisfies `n ≤ 8`), leaving at most 7 candidate Johnson graphs in total.
4. **Complete finiteness of all Kneser graphs `KG(n, k)`** (`kneserGraph_vertexTransitive`, `kneserGraph_degree`, `half_kneserGraph_sandwich`, `half_oddGraph_le_4`, `half_kneserGraph_k2_le_7`, `half_kneserGraph_finite`):
   - Pinched from **both** sides of the vertex-transitive degree sandwich: odd graphs `O_{k+1} = KG(2k + 1, k)` are excluded for `k ≥ 5` by the **lower** bound (`half_oddGraph_le_4`), while `n ≥ 2k + 2` is excluded by the **upper** bound (`half_kneserGraph_k2_le_7`: `n ≤ 7` for `k = 2`), yielding **`k ≤ 5` and `n ≤ 12`** for every half-connected Kneser graph (`2 ≤ k`, `2k + 1 ≤ n`).
5. **Exact order-7 half-connected witness** (`half7Graph_isHalfConnected`, `exists_half_order_seven`):
   - Constructs `half7Graph : SimpleGraph (Fin 7)` (`13` edges, degree sequence `(4, 4, 3, 4, 4, 4, 3)`, stellated triangular prism = complement of `Θ(2, 3, 3)`) and verifies `2 * connectingCount half7Graph = 2 ^ 13` (`C = 4096 = 2^12`) in the Lean kernel via `connCount_eq_dpConnCount` and an explicit 128-entry DP table certificate (no `native_decide`), proving together with `no_half_order_four`/`five`/`six` that `7` is the exact smallest non-complete half-connected graph order.

## Verification

Author-side clean replay from an empty output directory on `DESKTOP-3AICI8F` (`windows`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 21 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]`, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [round50-verification.txt](round50-verification.txt). No independent review or upstream merge is claimed.
