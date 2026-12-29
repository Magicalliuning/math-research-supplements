# Chromatic parity obstructions for joins and global order bounds for degenerate graphs

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 33, 29 December 2026 (UTC+8).

This continues the structural analysis of exact half-connectedness `2 C(G) = 2^|E(G)|` for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

Two new Lean 4.33.1 modules establish unified chromatic parity obstructions for graph joins and explicit global order upper bounds for bounded-degeneracy and sparse colorable graphs:

### 1. Unified power-of-two chromatic parity and general joins ([ChromaticJoin.lean](ChromaticJoin.lean))

Extending [FirstBit.lean](FirstBit.lean) and [JoinObstruction.lean](JoinObstruction.lean):

- `atLeast_edges_ge_choose`: every finite simple graph `G` with `AtLeast G a` (no proper `(a − 1)`-coloring) has at least `a.choose 2` edges.
- `graphJoin_atLeast` and `properCount_join_general`: for arbitrary finite simple graphs `H₁, H₂` with `AtLeast H₁ a₁` and `AtLeast H₂ a₂`, their graph join `graphJoin H₁ H₂` satisfies `AtLeast (graphJoin H₁ H₂) (a₁ + a₂)` and `properCount (graphJoin H₁ H₂) (a₁ + a₂) = properCount H₁ a₁ * properCount H₂ a₂`.
- `odd_pow2_chromatic_not_half`: for every `s ≥ 2` and every finite simple graph `G` with `AtLeast G (2^s)` and `Odd (properCount G (2^s))`, `¬IsHalfConnected G` (discharging the edge-count threshold automatically via `atLeast_edges_ge_choose`).
- Corollaries:
  - `unique_pow2_colorable_not_half`: every uniquely `(2^s)`-colorable graph (`s ≥ 2`, i.e. `properCount G (2^s) = 1`) is not half-connected.
  - `odd_join_pair_not_half`: whenever `a₁ + a₂ = 2^s` (`s ≥ 2`), `AtLeast Hᵢ aᵢ`, and `Odd (properCount Hᵢ aᵢ)`, `¬IsHalfConnected (graphJoin H₁ H₂)`.
  - `complete_multipartite_pow2_not_half`: every complete `(2^s)`-partite graph (`s ≥ 2`) with nonempty parts is not half-connected.
  - `complete_join_oddCycle_not_half` and `complete_join_two_oddCycles_not_half`: `K_{2^s − 3} ∨ C_{2t+1}` and `K_{2^s − 6} ∨ C_{2t+1} ∨ C_{2u+1}` (`s ≥ 3`, `t, u ≥ 1`) are never half-connected.

### 2. Explicit global order upper bounds for sparse colorable and `d`-degenerate graphs ([DegenerateBound.lean](DegenerateBound.lean))

- `half_connected_two_le_order`: every half-connected graph has order `n ≥ 2`.
- `degenerate_edge_bound` and `degenerate_colorable`: every `d`-degenerate graph satisfies `|E(G)| ≤ d * n` and admits a proper `(d + 1)`-coloring.
- `indep_isolated_bound` and `indep_card_lt_pow2`: for `2 ≤ n`, any independent set `I` of vertices of degree `≤ k` satisfies `connectingCount G * (2^k)^|I| ≤ 2^|E(G)| * (2^k − 1)^|I|`, forcing `|I| < 2^k` in any half-connected graph.
- `sparse_colorable_order_bound`: if `|E(G)| ≤ c * n`, `G` has a proper `q`-coloring, and `IsHalfConnected G`, then `n < q * (2 * c + 1) * 2^(2 * c)`.
- `degenerate_order_bound`: if `IsDegenerate G d` and `IsHalfConnected G`, then `n < (d + 1) * (2 * d + 1) * 2^(2 * d)`.
- `max_degree_order_bound`: if `∀ v, G.degree v ≤ Δ` and `IsHalfConnected G`, then `n < (Δ + 1) * 2^Δ`.
- Explicit corollaries:
  - `two_degenerate_order_bound`: every 2-degenerate half-connected graph (including outerplanar and series-parallel graphs) has `n < 240`.
  - `five_degenerate_order_bound`: every 5-degenerate half-connected graph has `n < 67584`.
  - `planar_bound_order_bound`: every 5-degenerate half-connected graph with `|E(G)| ≤ 3n` (covering all planar graphs without invoking the Four Color Theorem) has `n < 2688`.

## Limitations and scope

These results exclude all graphs of bounded degeneracy, bounded maximum degree, or bounded-density bounded-chromatic classes above explicit order thresholds, as well as every graph with `AtLeast G (2^s)` (`s ≥ 2`) and odd `properCount G (2^s)`. They do not bound arbitrary graphs whose degeneracy and average degree grow with `n`, nor do they resolve the general unbounded-order question.

## Verification

Author-side clean replay of all 15 transitive modules from an empty output directory on `DESKTOP-3AICI8F` (Ubuntu 26.04 WSL) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` across all 28 public target theorems, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [chromatic-degenerate-verification.txt](chromatic-degenerate-verification.txt). No independent review or upstream merge is claimed.
