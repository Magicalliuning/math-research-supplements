# Universal minimum-degree upper bound for half-connected graphs

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 37, 29 December 2026 (UTC+8).

This establishes a universal minimum-degree upper bound satisfied by **every** half-connected finite simple graph `2 C(G) = 2^|E(G)|` for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([MinDegreeBound.lean](MinDegreeBound.lean)), depending only on [Core.lean](Core.lean), [DegenerateBound.lean](DegenerateBound.lean), and [GeneralStructure.lean](GeneralStructure.lean), proves:

1. **`min_deg_rel_ge_five_eighths`**: for every `n ≥ 1` and every `G : SimpleGraph (Fin n)` with `∀ v : Fin n, n + 4 ≤ 2 * G.degree v` (equivalently `δ(G) ≥ (n + 4) / 2`), the all-terminal reliability satisfies
   `5 * 2^|E(G)| ≤ 8 * connectingCount G` (i.e. `rel(G) ≥ 5/8`).
   The proof decomposes every disconnected spanning subgraph across its minimum-cardinality connected component `A` (`1 ≤ |A| ≤ n / 2`) and bounds the three cut regimes `|A| = 1` (`≤ 3/16`), `|A| = 2` (`≤ 1/16`), and `3 ≤ |A| ≤ n / 2` (`≤ 1/8` via the quadratic minimum `2 * |A| * (d + 1 - |A|) ≥ 3n` from `(|A| - 3)(n - 2|A|) ≥ 0`).
2. **`min_deg_gt_half`**: every graph `G` with `n ≥ 1` and `∀ v, n + 4 ≤ 2 * G.degree v` satisfies `2^|E(G)| < 2 * connectingCount G` and `¬IsHalfConnected G`.
3. **`half_min_deg_lt`**: every half-connected graph `G : SimpleGraph (Fin n)` has at least one vertex `v` with `2 * G.degree v < n + 4` (i.e. `δ(G) ≤ (n + 3) / 2`).

Combined with the unconditional average-degree order bound (which forces average degree to grow at least logarithmically in `n`), this sandwiches every large half-connected graph between `δ(G) < n/2 + 2` and `2|E|/n = Ω(log n)`.

## Verification

Author-side clean replay of all 4 transitive modules (`Core`, `DegenerateBound`, `GeneralStructure`, `MinDegreeBound`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [min-degree-verification.txt](min-degree-verification.txt). No independent review or upstream merge is claimed.