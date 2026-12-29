# Universal structural constraints on half-connected graphs

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 34, 29 December 2026 (UTC+8).

This establishes universal connectivity, minimum-degree, small-cut, and low-degree independent-set constraints satisfied by **every** half-connected finite simple graph `2 C(G) = 2^|E(G)|` for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([GeneralStructure.lean](GeneralStructure.lean)), depending only on [Core.lean](Core.lean) and [DegenerateBound.lean](DegenerateBound.lean), proves:

1. **2-connectivity and bridgelessness**:
   - `half_no_cut_vertex`: for every `n ≥ 3` and every half-connected `G : SimpleGraph (Fin n)`, deleting any single vertex leaves a connected graph (`G` is 2-connected).
   - `half_no_bridge`: for every `n ≥ 3` and every half-connected `G`, deleting any single edge leaves a connected graph (`G` is bridgeless).
   - `half_min_deg_ge_two`: for every `n ≥ 3` and every half-connected `G`, every vertex satisfies `2 ≤ G.degree v`.
2. **Nontrivial 2-edge-cuts and degree-2 adjacency**:
   - `half_two_edge_cut_bounds`: if a half-connected graph has a 2-edge-cut separating vertex sets `A` and `Aᶜ` with `|A| ≥ 2` and `|Aᶜ| ≥ 2`, then **both** induced subgraphs `G[A]` and `G[Aᶜ]` have reliability strictly greater than `1/2`, and both sides satisfy `4 ≤ |A|` and `4 ≤ |Aᶜ|`.
   - `half_no_adj_deg2`: for `n ≥ 4`, no two adjacent vertices in a half-connected graph can both have degree `2`.
3. **Sharp low-degree independent-set caps and degree-2 vertex bound**:
   - `half_indep_small_deg_card_le`: any independent set `I` of vertices of degree `≤ d` in a half-connected graph satisfies `(2^d)^|I| ≤ 2 * (2^d − 1)^|I|`.
   - Sharp finite consequences: `half_indep_deg2_card_le` (`|I| ≤ 2`), `half_indep_deg3_card_le` (`|I| ≤ 5`), and `half_indep_deg4_card_le` (`|I| ≤ 10`).
   - `half_at_most_two_deg2`: combining `half_no_adj_deg2` and `half_indep_deg2_card_le`, every half-connected graph on `n ≥ 4` vertices has **at most `2`** vertices of degree `2`.
4. **Strict reliability increase on deleting a degree-2 vertex**:
   - `half_deg2_del_gt_half`: for `n ≥ 4`, deleting any degree-2 vertex from a half-connected graph strictly raises the all-terminal reliability above `1/2` (`2^|E(G − v)| < 2 * connCount (G − v)`).

## Limitations and scope

These are universal necessary conditions valid for every half-connected graph of order `n ≥ 3` (or `n ≥ 4`), matching the observed witnesses at `n = 7..20` (where degree-2 vertices appear singly or non-adjacently and `δ ≥ 2`). They do not rule out unbounded order, nor do they resolve `R1.H2` or `R2.H2`.

## Verification

Author-side clean replay of all 3 transitive modules (`Core`, `DegenerateBound`, `GeneralStructure`) from an empty output directory on `DESKTOP-3AICI8F` (Ubuntu 26.04 WSL) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` across all public target theorems, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [general-structure-verification.txt](general-structure-verification.txt). No independent review or upstream merge is claimed.
