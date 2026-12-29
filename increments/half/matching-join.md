# Clique-matching joins `K_r ∨ (t · K_2)`: exact Potts formula and 2-adic exclusion

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 43, 29 December 2026 (UTC+8).

This establishes an exact Potts partition-sum formula and a 2-adic valuation obstruction for the two-parameter non-split clique-matching join family `K_r ∨ (t · K_2)` (connecting a clique `K_r` completely to `t` disjoint edges) in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([MatchingJoin.lean](MatchingJoin.lean)), building on [SplitClique.lean](SplitClique.lean) and [SplitMod24.lean](SplitMod24.lean), proves:

1. **`joinMatching_edge_card`** and **`joinMatching_formula`**: exact edge count `|E(G ∨ (t · K_2))| = |E(G)| + t * (2n + 1)` and exact Potts partition-sum formula for every host graph `G : SimpleGraph (Fin n)` (`n ≥ 1`):
   `C(G ∨ (t · K_2)) = ∑_p (-1)^{|p|-1} (|p|-1)! * 2^{internal(G, p)} * (weight(p)^2 + weight2(p))^t`.
2. **`matching_mod12_v2`**: for every `r ≥ 3`, `t ≥ r`, and `r % 12 ∈ {2, 4, 5, 6, 8, 9}` (half of all residue classes modulo `12`), the exact 2-adic valuation of `C(K_r ∨ (t · K_2))` is `t + minVal r`, where `minVal r = cost r - 1` for even `r` and `minVal r = cost r` for odd `r`.
3. **`matching_conn_gt_half`**: for every `r ≥ 7` and `t < r`, `K_r ∨ (t · K_2)` has reliability strictly above `1/2` and is not half-connected.
4. **`matching_mod12_not_half`**: combining `matching_mod12_v2`, `matching_conn_gt_half`, and exact closed-form exponential-sum counts for `r = 4, 5, 6`, for **every** `r ≥ 4` with `r % 12 ∈ {2, 4, 5, 6, 8, 9}` and **every** `t : ℕ`, `¬ IsHalfConnected (K_r ∨ (t · K_2))`.

## Verification

Author-side clean replay of all 16 transitive modules (`Core` through `SplitMod24` and `MatchingJoin`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, 27 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [matching-join-verification.txt](matching-join-verification.txt). No independent review or upstream merge is claimed.
