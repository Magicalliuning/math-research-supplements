# Complete split graphs `K_r ∨ I_k`: mod-24 2-adic valuation obstruction

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 42, 29 December 2026 (UTC+8).

This extends the 2-adic Potts analysis of complete split graphs `K_r ∨ I_k` from `r = 2^s` ([SplitClique.lean](SplitClique.lean)) to **20 of the 24 residue classes of `r` modulo `24`** (plus odd `k` in 2 further classes) for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([SplitMod24.lean](SplitMod24.lean)), building on [SplitClique.lean](SplitClique.lean) and [JoinObstruction.lean](JoinObstruction.lean), proves:

1. **`split_mod8_congr`**: for every `r ≥ 3` and `k ≥ r`, the connected spanning subgraph count satisfies an exact congruence modulo `2 ^ (cost r + 3)` determined solely by the odd-block shape families `A = (2^a, 1^{r-2a})` and `B = (3, 2^a, 1^{r-3-2a})`, reducing `C(K_r ∨ I_k) / 2 ^ cost r (mod 8)` to a linear combination of weighted binomial sums `U(m)`, `V(m)`, and `fibDiag(m)`.
2. **`V_rec`, `U_rec`, `V_mod8_period`, `U_mod8_period`, `oddTerm_mod8_period`**: second-order linear recurrences modulo `8` giving exact period `24` in `r` for the normalized odd-block sum modulo `8`.
3. **`split_mod6_v2`**: for every `r ≥ 4` with `r % 6 ∈ {1, 2, 3, 4}` and every `k ≥ r`, `v_2(C(K_r ∨ I_k)) = cost r` (exact 2-adic valuation).
4. **`k5_count` and `k6_count`**: exact closed-form exponential-sum formulas for `C(K_5 ∨ I_k)` and `C(K_6 ∨ I_k)` for all `k : ℕ`, handling small `k < r` alongside the dense lower-bound exclusion `r ≥ 7, k < r`.
5. **`split_mod24_not_half`**: for **every** `r ≥ 4` with `r % 24 ∉ {0, 11, 12, 23}` (20 of 24 residue classes modulo `24`) and **every** `k : ℕ`, `¬ IsHalfConnected (K_r ∨ I_k)`.
6. **`split_mod24_odd_k_not_half`**: for `r ≥ 4` with `r % 24 ∈ {11, 12}` and every **odd** `k : ℕ`, `¬ IsHalfConnected (K_r ∨ I_k)`.

## Verification

Author-side clean replay of all 16 transitive modules (`Core` through `SplitClique` and `SplitMod24`) from an empty output directory on `k3s-compute` (`VM-203`) with Lean 4.33.1 and `-DwarningAsError=true` passed with exit code 0, zero warnings, zero `sorry`, 50 checked public theorems in `SplitMod24` depending only on `[propext, Classical.choice, Quot.sound]` (`custom_axiom_decls=0`, `bad_axiom_thms=0`), and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [split-mod24-verification.txt](split-mod24-verification.txt). No independent review or upstream merge is claimed.
