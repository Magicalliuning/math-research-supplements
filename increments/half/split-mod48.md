# Complete split graphs `K_r ∨ I_k`: mod-48 2-adic valuation obstruction

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 50, 30 December 2026 (UTC+8).

This extends the 2-adic Potts analysis of complete split graphs `K_r ∨ I_k` from mod-24 ([SplitMod24.lean](SplitMod24.lean)) to **43 of 48 residue classes of `r` modulo `48` unconditionally** (newly closing `r ≡ 0 (mod 48)` for all `k : ℕ`) and **186 of 192 = 31/32 (96.875%) of all `(r % 48, k % 4)` pairs** for [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([SplitMod48.lean](SplitMod48.lean)), building on [SplitMod24.lean](SplitMod24.lean), proves:

1. **`even_card_dvd_shapeTerm_mod16` & `connectingCount_mod_ABC`**: for every `r ≥ 5` and `k ≥ r`, every even-block shape and every odd-block shape outside the three families `A = (2^a, 1^{r-2a})`, `B = (3, 2^a, 1^{r-3-2a})`, and `C = (4, 2^a, 1^{r-4-2a})` has `shapeTerm r k lam` divisible by `2 ^ (cost r + 4)`.
2. **`split_mod16_congr`**: exact congruence modulo `2 ^ (cost r + 4)` factoring out `2 ^ cost r * oddFact r` across all three families `A`, `B`, `C` in terms of the odd-index weighted binomial sums `V`, `U`, `S2`, `S3` and even-index sums `E0`, `E1`.
3. **`S2_coupled_rec`, `S3_coupled_rec`, `E0_rec`, `E1_coupled_rec`**: exact fourth-order integer coupled linear recurrences showing that `(V, U, S2, S3) mod 16` has pure period `48` and `(E0, E1) mod 4` has pure period `12`, verified via `O(1)` lookup-table finite state machines.
4. **`split_mod48_not_dvd` & `split_mod48_pairs_not_half`**: for every `r ≥ 5` and `k : ℕ` outside the 6 surviving pairs `(11, 2), (12, 0), (24, 1), (24, 3), (35, 0), (36, 0)` of `(r % 48, k % 4)`, `¬ 2 ^ (cost r + 4) ∣ connectingCount (K_r ∨ I_k)` (when `k ≥ r`) and `¬ IsHalfConnected (K_r ∨ I_k)` (for all `k : ℕ`).
5. **`split_mod48_not_half` & `split_mod48_zero_not_half`**: for all `r ≥ 5` with `r % 48 ∉ {11, 12, 24, 35, 36}` (43 of 48 residue classes) — and in particular for every multiple `r ≡ 0 (mod 48)` — `¬ IsHalfConnected (K_r ∨ I_k)` for every `k : ℕ`.

## Verification

Author-side clean replay from an empty output directory on `DESKTOP-3AICI8F` (`windows`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all checked public theorems depending only on `[propext, Classical.choice, Quot.sound]`, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [round50-verification.txt](round50-verification.txt). No independent review or upstream merge is claimed.
