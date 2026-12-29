# Clique-matching joins `K_r ∨ (t · K_2)`: small-core classifications and mod-24 2-adic obstruction

Liuning Peng (Magicalliuning), with Antigravity/Gemini assistance. Research increment 52, 30 December 2026 (UTC+8).

This extends [MatchingJoin.lean](MatchingJoin.lean) on the non-split clique-matching join family `K_r ∨ (t · K_2)` with complete exact classifications for `r = 1, 2, 3` (including all friendship / windmill graphs) and a mod-4 Potts congruence lifting the 2-adic exclusion from `6/12` (50%) to **17/24 (70.83%) residue classes unconditionally** and **37/48 (77.08%) of all `(r % 24, t % 2)` pairs** in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). **The full unbounded-order conjecture remains open.**

## What is proved

One new Lean 4.33.1 module ([MatchingJoinMod24.lean](MatchingJoinMod24.lean)), building on [MatchingJoin.lean](MatchingJoin.lean), proves 12 public theorems:

1. **Exact small-core classifications (`r = 1, 2, 3`)** (`friendship_connectingCount`, `friendship_half_iff`, `k2_matching_connectingCount`, `k2_matching_half_iff`, `k3_matching_connectingCount`, `k3_matching_half_iff`):
   - Friendship / windmill graphs `K_1 ∨ (t · K_2)`: `C = 4^t`, half-connected iff `t = 1` (`K_3`).
   - `K_2 ∨ (t · K_2)`: `C = 2 · 24^t − 10^t`, half-connected iff `t = 0` (`K_2`).
   - `K_3 ∨ (t · K_2)`: `C = 8 · 112^t − 6 · 34^t + 2 · 18^t`, half-connected iff `t = 0` (`K_3`).
2. **8-state Pascal recurrence & exact mod-4 Potts congruences** (`pascalMod8_rec`, `matching_mod4_congr_even`, `matching_mod4_congr_odd`):
   - Proves that every non-`A` shape term is divisible by `2 ^ (t + minVal r + 2)` for all `r ≥ 3, t ≥ r` (handling the `Odd r`, `lam.card % 4 = 2` single-multiplicity excess cleanly), and establishes exact congruences modulo `2 ^ (t + minVal r + 2)` (even `r`) and scaled-by-`2` modulo `2 ^ (t + minVal r + 3)` (odd `r`) in terms of the 8-residue Pascal sums `S_j(r) = ∑_{n ≡ j (mod 8)} C(n, r − n)`.
   - Proves `S_j(r + 2) = S_{(j+7)%8}(r + 1) + S_{(j+7)%8}(r)` and certifies pure period `96` modulo `8` via an `O(1)` 96-row lookup-table automaton.
3. **Mod-24 2-adic exclusions** (`matching_mod24_not_dvd`, `matching_mod24_pairs_not_half`, `matching_mod24_not_half`):
   - Excludes **37 of 48** `(r % 24, t % 2)` pairs (`r ≥ 4`, all `t : ℕ`) and **17 of 24** residue classes `r % 24` unconditionally for all `t : ℕ` (`r % 24 ∉ {0, 1, 7, 10, 12, 13, 23}`).

## Verification

Author-side clean replay from an empty output directory on `DESKTOP-3AICI8F` (`windows`) with Lean 4.33.1 (`-DautoImplicit=false -DwarningAsError=true`) passed with exit code 0, zero warnings, zero `sorry`, zero `native_decide`, all 12 checked public theorems depending only on `[propext, Classical.choice, Quot.sound]`, and `rfl` definitional compatibility against the OMA statement (`connectingCount`, `IsHalfConnected`); see [round50-verification.txt](round50-verification.txt). No independent review or upstream merge is claimed.
