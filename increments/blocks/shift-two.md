# Equal-size integer blocks for `2K ≤ n`, `c ≤ 4n`, `K ≤ 11` (and all `K ≤ 8, 2K ≤ n`)

Liuning Peng with Antigravity, 29 December 2026.

[ShiftTwo.above_three_K_le_11](ShiftTwoExact.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) for all integers `n ≥ 2`, `1 ≤ K ≤ 11`, `m ≥ 1`, `K ≤ c` satisfying **`2K ≤ n` and `3n < c ≤ 4n`**, keeping the exact original `m` blocks, block size `n`, block sum `c`, and nonincreasing count vector `y_0 ≥ ⋯ ≥ y_K ≥ 0` with `∑ y_v = nm` and `∑ v y_v = cm`.

Combined with [FullThreeRange.lean](FullThreeRange.lean) (`2K ≤ n` and `c ≤ 3n`), [ShiftTwo.bounded_K_le_11](ShiftTwoRange.lean) closes the entire `[0, 4n]` band for all `2K ≤ n, K ≤ 11`, and [ShiftTwo.support_le_eight](ShiftTwoRange.lean) uses reflection (`2c ≤ Kn`) to settle **all `K ≤ 8` instances with `2K ≤ n`** unconditionally for all `c ≥ K` and `m ≥ 1` (in particular, all **`K = 7, n ≥ 14`** and **`K = 8, n ≥ 16`** instances). The unrestricted problem (`K ≥ 12` above `3n`, `c > 4n` for `K ≥ 9`, or `2K > n` above `2n + floor(n/19)` with `m ≥ 4`) remains open here.

## Architecture of the `Shift-by-2` proof

Write `K = k + 2`, `c = 3n + b` (`1 ≤ b ≤ n`), and `s = c − 2n = n + b`. Filter out `{0, 1, 2}` and shift each remaining entry `v ≥ 3` to `i = v − 2 ∈ {1, …, k}`, forming `bandP 2 k y`.

1. **Parametric `Shift-by-p` foundation (`ShiftTwoCore.lean`)**: Establishes exact shifted moment identities (`momentsP`), average raw charge (`raw_avg_p`), tight-row upper bounds (`raw_cap_p`, `raw_cap_p_units`), and existence of a non-tight over-average row (`exists_nontight_p`).
2. **Exact `{0, 1, 2}` completion (`ShiftTwoFill.lean`)**: Bridges any legal `Shift-by-2` pool `P` (`∀ B ∈ P, weightP 2 B ≤ c ∧ s ≤ B.sum`) satisfying the parity budget `(P.map (deltaP s · % 2)).sum ≤ y_1` and the zero-budget `(P.map (weightP 1 · − (c − n))).sum ≤ y_0` (proved equivalent via `budget_zero_iff_two` to the `y_2` two-budget) to the `Fill.finish` tag criterion (`fill_two_tags`, `fill_two`).
3. **Unconditional length repair (`ShiftTwoRepair.lean`)**: Minimizing `excessP s P = ∑ (s − B.sum)_+` over legal `p = 2` pools starting from `PositiveBlocks.positive_all` (`initialP`), proves **`ShiftTwo.repair_length_two`** for **all `K`** with `2K ≤ n` and `3n < c ≤ 4n` (no `K ≤ 11` cap): every minimizer has `s ≤ B.sum` for all `B ∈ P`. Phase 1 eliminates bad rows containing `1` via direct drops, `pairBag` exchanges, and 3-row donor trades (`no_over_avg_uB_le2`, `no_A_D_q3`); Phase 2 eliminates all remaining `1`-free bad rows (`u_B ≥ 3`).
4. **Unconditional zero-budget repair (`ShiftTwoBudget.lean`)**: Minimizing `totalExc1 c n P = ∑ (weightP 1 B − (c − n))_+` over `GoodTwo c s` pools (`LegalP 2 c B ∧ s ≤ B.sum`), uses the exact global balance `totalExc1 + y_2 = totalDef1 + y_0` and `units_deficit_identity` to prove **`ShiftTwo.zero_budget_two`** for **all `K`** with `2K ≤ n` and `3n < c ≤ 4n` (no `K ≤ 11` cap): every `BestExc1` minimizer satisfies `totalExc1 c n P ≤ y_0`.
5. **Parity closure for `K ≤ 11` (`ShiftTwoBudget.lean`, `ShiftTwoExact.lean`)**: Monotonicity of `y` with `2K ≤ n` and `3n < c` implies `m ≤ y_1` whenever `K ≤ 11` (`m_le_y1_of_K_le_11`), discharging the parity budget immediately (`parity_trivial_of_m_le_y1`) and completing the exact `m`-block partition via `fill_two`.

## Verification

A clean isolated author replay from scratch with Lean `4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib using `-DwarningAsError=true` produced [60 source hashes and 13 axiom checks](shift-two-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero custom axioms, zero warnings). All proofs use pure integer arithmetic with no finite enumeration or external certificates.

In a fresh directory containing the 60 source files with matching Mathlib on `LEAN_PATH`, run:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Savings Charge Donors ShiftPrice ShiftBounds ShiftSecond SplitThree ShiftSwap SplitRange ConditionalRepair Trade Layers Scan Fill Padding OddCore CombineLayers ShiftTrade ShiftRich OddPrice OddBounds OddDonors OddTriple OddTrade OneUnit ShiftMaxBad ShiftSupply ShiftThreeWay NoLoss Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice ShiftRange SupportCost WideRepair FullThreeRepair SupportRepair SupportRange FullThreeRange ShiftTwoCore ShiftTwoRepair ShiftTwoFill ShiftTwoBudget ShiftTwoExact ShiftTwoRange; do
  lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -j1 -DwarningAsError=true ShiftTwoRangeCheck.lean
lean -j1 -DwarningAsError=true ShiftTwoExactCheck.lean
```
