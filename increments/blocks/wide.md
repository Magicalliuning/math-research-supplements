# Equal-size integer blocks for all `2K ≤ n` and `c + 4 ≤ 3n`

Liuning Peng with Antigravity, 29 December 2026.

[Savings.Wide.bounded](WideRange.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) for all integers `n ≥ 2`, `K ≥ 1`, `m ≥ 1`, `c ≥ K` satisfying `2K ≤ n` and `c + 4 ≤ 3n`, with the exact original `m` blocks, block size `n`, block sum `c`, and nonincreasing count vector `y_0 ≥ ⋯ ≥ y_K ≥ 0`. The unrestricted problem remains open here.

This removes the `c + K ≤ 3n + 1` condition of [support.md](support.md) and extends the bounded-support range nearly all the way to `c = 3n` (e.g., at `n = 1000, K = 500`, from `c ≤ 2501` to `c ≤ 2996`; at `n = 100, K = 50`, from `c ≤ 251` to `c ≤ 296`). Together with [shift.md](shift.md), every admissible instance satisfies Denewade 2.27 whenever either `c ≤ 2n + floor(n/19)` (any `K`) or `2K ≤ n` and `c + 4 ≤ 3n`.

## Key idea: mixed `{1, 2}` trades

In the shifted positive representation (`i = v - 1` for `v ≥ 2`, `c = 2n + b`, `s = n + b`, `c + b = 2s`), a long row `B` with `B.sum < s` and `u = units c B ≤ 1` satisfies:

* `B.count 1 ≥ 2*B.card - B.sum = 2*weight B - 3*B.sum ≥ s - 2b + 3 - 2u ≥ 5`,
* `2*B.count 1 + B.count 2 ≥ 3*B.card - B.sum = 3*weight B - 4*B.sum ≥ 2s - 3b + 4 - 3u ≥ 2k + 7`.

Instead of trading only copies of `1` (which fails once `p > 3n - c`), [WideRepair.lean](WideRepair.lean) extracts submultisets `pairBag a d` of `a` copies of `1` and `d` copies of `2` from `B`:

* `exchange_strict` handles any trade with `T.sum < p`, `p + 1 ≤ weight T + units c B`, `weight T ≤ p + 1 + units c D`, and `s ≤ R.sum + T.sum`.
* `exchange_tie` handles any trade with `T.sum = p`, `p + 2 ≤ weight T`, and `weight T ≤ p + 1 + units c D`, preserving total loss while strictly increasing `units c B'`.
* `rigid_wide` splits into three cases (`t + 1 ≥ p`, `w ≤ 2*n1`, and `2*n1 < w` with `t + 1 < p`) to prove `units c B = 0 ∧ units c D = 0 ∧ p % 2 = 0 ∧ s ≤ R.sum + p/2 ∧ (p = 2 ∨ B.count 2 = 0)`. In particular, when `B.count 2 ≥ 1` and `p ≥ 4`, a mixed trade with `d = 1` kills even the rigid parity case directly.
* `three_wide` only needs `p/2 + 1 ≤ B.count 1`, which holds immediately from `p = 2` (since `B.count 1 ≥ 5`) or `B.count 2 = 0` (since `2*B.count 1 ≥ 2*p + 7`).
* `unit_needs_two_wide` uses `p ≤ q` for all `q ∈ R` (via `card_cost`) to obtain `b ≤ surplus R` for `p = 2` and `p ≥ 3` whenever `2b + 4 ≤ s` and `2k + 2 + b ≤ s`.
* `raw_cap_wide` extends `Savings.Support.raw_cap` to the even boundary `s = 2b + 4` (`c + 4 = 3n`) by separating `a ∈ {2, 3}` and `R.card ∈ {4, 5}`.

## Verification

A clean author replay from scratch with Lean 4.33.1 and Mathlib produced [50 source hashes and 9 axiom checks](wide-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero warnings). All intermediate checks use pure integer arithmetic with no finite enumeration or external certificates.

From this directory with the matching Mathlib on the Lean path, run in a fresh copy:

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Savings Charge Donors ShiftPrice ShiftBounds ShiftSecond SplitThree ShiftSwap SplitRange ConditionalRepair Trade Layers Scan Fill Padding OddCore CombineLayers ShiftTrade ShiftRich OddPrice OddBounds OddDonors OddTriple OddTrade OneUnit ShiftMaxBad ShiftSupply ShiftThreeWay NoLoss Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice ShiftRange SupportCost WideRepair WideRange WideCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```
