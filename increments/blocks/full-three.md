# Equal-size integer blocks for all `2K ≤ n` and `c ≤ 3n`

Liuning Peng with Antigravity, 29 December 2026.

[Savings.FullThree.bounded](FullThreeRange.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) for all integers `n ≥ 2`, `K ≥ 1`, `m ≥ 1`, `c ≥ K` satisfying **`2K ≤ n` and `c ≤ 3n`**, with the exact original `m` blocks, block size `n`, block sum `c`, and nonincreasing count vector `y_0 ≥ ⋯ ≥ y_K ≥ 0`. The unrestricted problem (`c > 3n` or `2K > n` above `2n + floor(n/19)`) remains open here.

This removes the `c + 4 ≤ 3n` boundary condition of [wide.md](wide.md), closing the entire `[0, 3n]` interval under `2K ≤ n`. Together with [shift.md](shift.md), every admissible instance satisfies Denewade 2.27 whenever either `c ≤ 2n + floor(n/19)` (any `K`) or `2K ≤ n` and `c ≤ 3n`. In particular, combining `2c ≤ Kn` ([Savings.Support.reflect](SupportRange.lean)) with `c ≤ 3n` settles **all `K = 5` instances with `n ≥ 10`** and **all `K = 6` instances with `n ≥ 12`** (including the exact boundary `c = 3n`), for arbitrary `m ≥ 1`.

## How the last four values `c ∈ {3n−3, 3n−2, 3n−1, 3n}` are closed

Write `c = 2n + b` with `1 ≤ b ≤ n`, `s = n + b = c − n`, `c + b = 2s`, and `k = K − 1`. For `c + 4 ≤ 3n`, `above_twice` delegates directly to `Savings.Wide.repair`. For `c + 3 ≥ 3n`, `reflect` (`2c ≤ Kn`) and `2K ≤ n` force `k ≥ 5` (`K ≥ 6`) and `n ≥ 12`. We minimize `excess c s P = ∑ (X.sum − s − units c X)_+` over `Worst` pools (`WorstRaw` in [FullThreeRepair.lean](FullThreeRepair.lean)):

* **`exchange_donor_tie` and `rigid_full`**: At `c = 3n`, the lone case `(p = 2, n₁ = 1, u = 1, t ≥ 1, R.sum = s − 2)` fails `exchange_tie`, because trading `{1}` for `{2}` leaves `D'` at `s − 1` with `units c D' = t + 1 ≥ 2 > u`. Allowing cost-preserving swaps where `D'` becomes bad with strictly more units closes `rigid_full`, `three_full`, `unit_needs_two_full`, and `source_full` for all `2b ≤ s`.
* **`exchange_tight_full` and `kill_caseC`**: `ConditionalRepair.tight_of_ready` assumes `c + 1 < 3n` (`c ≤ 3n − 2`). For `c ∈ {3n − 1, 3n}`, `exchange_tight_full` recovers `Tight s A` whenever `3 ≤ units c B` or `1 ≤ B.count 1` (using `pairBag` trades and a greedy small-subbag induction for large `u`). In the sole remaining case (`units c B = 2` and `B.count 1 = 0`), `B.sum = s − 1` and `B.count 2 ≥ n − 3`. Either `1 ∈ A` (move `1` from `A` to `B`), `A.count 2 ≥ k/2 + 2` (reuse `kill_family1`), or `A` contains `q ≥ 3` and swapping `t = (q + 1)/3` copies of `2` from `B` with `q` from `A` strictly lowers `cost` (for `q ≥ 7`, the count bound forces `6δ ≥ n + 6 ≥ 6(q − 2t)`).
* **`raw_cap_cases`**: By a concave quadratic bound `(a − 3)(n − 4 − 2a) ≥ 0` on `3 ≤ a ≤ (n − 4)/2`, every tight over-average row `A` (`charge raw A > 6s − 2b`, equivalently `A.sum > s + units c A`) falls into one of three shapes:
  1. `a = 2, δ = 1, u = 0` (`A.card = n − 1, A.sum = s + 1, A.count 2 ≥ n − 4`),
  2. `c = 3n − 3, n = 2k + 2, k ≥ 5, A = 5 × {k}`,
  3. `c = 3n, n = 13, k = 5, A = 6 × {5}`.
* **`kill_family1`**: Uses `y₂ ≥ y₃` (`P.sum.count 2 ≤ P.sum.count 1`) for any over-average `A` with `A.count 1 = 0` and `A.count 2 ≥ k/2 + 2`. If `B.count 1 ≥ 1`, swap `1 ↔ 2`. If some `D` has `D.count 1 ≥ 2`, apply the weight-neutral 3-row swap `(A: −2 + 1, B: +1, D: −1 − 1 + 2)`. Otherwise find `D` with `D.count 1 = 1, D.count 2 = 0`: `D.sum > s` moves `1` to `B`; `D.sum < s` swaps `1 ↔ 2` with `A`; `D.sum = s` picks `q ∈ D \ {1}` (`q ≥ 3`) and swaps `q` with `r` copies of `2` (`r = q/2` if even, `q/2 + 1` if odd), preserving `cost` while strictly reducing `excess c s P`.
* **`small_swap_bag` and `kill_family23`**: For `5 × {k}` and `6 × {5}`, uses `y₂ ≥ y_{k+1}` to obtain either a direct subbag trade `T ≤ B` (`1 ≤ T.sum ≤ k − 1, k + 1 − u ≤ weight T ≤ 2k − 1`) with `{k}` in `A`, or (when `B` consists only of `k`s) moves `1` from a row `D` with `D.count 1 > D.count k` into `B` and swaps `T ≤ D \ {1}` with `{k}` in `A`.

## Verification

A clean author replay from scratch with Lean 4.33.1 and Mathlib produced [53 source hashes and 14 axiom checks](full-three-verification.txt) (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero warnings). All arguments use pure integer arithmetic with no finite enumeration or external certificates.

From this directory with the matching Mathlib on the Lean path, run in a fresh copy:

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Savings Charge Donors ShiftPrice ShiftBounds ShiftSecond SplitThree ShiftSwap SplitRange ConditionalRepair Trade Layers Scan Fill Padding OddCore CombineLayers ShiftTrade ShiftRich OddPrice OddBounds OddDonors OddTriple OddTrade OneUnit ShiftMaxBad ShiftSupply ShiftThreeWay NoLoss Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice ShiftRange SupportCost SupportRepair SupportRange WideRepair FullThreeRepair FullThreeRange FullThreeCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```