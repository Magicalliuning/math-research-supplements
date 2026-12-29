# One step past twice the group size

Liuning Peng, with OpenAI Codex, 29 December 2026.

[**Savings.Odd.one_more**](BeyondTwice.lean) proves the exact block assertion for **n≥127 and K≤c≤2n+1**, without restrictions on m beyond positivity. For all n≥2 the previous [c≤2n theorem](twice.md) continues to apply.

The result is an independent formalization within the range of @Alex-Bouchet's [parent-board argument](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), especially notes 3264765 and 3265117. The formal argument here uses a different pair of price functions for c=2n+1, uniform in the stated range. The cutoff 127 is sufficient for these estimates. It is not an assertion about failure at smaller n.

## Argument

Write s=n+1. As in the earlier length repair, store a nonunit v by its positive index p=v−1. Minimize the total shortfall of the row index sums below s. A deficient row with at least two ones can split any donor value that could be removed while leaving the donor with index sum at least s. Thus no such deletion is possible in a minimum containing that row.

The raw price 4p+2 has average row charge at least 6s−2. Both prices in [OddPrice.lean](OddPrice.lean) replace the price at p≥s by 6s−2 and add 8 for s/3≤p≤5s/12. Below s the first price subtracts 4 at floor(s/2). The second replaces prices at and above floor(s/2), up to s−1, by min(3s−1,6p−2). Each price dominates the raw price on prefix sums. A deficient row is strictly below the required average for both prices.

[OddDonors.lean](OddDonors.lean) and [OddTriple.lean](OddTriple.lean) force an expensive pair and an expensive triple. Recombine the pair and two of the three indices. The remaining index can be exchanged into the deficient row, contradicting minimality. See [OddTrade.lean](OddTrade.lean).

If a deficient row has fewer than two ones, it must contain exactly one 1 and n twos. The case of at most m values above two was [settled separately](inventory.md). Otherwise some other row has at least two values above two. Use its two selected indices p≤q, with p≥2. If space permits, replace p by p twos and move the index p into the exceptional row in exchange. Otherwise use floor((p+1)/2) twos. The second alternative lowers total loss. The first yields another optimum with a deficient row containing at least two ones. [OneUnit.lean](OneUnit.lean) checks the inventory and both capacity calculations.

The proof uses no numerical certificate. Preliminary linear-program feasibility checks were used to screen potential inequalities only. All final inequalities hold by symbolic Lean proofs.

## Verification

Use Lean 4.33.1 with Mathlib, in a clean directory with these sources. [Source hashes and axiom audit](beyond-verification.txt).

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Slots Route Response Demands Virtual Closure Positions Fixed Fill Positive Padding Length OddCore Layers Scan CombineLayers ChenStep Splice Fit Prescribed Threshold High SingleTail Inventory Savings Charge Donors Trade NoLoss Lift Twice SplitRange OddPrice OddBounds OddDonors OddTriple OddTrade OneUnit BeyondTwice BeyondCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```

This result leaves general c>2n+1 and the unverified smaller sizes at c=2n+1 open in this approach.
