# Equal-sum integer blocks for n ≥ 2K−1

Liuning Peng with OpenAI Codex, 30 December 2026.

[Reserves.wide](ReserveRange.lean) proves [Denewade 2.27](https://zenodo.org/records/24852671) with the sole extra condition 2K ≤ n+1. The number m of blocks is arbitrary. The integer multiplicities, block size n, sum c and support all have their original meanings. The result covers every admissible c in this range. The unrestricted conjecture remains open here.

A more precise sufficient inequality, [Reserves.scaled](ReserveRange.lean), is

    (K−2)(m−1) + (K+1)m ≤ nm.

Subtraction is natural. The proof combines two sufficient tests whose union contains this range.

## Many zeros

If y₀ ≥ (K−2)(m−1), group the positive entries first and then balance the lengths by exchanging equal-sum subbags. See [the exchange proof and its sources](trades.md) and [the exact padding argument](ZeroRoom.lean). This part only needs the positive multiplicities to be nonincreasing. The positive grouping follows the layer construction of @Alex-Bouchet, [board note 3261366](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), and uses our [Lean proof of the prescribed-sums theorem](PrescribedSums.md).

## Complete batches and remainders

The second sufficient test is floor(y₀/m)+K+2 ≤ n. This extends the pair idea of @Alex-Bouchet in [R2](https://github.com/lefttosolve2/open-math-agents/pull/387853). It uses two different pair distances and a separate bound for the spread of the remainders.

1. Write each multiplicity as yᵥ=m qᵥ+rᵥ with 0≤rᵥ<m. There are t m leftover items, where t=n−Σqᵥ. Sort them in batches of m. If a batch has endpoints a<b, every entry strictly between a and b is in that batch. The K+2−(b−a) labels outside this open interval each occur fewer than m times. Hence b−a≤K+2−t. Distribute successive batches in opposite order to current sums. The resulting row sums have spread at most K+2−t. See [ReserveChunks.lean](ReserveChunks.lean) and [ReserveRemainder.lean](ReserveRemainder.lean).
2. [ReservePair.lean](ReservePair.lean) shows that m copies apiece of x and x+d can reduce a spread s+d to s whenever 1≤d≤s. Assign two items per row. In a minimum of the sum of squared final loads, a transfer between two rows that can exchange a larger for a smaller item cannot improve that objective. If an extreme row cannot exchange, the count of m larger items forces another row with the opposite extreme allocation. The original spread bound then gives the same conclusion.
3. Decompose q into intervals 0 through j. A group of four consecutive labels contributes two pairs of distance two. Start with a pair of distance one, handling the first few labels separately. [ReserveLayers.lean](ReserveLayers.lean) proves that the whole stock can reduce spread Σqᵥ−q₀ to at most one. Every batch is used, including unpaired labels.
4. The second test says precisely that K+2−t ≤ Σqᵥ−q₀ whenever K+2≥t. The final sums have spread at most one and integer mean c, so they are all c. The multiset identity and the count n hold through every step.

If the first test fails and the displayed scaled inequality holds, then (floor(y₀/m)+K+1)m < nm. This gives the second test. Both tests are sufficient. Neither is required by the original conjecture.

## Verification

Author-side replay under Lean 4.33.1 with Mathlib. See [the audit](reserves-verification.txt). In a fresh copy with matching Mathlib, run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in IrreducibleTrade BalanceLengths Slots Route Response Demands Virtual Closure Positions Fixed Splice Positive Layers Fit Scan Fill Padding OddCore CombineLayers ChenStep Length Prescribed ZeroRoom PairReserves ReserveRange ReserveCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
