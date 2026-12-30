# Reducing the spread of integer row sums

Liuning Peng with OpenAI Codex, 30 December 2026.

[PairReserves.lean](PairReserves.lean) gives two sufficient conditions for integer blocks of equal size n and equal sum c. All original multiplicities and the number m of blocks are preserved. The pair method builds on @Alex-Bouchet's [reduction R2](https://github.com/lefttosolve2/open-math-agents/pull/387853) of [Denewade 2.27](https://zenodo.org/records/24852671).

## Decreasing inventory

**Reserves.available** applies if floor(y₀/m)+K+2≤n.

Write yᵥ=mqᵥ+rᵥ and set t=n−Σqᵥ. The tm leftover items form t sorted batches of m. If a batch has endpoints a<b, every item strictly between a and b belongs to it. The K+2−(b−a) outside labels each occur fewer than m times. This forces b−a≤K+2−t. Adding the batches one by one in opposite order of the current row sums preserves this spread bound.

A complete batch of m copies apiece of x and x+d can shrink any spread s+d to s when 1≤d≤s. Minimize the sum of squares of the resulting loads over assignments of two items per row. A higher row that received at least one larger item and a lower row that received at least one smaller item cannot differ by more than d. Otherwise exchange these two items. If an extreme row is missing the needed item, counting the m larger copies supplies a row with the opposite extreme allocation, and the original spread bound finishes the estimate.

The qᵥ are nonincreasing. Partition them into runs 0 through j. Use each group of four consecutive labels as two pairs of difference two, with an initial adjacent pair and small end cases. This can reduce a spread of Σqᵥ−q₀ to at most one. The displayed condition puts K+2−t within this allowance. A spread of one with integer mean forces equality.

## Arbitrary inventory with a dense interval

**Reserves.square** needs a stock of tm copies of each member of any 2r consecutive labels, with r≥3, t≥1 and K+1≤tr². The rest of the inventory on 0 through K is arbitrary, subject to the two moments. It can first be dealt with spread at most K.

Start from the central six labels, pairing offsets (3,4), (0,2) and (1,5). The pair differences 1, 2 and 4 increase the allowable input spread from 1 to 8. Adding the two outermost labels at each subsequent step gives the recurrence r²−1 → (r+1)²−1. Every further complete copy contributes r² by pairing opposite ranks from the center outward. These are design steps for the allowable spread. The actual allocations run in the reverse order.

These are partial results. No necessity or optimality claim is made.

## Verification

[Source hash and author-side axiom audit](pairs-verification.txt). From a fresh copy with Lean 4.33.1 and matching Mathlib run

```sh
lake env lean -j1 -o Fill.olean Fill.lean
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j1 -o PairReserves.olean PairReserves.lean'
```
