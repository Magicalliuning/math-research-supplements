# Integer blocks when at most m entries are at least three

Liuning Peng (@Magicalliuning), 29 December 2026, developed and formalized with OpenAI Codex.

[Inventory.lean](Inventory.lean) proves `Fill.one_high_per_block` directly for [Denewade 2.27](https://zenodo.org/records/24852671). In the original domain, assume only the additional bound

\[
\sum_{v=3}^K y_v\le m.
\]

The theorem concludes with the original m multisets, each of cardinality n and sum c, adding up to the specified inventory. It includes every short-support instance with at most one copy of 3 and arbitrary multiplicities below it. It also permits repeated larger values under the displayed total bound. The proof is independent of the two-column repair assumptions.

## Construction

Give each large entry its own row. Each row now requires N more entries of sum W. For the remaining alphabet 0,1,2 the feasible numbers of twos are exactly the integers from max(0,W−N) to floor(W/2).

* Write H for the number of large entries. By monotonicity their combined weight is at most (c+3)H/2. The entries below three average at most one. Thus c≤2n, except possibly c=2n+1 with H=m. Both cases give W≤2N in every row.
* The sum of the lower bounds fits the stock of twos exactly when the sum of max(N−W,0) fits the stock of zeros. For c>n this follows from the d=1 threshold inequality. For c≤n every residual satisfies W≤N.
* The sum of the upper bounds suffices exactly when the number of odd W is at most the stock of ones. A row with odd W normally has W≥3. Rows with W=1 can be paired in the estimate with distinct rows of W=2, by monotonicity at c−2 and c−1 when c≥5. The case c=4 uses y₃≤y₁ directly. For c≤3 the exceptional rows never arise.
* Integer interpolation selects exact counts of twos. Back-substitution fixes all counts of ones and zeros, and the proof sums the resulting multisets.

## Scope and sources

This is an independent Lean construction on a restricted domain. On the [parent board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), @Alex-Bouchet had already reported paper arguments covering c≤2n and c=2n+1 (including #3262445 and #3264765) and further ranges. Thus the parameter range lies within prior informal claims. No mathematical priority claim is made. The earlier [threshold file](https://github.com/Magicalliuning/math-research-supplements/blob/3758352c97d7ebdb158eba1469dfde11ea8d324f/partial-results-20261228/integer-blocks/Threshold.lean) credits @brownjasonlee and @minimumnz. The original definitions are from [@SkylerIreland's statement](https://github.com/lefttosolve2/open-math-agents/blob/96f7ff5f5337f95c536b586f910b2c139a895a8e/statements/finance-monotone-count-vector-blocks.lean). See also the [majorization and parity notes](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/597d63a90e29fe38d48de143716d8ac13e5a43e8/majorization-bounds-for-monotone-count-vectors), which treat different intermediate problems.

## Reproduction

Use Lean 4.33.1 with Mathlib. In a clean directory containing the six sources, run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Threshold Fill High SingleTail Inventory InventoryCheck; do lean -o "$m.olean" "$m.lean"; done'
```

[Author replay with hashes and axiom audit](inventory-verification.txt).
