# Repairing long runs with shorter intervals

Liuning Peng with OpenAI Codex, 30 December 2026.

[RunCuts.middle_stock](InteriorRange.lean) extends [the complete-layer criterion](cuts.md) to pairs of shorter intervals. Choose 1≤r<n with 2r≤c and n≥3. Extend the inventory by zero above K. A sufficient condition for the exact integer conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) is

    nm + y_c < 2m + y₀ + (n−1)(floor(y_{c−r}/2)+1).

Only the positive counts have to be nonincreasing. In particular r can be as large as n−1 if c≥2n−2. This allows pairs considerably farther from the ends of the support. The idea of cutting positive words at complementary pairs is from @Alex-Bouchet on the [R2.H1 board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R2.H1).

## Why the endpoints can be omitted

Take any positive group of total c with more than n terms. [InnerSplit.lean](InnerSplit.lean) finds two disjoint subgroups of sum at least r each, each containing at most r entries. Put g=c−2r. Starting with the empty bag, keep the property that every integer t from 0 to the current sum a can be approximated by a subbag sum in [t,t+g]. A new item no greater than a+g+1 preserves the property. If a<r and no such item remains, the unprocessed part contains at least r+1−a terms, each at least a+g+2. This contradicts the total 2r+g. Thus a subbag of sum in [r,c−r] exists. Use its complement as the second part, retaining at most r elements from each part.

Place those ends first and last. Every required cut position is now in [r,c−r]. Each end plus a cut label has at most n terms. Interior groups between successive cuts have three terms. Two copies of every integer from r through c−r furnish one pair (s,c−s) per possible cut. [Interior.lean](Interior.lean) proves this identity at the level of the individual exchanges.

## Global inventory

Put q=floor(y_{c−r}/2). Remove the top label c and, for each 1≤i<c, remove min(2q,yᵢ,y_{c−i}) copies of i. The residual yᵢ is the maximum of two nonincreasing differences, hence is nonincreasing. The removed labels in the middle form q complete supplies of cuts. Outside the middle they already pair off. [InteriorStock.lean](InteriorStock.lean) checks the multiplicities.

The remaining positive stock splits into groups of sum c, each with at least two terms. The total number of terms beyond these first two per group is nm−y₀+y_c−2m. Each long group contributes at least n−1 to this count, so q separate supplies suffice. The theorem uses the original number m of rows and fills all remaining places with exactly the original zeros.

## Verification

[Source hashes and axiom audit](interior-verification.txt). In a fresh directory with Lean 4.33.1 and matching Mathlib run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Layers Fill Padding RunCuts InnerSplit Interior Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit Scan OddCore CombineLayers ChenStep Length Prescribed CutSupply InteriorStock CutRange InteriorRange InteriorCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
