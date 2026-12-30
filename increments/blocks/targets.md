# All target sums through nine for n at least three

Liuning Peng with OpenAI Codex, 30 December 2026. The triple formulas revise earlier work with Antigravity.

[SmallTargets.through_nine](SmallTargets.lean) proves the original integer conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) for n≥3, c≤9 and arbitrary m. Trailing multiplicities can be zero. The formal result retains K and the entire input inventory. For context, the separate n=2 case already occurs in [@Alex-Bouchet’s R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/387853).

The proof for [c≤2n](twice.md) leaves only triples of [sum seven or eight](seven.md), [sum nine](nine.md), and the single pair (n,c)=(4,9). The last case is covered by the paper argument of @Alex-Bouchet for c=2n+1 in [board note 3264765](https://lefttosolve.com/p/finance-monotone-count-vector-blocks). The proof here is a separate Lean specialization with a short auxiliary price table.

For n=4, c=9 keep each positive entry v≥2 as the index i=v−1. Entries equal to one fill unused weight. A row of stored indices B needs to have sum at least five, or its restored positive part will have more than four entries. Minimize the total of these shortfalls.

* The ordinary price is 4i+2 up to i=4, then 28. The other price takes values 12,8,14,14, then 28. The prefix sums of each dominate the raw price sums on the relevant indices. Both total charges are at least 28m.
* With two unused units of weight available, a deficient row forces tightness of the other rows. If it contains a two, the first price supplies a row from which an entry of value three or four can be exchanged for the two. This reduces total shortfall.
* Otherwise the second price forces another row with two twos. Moving one two produces an equally good solution or improves it. In the equality case the row that gave up the two now permits the first exchange. [NinePrice.lean](NinePrice.lean) and [NineTrade.lean](NineTrade.lean) verify both steps.
* With too little unused weight, the only exceptional deficient pattern in original values is one one and four twos. Use the earlier odd-target exchange to obtain a row with two units available. Cases with at most m entries of value at least three have a separate [direct completion](Inventory.lean).

## Verification

[Source hashes and axiom audit](targets-verification.txt). A fresh author-side Lean 4.33.1 build with matching Mathlib checked every dependency. The earlier sum-nine file emits twelve tactic-style warnings.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill SevenEight Nine Positive Savings Charge Donors Trade Layers Scan Padding OddCore CombineLayers NoLoss NinePrice OddPrice OddBounds OddDonors OddTriple SplitRange OddTrade OneUnit Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice Threshold High SingleTail Inventory BeyondTwice SplitThree ConditionalRepair NineTrade SmallTargets TargetsCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
