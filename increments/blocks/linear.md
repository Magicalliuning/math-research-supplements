# A growing range above twice the block size

Liuning Peng with OpenAI Codex, 29 December 2026.

Theorem `Savings.Linear.growing` in [LinearRange.lean](LinearRange.lean) gives the original block conclusion under the hypotheses of [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) with the additional bound 63(c−2n)≤n. Natural subtraction gives the same allowable range as ordinary subtraction here. Equivalently, c≤2n+floor(n/63). There is no extra condition on the support width or block count. The full conjecture beyond the displayed bound is not settled here. When c>2n, write b=c−2n and s=c−n, so s≥64b.

The argument is based on @Alex-Bouchet's [parent-board note 3265117](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), which reports a paper argument with the sufficient bound n≥99b for b≥3. The bound n≥63b is weaker as an assumption and covers a larger interval of target sums. The estimate uses two changed prices, a smaller return package and a counting argument at the ends of the support. No optimality or priority is claimed. See [the earlier case](twice.md) for sources on the positive partition and the index representation.

## Price comparison

Store every nonunit v by its index p=v−1. A row of indices B corresponds to the values p+1 followed by as many ones as needed for weight c. Its loss is max(0,s−sum B). Minimize total loss.

The raw price 4p+2 has average row charge at least 6s−2b by the two moment identities and y₀≥y₁. For both price functions, set the price at p≥s to 6s−2b. Below s, start with 4p+2, add 7b on 3s≤10p and 5p≤2s, and subtract 2b on s−2b≤2p<s. For the second price replace the part from floor(s/2) to s−1 by min(3s−b,6p−2b). The interval earning the bonus has floor(2s/5)−ceil(3s/10)+1 indices. For s≥64b, seven times its length is at least floor(s/2)+3b+4. The discount covers at most b indices. Together these estimates control the loss in the upper part of the second price. The two prefix estimates imply the same average lower bound by monotonicity.

In a minimum containing a long row with at least two ones, deleting a nonunit from any row must leave index sum below s. This follows by [splitting small donor values](split.md). The first and second overcharged rows must have two and three nonunit entries respectively. Rearrange into two pairs and a spare. The deficient row absorbs the spare. The return package can be chosen with individual weights at most three and divided between the two new pairs, decreasing total loss.

## The low-unit obstruction

Choose a long row with as many ones as possible among all optima. Suppose it has at most one. Charge an index above b at s instead of its actual size and ignore index one. The resulting charge has average at least s. This forces a different row with a large item p+1 and enough excess weight over two in its remaining high items. A trade against twos forces both rows to have no ones and p to be even.

If every row had at most one unit, a row with one unit and no two would have to contain c−1. Conversely every row containing c−2 would have to contain a two. The inequalities y₁≥y₂ and y_{c−2}≥y_{c−1}, with absent labels counted as zero, then contradict the strict surplus of twos on the selected long row. A third row can therefore supply two ones. A three-row trade either decreases total loss or increases the maximal count of ones on a long row. Both alternatives contradict the choice of the partition.

## Verification

Liuning Peng with OpenAI Codex. The hand argument on the [original board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks) is credited above. Linear programming was used only to screen earlier price candidates. Neither the result nor its proof depends on numerical optimization or a finite search.

Use Lean 4.33.1 and Mathlib in a clean directory. The order below includes all dependencies.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Savings Charge Donors OddPrice LinearPrice OddBounds LinearBounds LinearLow LinearTriple SplitThree LinearSwap SplitRange ConditionalRepair Trade Layers Scan Fill Padding OddCore CombineLayers LinearTrade LinearRich OddDonors OddTriple OddTrade OneUnit LinearMaxBad LinearSupply LinearThreeWay NoLoss Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice LinearRange LinearCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```

[Clean build hashes and axiom audit](linear-verification.txt).
