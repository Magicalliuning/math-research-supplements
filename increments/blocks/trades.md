# How far apart must the lengths of equal-sum bags be?

Liuning Peng with OpenAI Codex, 30 December 2026.

[BlockTrade.balance](BalanceLengths.lean) starts with **any partition into m positive bags of the same sum**, with labels from 1 through K. It rearranges that same multiset into m bags with the same sum as before and with all lengths within K−1 of one another. The initial partition can have arbitrary lengths. The multiplicities need no monotonicity.

Consequently, when the overall inventory, including z zeros, has nm items, the condition

    z ≥ (K−2)(m−1)

suffices for every positive bag to have length at most n. The subtraction on K is truncated at zero. This is [BlockTrade.lengths](BalanceLengths.lean). The zeros then fill precisely the missing places. The positive partition needed here is already available in the [Denewade problem](https://zenodo.org/records/24852671) by [PositiveBlocks.positive_all](Prescribed.lean).

## Exchange argument

The cardinality bound for an irreducible pair is classical. See Theorem 1 in M. L. Sahs, P. A. Sissokho and J. N. Torf, [A zero-sum theorem over Z](https://arxiv.org/abs/1212.2690), also [published in Integers](https://doi.org/10.1515/9783110298161.982). We give a self-contained Lean proof of the direction we use. We make no claim of priority.

* Start with two equal-sum bags A and B with no equal-sum cut that divides A into two nonempty parts. Consume terms on the side with larger remaining sum, choosing A at a tie. Just before consuming from A the difference of remaining sums is in 0 through K−1. It cannot recur at a later such step. The intervening terms would give a forbidden cut. Thus A has at most K terms.
* If A is longer than B, split at a balanced cut whenever possible and keep a side with positive length difference. The final subbags X and Y have equal sums and 1 ≤ |X|−|Y| ≤ K−1. Both are nonempty. See [IrreducibleTrade.lean](IrreducibleTrade.lean).
* Minimize the sum of squared lengths over all equal-sum partitions. If two lengths differ by at least K then the exchange of X and Y decreases the objective strictly.
* A row of length at least n+1 would force every other row to contain at least n−(K−2) terms, contradicting the assumed supply of zeros.

## Sharpness for general positive inventories

For K≥3, take K ones and m−1 singletons K, with m≥2. The target weight K forces the ones to stay together. For n=K−1 the zero allowance is exactly one below the displayed bound. [BlockTrade.sharp](SharpLength.lean) proves the count and the forced length. The profile omits intermediate labels, so it gives no counterexample to Denewade 2.27.

## Verification

Author-side replay with Lean 4.33.1 and Mathlib. See the [source hashes and axiom audit](trades-verification.txt). In a fresh copy with the matching Mathlib, run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in IrreducibleTrade BalanceLengths SharpLength SharpCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
