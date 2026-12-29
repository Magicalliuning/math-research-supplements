# Length repair beyond 2n

Liuning Peng with OpenAI Codex, 29 December 2026. This follows the obstruction discussed in @Alex-Bouchet's [parent note 3265215](https://lefttosolve.com/p/finance-monotone-count-vector-blocks).

Consider positive groups of weight c. Each nonunit v has index p=v−1. Store the multiset B of the indices, with the ones implicit. Its weight before adding the ones is B.sum+B.card. A long group has positive length greater than n, equivalently B.sum<c−n. Write f for its number of ones.

[ConditionalRepair.lean](ConditionalRepair.lean) proves a conditional exchange rule in the range c≥2n. A long group can represent each v between 2 and n by at least two terms, including a one, if either condition holds.

* c≤3n−2 and f≥2.
* f>c−2n.

In a partition minimizing the total excess length, the presence of such a long group forces every group to have index sum less than c−n after deleting any one of its nonunits. Otherwise that nonunit has value at most n and the exchange would reduce the loss.

[SplitThree.lean](SplitThree.lean) proves the first criterion by growing a set of indices that, together with the ones, represent every required smaller total. If the covered weight r stalls below n, every remaining nonunit has value at least r+1. Thus c≥r+(r+1)(n+1−r)≥3n−1. [SplitRange.lean](SplitRange.lean) proves the second criterion by observing that at most one index can be as large as f, then setting that index aside.

The numerical boundary is sharp for the first local rule. For n≥3, the group consisting of n−1 threes and two ones has sum 3n−1 and cannot split the target 3 into two or more terms. The formal counterexample addresses the local split rule only. It does not give a monotone inventory without a block partition.

No claim that an arbitrary optimum contains such a long group is made. Even when the deletion bound holds, more argument is needed to finish the general length repair.

[Author-side Lean 4.33.1 replay](split-verification.txt) uses Mathlib. Compile Positive, Savings, SplitRange, SplitThree, ConditionalRepair and SplitCheck in that order as in the [c ≤ 2n proof](twice.md).
