# Reduction to second-order critical states in the axis window

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Extremal.lean](Extremal.lean) proves the following exact equivalence, with the definitions of [the original problem](https://lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy).

* Every normalized complex state satisfies $P\ge49/625$.
* Every state passing `QuquintMinimum.Test` satisfies $2\sum_{u\ne0}d(u)\le625R$, where the signed row margins and square remainder are given in [Rows.md](Rows.md).

The second statement is still open. Its hypotheses do **not** assume global minimality, low purity, or any numerical search result. They require normalization, the joint window, both graph tests of the [minimum-axis reduction](Reduction.lean), and the variation constraints below.

## Variation constraints

For an arbitrary complex vector $y$ use a real parameter $t$ and write $B=2\operatorname{Re}\langle\psi,y\rangle$, $N=\|y\|_2^2$. Let $L,Q$ be the coefficients of $t,t^2$ in the unnormalized purity polynomial $P(\psi+ty)$. [Variation.lean](Variation.lean) gives them explicitly by expanding each Weyl correlation. The test requires, simultaneously for every $y$,

$$L=4P(\psi)B,\qquad Q\ge P(\psi)(6B^2+4N).$$

These are real first- and second-order conditions and do not require a choice of tangent basis.

[Minimum.lean](Minimum.lean) proves compactness of the normalized state set, the degree-eight homogeneous scaling, and selection of a global minimum passing both graph comparisons if a strict counterexample exists. The transformation preserves the actual minimum value. Applying the homogeneous inequality along every real line gives the two constraints by comparing the first terms with a continuous remainder. The proof also treats the zero vector in the homogeneous comparison.

## A sufficient two-row estimate

The separate statement `QuquintMinimum.sufficient` gives one possible way to close the remaining problem. It suffices to prove, on the same test states, whenever $d(u)>0$ and $d(u)+d(2u)>0$,

$$\min\{2d(u),d(u)+d(2u)\}\le (625/24)R.$$

No converse or proof of this stronger estimate is claimed. The direction selection uses $4u=-u$.

For a clean audit run

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal ExtremalCheck
```

The [parent proof](https://github.com/lefttosolve2/open-math-agents/pull/388642) and [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/388015) are credited in ParentData.lean. The use of necessary first- and second-order conditions is classical. This contribution formalizes their combination with the restricted energy and direction tests.
