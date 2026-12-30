# A286297 · A necessary growth bound for the row parity count

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). Apache-2.0.

Fix a nonnegative value v in [OEIS A286297](https://oeis.org/A286297). For n ≥ 0 take all rows below n containing v in a strictly negative column. Let B(n) be the number of even rows in this list minus the number of odd rows. Each row contributes at most once.

[RowRate.lean](RowRate.lean) proves the following results without any rank, ordering, or delay assumptions.

* **One omission.** If any column misses v, a constant A exists such that B(n)² ≤ A(k+1)n whenever n ≤ 2ᵏ. In particular B(n) = O(√(n log(2n))) for n ≥ 1.
* **Two omissions.** If two distinct columns miss v, a constant A exists such that B(n)² ≤ An for every n. Their positions, signs and separation are unrestricted.
* **Sufficient test.** If the first estimate fails for each positive v under strong induction on v, the entire permutation conjecture follows. This growth condition remains open. It uses only the sequence of rows occupied on the negative side. The two necessary bounds do not assert that the converse holds.

## Proof outline

Write U and Y for the indicators of the two diagonal projections of negative marks. Put G(n) equal to the alternating sum of U−Y on the first n labels. The [parity certificate](../parity-tests/README.md) shows that under an omission, B(n) agrees up to sign and bounded error with G(n).

Apply the transport estimate in the [merged parent](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/reductions/oeis-a286297.R1.H2.R2.lean) with the same alternating weight on both orientations. For the split n = c + 2d this produces G(n) + G(c). The unweighted alternating sum is identical at n and c. The error for a weight of magnitude h is quadratic in h. Optimizing over integer weights bounds the square of G(n) + G(c) by a constant times the excess of the two moments plus a linear error.

A rounded split at c near (√2−1)n controls the input moment recursively. Its excess over the leading quadratic term grows by at most a linear cost at each level. Both children are at most two thirds the size above the initial range. This gives the logarithmic factor. For two omissions the bounded tilt estimate already yields a linear error on the relevant moment. A second induction with c ≤ 3n/4 bounds G(n)² in either case.

## Verification

Keep [the parity tests](https://github.com/Magicalliuning/math-research-supplements/tree/716889be7f108f215290fd03b8752c1de16ef7e6/increments/tri286/parity-tests) in the sibling directory `parity-tests`. Use the [pinned upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/16fae48138377cb870bc136089ca005de20cf342) and run `lake env python3 recheck.py /path/to/open-math-agents` with Lean 4.33.1 and full Mathlib. The replay checks the exact source identities, builds in an empty directory and audits the declared dependencies. The upstream open statement supplies only the target type. The injection proof is by koolkao. The parent incorporates the work of perturbedmuffin, LRC07 and simondev-yt-bot as credited in its source.
