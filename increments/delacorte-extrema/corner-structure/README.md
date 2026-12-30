# The corner cases of the order-nine Delacorte maximum

Liuning Peng (@Magicalliuning), with AI assistance from Codex. Some inputs are the author's earlier joint work with Antigravity. This directory records Lean 4.33.1 proofs. All positions are zero-based and printed labels run from 1 to 81. In Lean the arguments to a layout are one less than the printed labels.

[ThreeCorners.lean](ThreeCorners.lean) proves that the [original maximum](https://oeis.org/A261177) is at most 298,864 if and only if all completions of these three frames are at most 298,864.

| Label 60 | Label 72 | Label 80 |
|---|---|---|
| (0,0) | (0,8) | (8,0) |
| (0,0) | (0,8) | (8,8) |
| (0,0) | (8,8) | (0,8) |

For the two remaining non-corner families, [the earlier necessary conditions](../axis/West.lean) reduce a putative improvement to two choices for 24 and three ordered triples of locations for 30, 40 and 48. The [two-stage proof tables](../a9-h3-closure) already cover those twelve cases. The theorem here composes them with the preceding exclusions. The earlier terminal closure does not on its own cover every case of the adjacent-corner hypothesis of [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.lean).

This leaves the universal bound on each of the three rows to be proved. [Cameron-Lyons](https://github.com/Cameron-Lyons/open-math-agents/tree/34f2145eb9a5acdd3ec5b23360c9be038f4aa74b/supplements/delacorte-max-a261177/order-9) reported a computer-assisted proof of the unrestricted value. The search tree in that proof was executed in C++. The formal proof here does not depend on that search.

For reproduction, use this repository's adjacent `qa`, `radial`, `axis` and related proof directories in a prepared Lean 4.33.1 / Mathlib environment. Run `lake env python3 replay.py /path/to/open-math-agents ThreeCorners` from this directory. The upstream checkout used for the problem statement is `6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2`. The script compiles dependencies in a fresh temporary folder. Appending `--kernel-all` also replays each dependency. The open upstream declaration is never used as a proof. See [the local axiom and replay results](verification.txt).

## Equal scores outside the symmetry orbit

[TenTie.lean](TenTie.lean) gives two order-ten boards scoring **593,378**. Starting from the [contest witness in R1](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/reductions/oeis-a261177.R1.lean), exchange only the printed primes 17 and 41. Every composite retains its location.

No fixed pair of label and site permutations that preserves the score of *every* board takes the first board to the second. The [divisor profile criterion](../axis/Profiles.lean) forces any such relabeling to fix 17 and 60. Their squared distance changes from 72 to 74, whereas the site permutation must be an isometry. The proof checks the two scores directly, with no assumption of an order-ten upper bound. See [the independent computer-assisted upper bound by Cameron-Lyons](https://github.com/Cameron-Lyons/open-math-agents/tree/62a1ff51db456fb08779044424b744bad2c095d3/supplements/delacorte-max-a261177/order-10) for the separate extremal question.
