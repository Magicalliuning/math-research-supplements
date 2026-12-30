# Weighted dispersion of eight ordered numbers

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematical derivation and Lean verification. This step is motivated by the variance comparison of [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

For eight decreasing nonnegative real numbers, write m for their mean, V for their sum of squared deviations. With entries numbered from one,

    (x₄ + x₆) V ≤ 2m [(x₁ − x₈)² + (x₂ − x₇)²].

[EightRanges.lean](EightRanges.lean) uses the first eight entries of the nine-coordinate type. Its ninth entry only needs to respect ordering. The result uses no positivity test on matrices. Differences between successive entries and the final height are the weights on initial segments. The overlap of any two initial segments is the dot product of their indicator vectors. This identifies the quadratic expression in [RangeWeights](../range-weights) with the second raw moment and gives the inequality after centering.

Use `bash replay.sh` in this directory in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
