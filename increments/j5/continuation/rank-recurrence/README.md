# The last projection section has zero third differences

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with this proof and verification. The projection computation is based on [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and the [stored Lean tables](../stored-six/README.md) from the earlier AGY-assisted work.

[RankDifferences.lean](RankDifferences.lean) walks the four nested levels of the sparse coefficient arrays in lockstep. In the last section, corresponding to a 14-dimensional block, it checks the three successive windows of four ranks. The three checks require equal list lengths and identical ordered degree and multiplier indices at every level. For each four consecutive values a,b,c,d of an integer coefficient, they verify

    d + 3b = a + 3c.

Only multipliers 18 through 27 may change with rank. Off this interval the four coefficients must agree. The rest of the projection data are covered by the [separate rank-independence argument](../rank-invariance/README.md).

This is an identity of the finite stored coefficients. It does not infer positivity across ranks or equate the optimized multipliers for different ranks. No other section of the parent conjecture is being asserted.

Run `bash replay.sh` from this directory in a full repository checkout with Lean 4.33.1 and leanchecker in PATH. No Mathlib import is needed. See [verification.txt](verification.txt) for author-side checks.
