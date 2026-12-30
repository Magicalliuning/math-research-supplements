# A remainder for the two-range estimate

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and kernel checks. The setting is the dispersion estimate in [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

For eight decreasing nonnegative numbers, put u=x₁−x₈, v=x₂−x₇, g=x₄−x₅, R=u²+v² and t=x₄+x₆. Write m for the mean and V for the sum of squared deviations. [NestedLoss.lean](NestedLoss.lean) proves

    u²−g² ≤ 8(R−V),
    tV + x₈(u²−g²)/4 ≤ 2mR.

The first inequality follows by comparing the 64 ordered pairs of initial-segment lengths in the centered quadratic form. Subtract the eighth entry from all coordinates, use [the weighted range inequality](../eight-ranges) and restore the shift to obtain the second. No matrix hypothesis or numerical approximation is used.

Use `bash replay.sh` from this directory in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt).
