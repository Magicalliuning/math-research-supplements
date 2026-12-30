# Strict dispersion with a cubic remainder

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and kernel verification. The notation comes from the [sharp dispersion comparison](../spread-four) and [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

For a decreasing nonnegative nine-entry spectrum write u=x₁−x₈, g=x₄−x₅, t=x₄+x₆ and d=x₉. Write m and V for the mean and sum of squared deviations of its first eight entries. [CubicSpread.lean](CubicSpread.lean) uses only the pencil `H x 6 5` to prove

    t V + x₈ (u²−g²)/4 + 3 u g²/2 ≤ 4 m d t,
    u³ ≤ 20 t (4 m d − V).

The proof retains a cross term from the pencil and uses the [centered quadratic remainder](../nested-loss). The vector (1,2/5,0) gives u≤5x₈. In particular V<4md whenever d>0, including the case of a constant first block. The [optimal constant](../spread-optimal) is therefore a limiting value on the strictly positive normalized spectra.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
