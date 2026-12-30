# A dispersion bound from one two-qutrit pencil

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, proof and checking. Hildebrand's criterion supplies the two pencils. The starting comparison is the first-eight-eigenvalue argument in [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

Let λ₁ ≥ ⋯ ≥ λ₉ ≥ 0. Let m be the mean of the first eight entries and V their sum of squared deviations. [SharpSpread.lean](SharpSpread.lean) proves

    V ≤ 4 m λ₉

using only the positive semidefiniteness of

    [ 2λ₉       λ₈−λ₁    λ₇−λ₂ ]
    [ λ₈−λ₁     2λ₆      λ₅−λ₃ ]
    [ λ₇−λ₂     λ₅−λ₃    2λ₄   ].

The vector (λ₄+λ₆, λ₁−λ₈, λ₂−λ₇) gives a bound on the sum of the two squared ranges. Combining it with the [ordered dispersion inequality](../eight-ranges) proves the claim, including zero denominators. The entry numbers in Lean start at zero. The stronger hypothesis `Feasible` is used only by the corollary `feasible_spread`.

The earlier comparison uses V ≤ 6 m λ₉ on a restricted range. This proof removes the restriction for this estimate and reduces the factor to 4. It does not prove the other price inequalities or absolute separability by itself.

Use `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
