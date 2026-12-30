# Quadratic dependence of the evaluated rank table

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and checks. The projection tables use the mathematical construction of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and the earlier AGY-assisted Lean data.

[RankInterpolation.lean](RankInterpolation.lean) lifts the [coefficient recurrence](../rank-recurrence/README.md) to every real evaluation of the stored 14-dimensional section at one fixed point (v,w) and one fixed multiplier function R. For the same upper-triangular entry let Fₖ denote the value at rank k. Then

    F₄ = F₁ − 3 F₂ + 3 F₃
    F₅ = 3 F₁ − 8 F₂ + 6 F₃
    F₆ = 6 F₁ − 15 F₂ + 10 F₃.

The theorem `projected_quadratic` quantifies over all R, both real coordinates and every index, with zero at missing entries. `QuadraticSix.ext` says that two functions satisfying these identities agree everywhere if they agree at the first three ranks.

These are identities of values. A proof that the physical forms satisfy the corresponding relations is a separate step. In particular, the negative interpolation weights do not preserve positive semidefiniteness. Each rank still needs its own positivity certificate and may have different multipliers in that certificate.

Run `bash replay.sh` here from a full repository checkout with Lean 4.33.1 and leanchecker in PATH, and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See the [source hashes](sources.sha256) and [author verification](verification.txt).
