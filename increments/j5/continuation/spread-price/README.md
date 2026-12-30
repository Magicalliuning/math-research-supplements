# Consequences of the sharp dispersion bound

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proofs and checking. The row parameters are from [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

Write d for the least eigenvalue, m for the mean of the other eight and V for their sum of squared deviations. For any two-qutrit APPT spectrum and any e>0, [SpreadPrice.lean](SpreadPrice.lean) gives

    √(V/e) ≤ m + d/e,
    8 Σ λᵢ² ≤ (Σ λᵢ)² + 2d Σ λᵢ + 5d².

When e≤1/5 the first estimate pays the entire second row-zero requirement max(2.22,√(2/(3e)))√V. If the spectrum has trace one, purity at most 8001/64000 and d≤24/1000, the other estimate 1.202√V ≤ m holds as well. No relation between the smallest two eigenvalues is imposed. These are spectral inequalities only. The operator comparison, the arithmetic certificate and the derivation of applicable parameters are separate issues.

Use `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
