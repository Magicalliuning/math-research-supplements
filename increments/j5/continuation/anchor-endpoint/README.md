# A boundary case for the anchored projection argument

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the example, proof and verification. This concerns our [anchored conditional test](../anchored/README.md), motivated by [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

[AnchorEndpoint.lean](AnchorEndpoint.lean) gives an exact three-dimensional counterexample to changing the strict lower-slope hypothesis (1+a)μ < 1 to (1+a)μ ≤ 1 in the abstract implication. Use coordinate indices 0,1,2, z = (1,0,0), a = 1/5 and μ = 5/6. Define S by |v₁|² ≤ 25|v₀|². Take

    X = diag(0, 6/7, 1/7)
    W = diag(5/6, −1/30, 1/5)
    Z = diag(26, −1, 1).

Both W and Z are nonnegative on S. X is a density matrix, with trace pairings 0 against W and −5/7 against Z. For every admissible trace-one correction C killing z with zz† + aC nonnegative on S, the single test (1,5,0) forces C₁₁ ≥ −1/5. Thus ⟨X,C⟩ ≥ 0. The weak anchored inequality holds for every nonnegative upper slope r, in particular for r = 1/4 where (1+r)μ > 1. The positive conclusion fails.

The theorem `Qutrit.WeakProjection.Endpoint.lower_equality_fails` concerns this particular abstract test set. S is not a family of two-qutrit product vectors. This example does not refute the two-qutrit conjecture or the projection theorem in the cited work.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See the [author checks](verification.txt).
