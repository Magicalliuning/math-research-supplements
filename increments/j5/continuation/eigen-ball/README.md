# One eigencomponent and the orthogonal residual

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, proof and verification. This continues the [dimension-independent identity](../conditional-ball/README.md). For the motivation see [a22886, Sections 4–6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and the [RoaminS result on APPT purity](https://github.com/RoaminS/oqp15-separability-spectrum-lean4/tree/adb9eb35b73ed97aa45f2158b6495ff09cd5baf9).

[EigenBall.lean](EigenBall.lean) proves a bound for any two Hermitian matrices X,W of trace one in dimension n. Suppose Wz = μz with z a unit vector, μ ≤ 1 and P = zz†. Set L = (n−1)κ−1 > 0. If

    Tr((W−μP)²) ≤ κ(1−μ)²
    L Tr(X²) ≤ κ,

then

    Tr(XW) ≥ (μ−κ(1−μ)) Tr(XP).

In particular the pairing is nonnegative when X is positive semidefinite and μ ≥ κ(1−μ). The argument includes μ = 1, where the residual vanishes. It does not require the eigenvalue to be simple or the residual to be positive semidefinite. The theorem only uses the norm bound for the actual residual.

For n = 9 and κ = 12 the thresholds are 12/95 on purity and 12/13 on the eigenvalue. A two-qutrit proof still has to justify the hypotheses, or use different estimates on complementary cases. There is no implication here from the state purity alone.

Use a full checkout, Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. Run `bash replay.sh` here. See [verification.txt](verification.txt).
