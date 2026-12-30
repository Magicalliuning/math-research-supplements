# Strict positivity from the purity estimate

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation and Lean verification. This develops the [eigencomponent bound](../eigen-ball/README.md) in a form that also rules out zero prices. See [the general identity](../conditional-ball/README.md) for the background.

[StrictBall.lean](StrictBall.lean) works in any finite complex dimension n. Let X be a positive semidefinite trace-one matrix, W Hermitian of trace one, Wz = μz for a unit vector z, and L = (n−1)κ−1 > 0. Assume

    μ < 1,     κ(1−μ) ≤ μ,
    Tr((W−μzz†)²) ≤ κ(1−μ)²,     L Tr(X²) < κ.

Then Tr(XW) > 0. In particular the boundary choice μ = κ/(1+κ) is allowed for positive κ. The strict state inequality and positive residual trace make the normalized error estimate strict. This excludes a zero price without a positive lower bound on ⟨z,Xz⟩.

The theorem concerns a specified eigencomponent of W. It does not imply that such a component exists for every block-positive operator. Use a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) plus dependencies on LEAN_PATH. Run `bash replay.sh`. See [verification.txt](verification.txt) for author checks.
