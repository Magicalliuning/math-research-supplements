# Positivity from representatives and a single phase operator

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and verification. The motivation is the 18-block symmetry calculation for projection certificates in [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). See also the independent [integer label check](../phase-index/README.md).

## Abstract result

[SinglePhase.lean](SinglePhase.lean) works over any real vector space with a symmetric bilinear form B. The form may be indefinite. Let T,J,K be linear operators preserving B. For each representative subspace Uᵢ, prescribe real numbers aᵢ, dᵢ and eᵢ with aᵢ² ≤ 1 and eᵢ² = 1. The hypotheses on x ∈ Uᵢ are

    T²x + x = 2aᵢ Tx
    Jx = dᵢ x,     J(Tx) = dᵢ Tx
    Kx = eᵢ x,     K(Tx) = eᵢ(2aᵢ x − Tx).

Require Tx = x when aᵢ = 1. Distinct blocks are separated by unequal a values, a product of d values different from 1, or a product of e values different from 1 when both a values are 1.

Under these hypotheses, `Qutrit.SinglePhase.assemble` proves nonnegativity at every sum of vectors xᵢ + Tyᵢ with xᵢ,yᵢ ∈ Uᵢ, provided B is nonnegative on each Uᵢ. For a single block, its value is

    B(x + ay, x + ay) + (1 − a²) B(y,y).

Only the displayed identities on the chosen subspaces and the specified representation of the input are needed. Applying the theorem to the projection forms also requires their invariance, the eigenvalue identities and spanning. The previously checked labels alone do not provide those facts.

## Replay

Run `bash replay.sh` here with Lean 4.33.1 and leanchecker in PATH, and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. The proof has no project imports. See [verification.txt](verification.txt) for the author checks.
