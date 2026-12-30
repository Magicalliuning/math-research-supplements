# Weak conditional inequalities with an extra positivity test

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and checks. This extends the [unrestricted weak test](../weak-projection/README.md) to the type of extra positivity test used in the projection tables of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

## Quantifiers

On a finite complex vector space let S be any set of vectors. A test matrix is Hermitian and nonnegative on S. Write ⟨X,Y⟩ for Re tr(XY). Assume X is positive semidefinite and some test matrix has strictly negative pairing with X. Let W be a trace-one test matrix with Wz = μz for a unit vector z, μ < 1. Put P = zz†. Fix a ≥ 0 with (1+a)μ < 1.

[WeakAnchored.lean](WeakAnchored.lean) proves `anchored_obstruction`. If ⟨X,W⟩ ≤ 0, then there exists one Hermitian matrix C of trace one with the following properties.

* Cz = 0, and C is nonnegative on S ∩ z⊥.
* P + aC is a test matrix.
* For every r > 0 with (1+r)μ > 1, ⟨X,P + rC⟩ < 0. If ⟨X,P⟩ = 0, every positive r works.

Thus `strict_of_anchored` excludes a nonpositive contact price using only a **weak** inequality for every C satisfying the first two requirements. The strict inequalities at both slope thresholds are essential to the stated scope. The argument gives no general conclusion at either endpoint.

## Construction and scope

In the zero-pairing case let B and l be the [compressed detector and its shift](../shift-detector/README.md). Add a sufficiently large nonnegative multiple of W−μP to B. The resulting form D still has negative price. Its trace is positive, and tr(D)P + aD is a nonnegative combination of P, B+lP and W. Normalize D. For positive pure price the normalized residual W−μP already suffices.

This abstract step permits a restricted domain of test forms. It does not establish the required projection inequalities on that domain, nor the two-qutrit equivalence.

## Replay

Run `bash replay.sh` here in the repository using Lean 4.33.1 and leanchecker with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. [Sources](sources.sha256) and [author checks](verification.txt) cover all three modules including the two preceding results.
