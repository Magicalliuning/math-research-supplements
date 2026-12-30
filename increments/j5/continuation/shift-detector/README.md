# A finite shift for a compressed detector

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof, Lean implementation and verification. This is a follow-up to the [weak projection inequality](../weak-projection/README.md), motivated by the projection tests in [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

## Statement

Work in any finite complex dimension and take any set S of test vectors. A test matrix is Hermitian and nonnegative on S. Let X be positive semidefinite and suppose there is a test matrix Z with Re tr(XZ) < 0. For a unit vector z write P = zz† and Q = I−P. Suppose Re tr(XP) = 0.

[WeakShift.lean](WeakShift.lean) proves `Qutrit.WeakProjection.shift_detector`. There is a Hermitian B with Bz = 0, nonnegative on S ∩ z⊥, for which Re tr(XB) < 0 and B + lP is a test matrix for some finite real l. The conclusion places no prescribed bound on l and does not normalize B.

The proof scales Z to a test matrix A such that A+I still detects X. It takes B = Q(A+I)Q and uses the exact identity

    B + (Re tr(A²P) − Re tr(AP) + 1) P = A + (I−AP)†(I−AP).

This controls the full test set after projection, including directions approaching z⊥. A bound on the shift-to-trace ratio would require more information. No conclusion about all APPT spectra follows from this lemma alone.

## Replay

Run `bash replay.sh` here from the repository with Lean 4.33.1 and leanchecker in PATH, and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. The only project dependency is [WeakProjection.lean](../weak-projection/WeakProjection.lean). The [verification output](verification.txt) records author-side compilation, kernel replay and axiom checks.
