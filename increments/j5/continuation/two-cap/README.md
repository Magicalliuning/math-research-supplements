# A two-eigenvalue bound for positive test matrices

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with formalization and verification. This is an elementary trace comparison for the compression argument in [Li and Wang's 162 analysis](https://zenodo.org/records/25471971), note `c5aad4aa`. No priority claim is made.

[TwoCap.lean](TwoCap.lean) works directly with the complex frame in [Qutrit.lean](../../Qutrit.lean). Suppose W = V diag(w) V† with w increasing and V unitary. For any positive semidefinite P, Tr(WP) ≥ w₁ Tr(P). If the second-largest eigenvalue w₈ is nonnegative and Q satisfies

    0 ≤ Q ≤ a I,      Tr(Q) ≤ a+b,

then Tr(WQ) ≤ a w₉ + b w₈. Indices in this description are one-based. There is no commutation assumption. In the intended application the two caps come from one compressed rank-two projection.

The proof consists of diagonal bounds in the actual frame. All weight beyond the second-largest price can come only from the largest eigenvalue, with mass at most a. This estimate alone does not give the two-row separability comparison.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker, [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
