# Finite testing of closed quadratic slices

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with formalization and verification. This elementary tool for [the three-variable list criterion](../three-variable/README.md) makes no priority claim.

[QuadraticProbe.lean](QuadraticProbe.lean) proves `finite_iff` for any finite family F of real quadratics. Feasibility of Fᵢ(x) ≥ 0 for all i and 0 ≤ x ≤ 1 can be tested using zero and two evaluations per constraint. For a nonzero quadratic coefficient the evaluations use the two quadratic-formula expressions. Linear constraints use the linear root. Candidate generation allows duplicates and spurious values because the original inequalities are tested again in every case.

The proof takes the least feasible point on the compact interval. If it is positive and no nonconstant quadratic vanishes there, every inequality remains true on a neighborhood. The finitely many neighborhoods would contain a common point on its left. This contradicts minimality. The proof treats identically zero polynomials separately.

The theorem gives a finite family of real tests, with no promise that arbitrary real inputs can be decided by a machine. In the intended application the coefficients depend on two remaining real direction parameters.

Run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
