# One root per closed quadratic test

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and verification. This elementary univariate reduction is used for the two-qutrit price comparison. No priority claim is made.

[OneRoot.lean](OneRoot.lean) is independent of quantum-state assumptions. For a finite family of real polynomials aᵢx²+bᵢx+cᵢ and x in [0,1], nonnegativity of the whole family is feasible if and only if it holds at 0 or at one of at most one candidate per polynomial. For each quadratic take (−b+√(b²−4ac))/(2a), including when a is negative. For a linear test use −c/b. Square root and division are totalized as in Lean and every candidate is tested against the original inequalities, including both interval endpoints. No assertion is made that every candidate is a root.

A least feasible positive point must occur among the candidates. Otherwise each binding nonconstant quadratic has strictly negative derivative and stays nonnegative immediately to the left. Finiteness then contradicts minimality. The certificate does not assume that the feasible set is an interval.

Run `bash replay.sh` in this directory in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
