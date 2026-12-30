# Common prefix bounds from two Hildebrand tests

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and checking. This is a spectral step for [the two-qutrit problem](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable). It uses [Hildebrand's criterion](https://arxiv.org/abs/quant-ph/0502170) and the projection-list viewpoint of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). Compare [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901) for semidefinite duality.

For a descending spectrum x, the i-th gap is the drop between positions i and i+1. Eᵢ is the step spectrum with i initial ones. The two real quadratic pencils H₁,H₂ are the two 3×3 matrices in [Qutrit.lean](../../Qutrit.lean). The two vectors p and q carry a total squared length of one. At every i use the same list

    bᵢ = −(pᵀ H₁(Eᵢ) p + qᵀ H₂(Eᵢ) q)/2.

[ListPencils.lean](ListPencils.lean) proves the summation identity `halfForm_price` and admissibility `score_valid` across all eight ranks. For any set S of allowed gaps, `envelope_valid` permits lowering any of the bounds on S and choosing the other entries freely. The spectrum must have zero gaps outside S. All sets use zero-based indices in Lean.

This establishes the sufficient direction for a common list. It does not construct such a pair for every block-positive witness. The original question remains open in this formalization.

Run `bash replay.sh` here from a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
