# An exact two-triple criterion for any prescribed set of gaps

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and verification. The starting pencils are those of [Hildebrand](https://arxiv.org/abs/quant-ph/0502170). See [Johnston and Patterson, Theorem 5](https://arxiv.org/pdf/1708.05901#page=20) for earlier semidefinite spectral duality and [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) for admissible lists. No priority claim is made.

## What is equivalent

Let S be any subset of the eight positions between adjacent eigenvalues, and b any eight real numbers. Use descending, unnormalized nonnegative spectra x. Write H₁,H₂ for the two Hildebrand matrices as in [Qutrit.lean](../../Qutrit.lean), and Eᵢ for the step spectrum with i initial ones.

[ListDual.lean](ListDual.lean), theorem `Qutrit.CommonList.exact_dual`, proves the equivalence of the following two conditions.

1. For every x passing both PSD tests, with xᵢ = xᵢ₊₁ outside S, the sum of (xᵢ−xᵢ₊₁)bᵢ is at most x₉.
2. There are two real triples p,q with squared lengths adding to one such that for every i in S,

       bᵢ ≤ −(pᵀH₁(Eᵢ)p + qᵀH₂(Eᵢ)q)/2.

The [quadratic-mean argument](../list-collapse/README.md) allows both triples to be nonnegative. If the sixth gap is excluded (x₆=x₇), one nonnegative unit triple suffices. The Lean indices run from 0 to 7, so the sixth gap is index 5.

## Separation and return

The upper bounds are a compact image of a sphere. Adding the closed cone of allowed coordinate decreases gives the closed convex set of certified lists. If b is outside, strict separation gives nonnegative gap weights that vanish off S and a positive constant r. Starting at the last entry r and adding the gaps back yields an ordered spectrum. Testing each pencil with the other triple set to zero proves feasibility. The bill exceeds r strictly. The theorem `return_spectrum` formalizes this converse.

A violation by an arbitrary list does not refute the two-qutrit conjecture. That application requires b to be the negative prefix sums of one actual block-positive witness. The existence of suitable triples for every such witness is still at issue.

Run `bash replay.sh` from this directory in a full checkout, with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
