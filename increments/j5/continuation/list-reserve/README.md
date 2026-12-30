# One positive reserve for a strict spectral violation

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument and Lean checks. This combines the [strict support construction](../list-strict/README.md) with [the original spectral formulation](../spectral-list/README.md) of the two-qutrit question. The pencils are those of [Hildebrand](https://arxiv.org/abs/quant-ph/0502170).

[ListMargin.lean](ListMargin.lean) proves the following equivalence for any real price list b and set S of allowed gaps. The simultaneous certificate fails exactly when there is a normalized feasible spectrum y and a number ε > 0 with all four properties.

* Subtracting ε from all entries still gives a feasible spectrum.
* The least entry of y is strictly greater than ε.
* The positive gaps are exactly the positions in S.
* The bill for b exceeds the least entry of y by exactly ε.

The proof starts with a strict excess and takes half of it as the uniform shift before normalizing the trace. For the negative prefix sums of an actual trace-one product-positive witness with complex frame V, the same ε gives price −ε in V, and the orientation of y in V is nonseparable. The witness and the state share this single frame. Existence of such an actual violation remains unresolved here.

Use Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. In a full checkout run `bash replay.sh`. See [verification.txt](verification.txt).
