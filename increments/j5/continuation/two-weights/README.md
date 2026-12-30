# One pair of weights for an arbitrary family of linear tests

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument and formal verification. This elementary lemma is used to eliminate the mixture after the [two-triple reduction](../list-balance/README.md) of the [two-qutrit problem](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable). No priority claim is made.

[TwoWeights.lean](TwoWeights.lean) works on any set S, including empty and infinite sets. There are nonnegative reals a,c, not both zero, with a fᵢ + c gᵢ ≥ 0 simultaneously for all i in S exactly when

* For every i, fᵢ ≥ 0 or gᵢ ≥ 0.
* Whenever fᵢ < 0 and gⱼ < 0, fᵢ gⱼ ≤ gᵢ fⱼ.

If either column alone suffices we are done. Otherwise the second condition guarantees positivity of fⱼ at each index with gⱼ < 0 and upper bounds −gⱼ/fⱼ by every gᵢ/(−fᵢ) with fᵢ < 0. The supremum of the lower bounds gives a with c = 1. No compactness of S is needed.

The result concerns two fixed columns. Their construction from the two pencils and the check for physical witness spectra are separate obligations.

Use Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. Run `bash replay.sh` here. Mathlib issues a deprecation warning for the real Archimedean import at this pin. See [verification.txt](verification.txt) for the author checks.
