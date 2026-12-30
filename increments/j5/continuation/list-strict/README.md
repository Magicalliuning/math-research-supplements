# Strict separation with every prescribed gap present

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and verification. This strengthens [the exact two-triple criterion](../list-dual/README.md) for [Hildebrand's spectral tests](https://arxiv.org/abs/quant-ph/0502170). Compare [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901).

Let S be any subset of the eight gap positions. If no pair of triples certifies a real list b on S, the spectrum returned by `Qutrit.CommonList.exact_support_return` in [ListStrict.lean](ListStrict.lean) has all of the following properties.

* Its entries are positive and decreasing in the weak sense.
* The gap at i is strictly positive exactly when i belongs to S. All other adjacent entries are equal.
* Both real 3×3 pencils are positive definite.
* The proposed weighted gap bound fails strictly.

Starting with a strict separator, add the indicator of S to a sufficiently large multiple of its gap weights. Compactness of the normalized parameter sphere gives a finite adjustment to the constant term. A direct scaling argument turns strict bounds on unit triples into positive definiteness.

The theorem `strict_iff` therefore allows one to test the full inequality on the spectra with exactly those gaps and positive definite pencils. These spectra are unnormalized. A strict violation by an arbitrary list alone does not exhibit a quantum counterexample.

Run `bash replay.sh` from this directory in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
