# A quadratic-mean combination of prefix tests

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof and verification. The two pencils are [Hildebrand's tests](https://arxiv.org/abs/quant-ph/0502170). Compare the spectral duality in [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901) and the projection bounds of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

[The preceding construction](../pencil-lists/README.md) uses two triples with a combined squared length of one. [ListCollapse.lean](ListCollapse.lean) shows that the dominated lists form a convex set for every set of allowed gaps. For a single pencil take triples p,q with weights a,b ≥ 0, then form

    uᵢ = √(a pᵢ² + b qᵢ²).

The squared length is additive with those weights. For every cross term, uᵢuⱼ ≥ a pᵢpⱼ + b qᵢqⱼ. Each step spectrum has nonnegative differences in front of these cross terms in the negative half of the Hildebrand quadratic form. Thus u dominates both triples' weighted sum simultaneously at all eight prefixes.

* `charge_rms` proves the pointwise domination, allowing signed inputs.
* `envelope_convex` combines certificates while preserving the two-triple format.
* `positive_pair` removes signs from the two triples.
* `one_triple` combines the two pencil contributions when the sixth gap is absent. This is the tie x₆ = x₇ in descending one-based notation and excludes index 5 in Lean.

These statements concern lists already dominated by such a pair. They do not assert that every block-positive spectrum admits the certificate.

Run `bash replay.sh` in this directory from a full repository checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on LEAN_PATH with its dependencies. See [verification.txt](verification.txt) for author-side replay and axiom checks.
