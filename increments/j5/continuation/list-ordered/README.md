# Ordered triples for the two-pencil criterion

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and verification. This refines the [exact two-triple criterion](../list-dual/README.md). The pencils come from [Hildebrand](https://arxiv.org/abs/quant-ph/0502170). See [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901) for general semidefinite duality.

[ListOrdered.lean](ListOrdered.lean) proves that sorting each nonnegative triple into decreasing order preserves its squared length and can only improve every prefix bound for both pencil orders. The proof considers adjacent inversions.

* `ordered_dual` gives two decreasing nonnegative triples of combined squared length one, assigned respectively to the two Hildebrand orders. For every subset of permitted gaps this is equivalent to the original all-spectra inequality on that subset.
* `ordered_best` allows both triples to choose their better order. Each triple fixes a single order for the entire list because only the sixth prefix can change.

The conclusion concerns feasibility of a proposed real prefix list. It still takes a further argument to certify every block-positive witness.

Run `bash replay.sh` here from a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on LEAN_PATH with dependencies. See [verification.txt](verification.txt) for author checks.
