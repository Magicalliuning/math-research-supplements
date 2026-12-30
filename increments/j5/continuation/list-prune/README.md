# Removing redundant positions in simultaneous list tests

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, formalization and checks. This is a consequence of the [ordered two-triple representation](../list-ordered/README.md) for the [Hildebrand pencils](https://arxiv.org/abs/quant-ph/0502170). No priority claim is made.

[ListPrune.lean](ListPrune.lean) verifies the following coordinate order of the scores F of every nonnegative decreasing triple, **for both middle orders**, with one-based numbering.

    F₈ ≤ F₇ ≤ F₁ ≤ F₅ ≤ F₂ ≤ F₄ ≤ F₃
              F₇ ≤ F₆ ≤ F₅

A bound bᵢ may be omitted if some retained position j satisfies bᵢ ≤ bⱼ and Fⱼ ≤ Fᵢ. The theorem `restrict_iff` handles any number of such omissions simultaneously. It uses the same two triples throughout.

For example, if b₃ and b₄ are both at most b₂, both positions 3 and 4 may be omitted. This condition holds for negative prefixes of increasing spectra with at most two negative entries. If b₃ ≤ b₄, position 3 can be dropped by retaining 4. No further assumption of realizability is needed for these list implications.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. The proof uses the deprecated name `Set.mem_setOf` at this pin. See [verification.txt](verification.txt) for author checks.
