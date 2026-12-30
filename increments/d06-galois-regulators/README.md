# Galois regulators and real subfields

Liuning Peng (Magicalliuning), with AI-assisted Lean development and checks. 30 December 2026.

For a number field K Galois over the rationals inside the complex numbers, fix a number field L containing its conjugates. For any embedding of L in the complex numbers, the rational trace in [Nilsson's regulator criterion](https://github.com/WillyNilsson/regulator-relations-lean/tree/edcc9dbddb74cb4f6e9416616481cc9e4a20f2be/Proof) takes only two possible values.

* If the embedding fixes every element of K ∩ ℝ, the trace is the unit rank of K.
* Otherwise the trace is −1.

The first case follows because the sum and product of a conjugate pair are fixed, so each absolute value is preserved. In the second case normality implies every embedding of K has image K. Neither the embedding of L nor its conjugate can fix that image pointwise. Both fixed counts vanish.

This specializes a known method to the real part in the chosen embedding. The mathematical pair criterion appears in [Iizuka and Konomi, Theorem 1.1](https://arxiv.org/html/2611.41051v1) under a logarithm hypothesis. [OpenAI's subsequent application to ordinary regulators](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L6315-L6340) gives the unconditional deduction. This supplement makes no priority claim.

## Dependencies

The project uses Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Fetch Nilsson's project separately at `edcc9dbddb74cb4f6e9416616481cc9e4a20f2be`. Its notice credits Willy Nilsson with direction and ChatGPT/Codex with the mathematical and formal work. No source from that repository is redistributed here.

Set `PROOF` to the absolute path of its `Proof` subdirectory. Set `LEAN_PATH` to the Mathlib and package build directories at the pinned revision. Run `bash check.sh` in this directory. The script uses a fresh output directory and serial checking.

## Checked scope

The row formula in `src/RealRows.lean` has no transcendence hypothesis. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `trace_formula` and both key lemmas in `src/RowAudit.lean`. The three imported regulator modules were checked from source against an existing Mathlib build. This stage does not assert a checked application of F382.

## Pair and family reductions

In `src/Separation.lean` the row recovers the subgroup fixing K ∩ ℝ. Conversely, equality of real parts gives equality of the two rows because each has mean zero. A positive-rank row is positive at the identity and attains −1. Proportional positive-rank rows must therefore be equal.

In `src/Pair.lean`, `family_test` reduces joint algebraic independence to linear independence of these rational rows for a finite family inside a common Galois extension. The pair specialization `pair_of_logarithms` gives the exact equivalence from Theorem 1.1 with one explicit premise, `RegulatorRelations.LogarithmTheorem`. This is the universe-zero complex-logarithm statement of [OpenAI F382](https://math.mit.edu/~drew/schanuel/). It is stronger than the positive-real logarithm premise used in the original paper.

The Lean audit in `src/CoreAudit.lean` reports only the three standard axioms for both reductions and the real-part comparison lemmas. The premise is an argument of the two reductions and remains visible in their types.

## Quotient criterion

`src/Ratio.lean` proves the rationality implication for equal real parts with no logarithm premise. The converse uses the same explicit input as the pair reduction. Both the irrationality and transcendence criteria apply to rank-zero cases. `src/RatioAudit.lean` checks the three signatures and their axiom lists.
