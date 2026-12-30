# Lean reductions from OpenAI family 382

This directory separates the previously published mathematics from the downstream formalizations. The files were developed with AI assistance in Liuning Peng's project. The theorem arguments in `F382.Upstream` are explicit. They have no local proof axiom.

## Exponential results

| Source | Checked implication | Attribution |
| --- | --- | --- |
| [MO 503219](https://mathoverflow.net/questions/503219) | Four exponentials implies nonvanishing for every real t, with exactly three terms. | DesmondMiles, [answer by GH from MO](https://mathoverflow.net/a/503261) |
| [MO 516043](https://mathoverflow.net/questions/516043) | Schanuel rules out equal sums for disjoint nonempty finite sets of positive integers, with exponent −√2. | Euro Vidal Sampaio, [comment by Will Sawin](https://mathoverflow.net/questions/516043#comment1348829_516043) |
| [Hilbert 7](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/HilbertProblems/7.lean) | Schanuel implies both the all-logarithms complex version and the positive-base real version. | Aleksandr Gelfond and Theodor Schneider, 1934 |

For MO 516043 the proof clears denominators in a putative linear relation among prime logarithms and their multiples by −√2. The real Gelfond–Schneider implication rules out a nontrivial rational power relation. Unique factorization then gives zero coefficients. This justifies the independence needed before applying Schanuel to the full tuple.

## Verification boundary

`ExpCheck.lean` checks the conclusions against the types in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures), with negation for 516043. The inputs follow [Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) and [FourExponentials](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean). Andrew V. Sutherland published [independent checks of those OpenAI results](https://math.mit.edu/~drew/schanuel/), including a note on the supplementary single-process kernel run that exhausted memory. We checked the downstream Lean source separately. We have not rebuilt the full OpenAI dependency graph or submitted these conditional files as unconditional solutions.

Use Lean 4.34.1 and the Mathlib revision in the Lake file. In a fresh checkout run `lake update`, `lake exe cache get`, then `bash replay.sh`. The script compiles these sources serially in a temporary directory using the dependency path supplied by Lake.

## Upstream checks

[PeriodComparison.lean](F382/PeriodComparison.lean) proves equality of the iterated integrals by induction on the list of forms. This identifies the generated fields and then the exponent statements. The second definition is extracted from the published [OpenAI solution module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean).

Run `python3 verify_refs.py > current.json` and compare it with [reference-hashes.json](reference-hashes.json) to check the pinned external evidence. The script checks agreement of each of the five OpenAI challenge files with the copy used by MIT. It checks the named solution declarations against the published verified comparison reports and the axiom sets for all nine targets. This reads the reports without recompiling the OpenAI proofs.
