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

## Gamma values and Fermat curves

The unconditional part constructs a smooth affine chart with equations
`X^m + Y^m = 1` and `Y Z = 1`. Its Jacobian minor `m Y^m` is a unit. The path has
`X = 2^(-1/m) s` for 0 ≤ s ≤ 1. The other coordinate stays positive, so this path requires no derivative at a singular endpoint. Symmetry of the beta integral supplies the other half. For all integers m ≥ 2 this gives membership of B(1/m,1/m) in the curve-period field. The specializations give Γ(1/4)^4 and Γ(1/3)^3 in the same field.

The bounds 8 and 6 then follow under the explicit real curve-period exponent premise. The proof transports approximations to powers and treats rational elements separately. See [OpenAI's solution module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean) and [Sutherland's checks](https://math.mit.edu/~drew/leopoldt/#CurvePeriodApproximation). [Sean Litsey](https://hexagonmath.org/pdf/2612.01831v1) gives the more general 2q bound for denominator q. The present contribution is a downstream Lean formalization. It makes no numerical record claim.

[Doubling.lean](F382/Doubling.lean) makes the propagation explicit. If Γ(1/m)^m belongs to the field for m > 0, then Γ(1/(2m))^(2m) does too. Raise B(1/(2m),1/(2m)) to the mth power and multiply by Γ(1/m)^m. Starting with 2 or 3 gives the exponent bound 2q for q = 2·2^k or 3·2^k and k ≥ 0, conditional on the same period result.

## Six statement comparisons

[B06.lean](B06.lean) compares the five odd zeta claims and Zagier's dimension formula from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures) and [OpenAI's MixedTate solution modules](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate). Each side lives in its own namespace. The five zeta comparisons are definitional. For the dimension formula the proof identifies the inner finite sums, the series on lists, the admissible indices, the spanned subspaces, and the recurrence at every weight, including weights 0 and 1.

These equivalences check the statements alone. OpenAI supplied the actual proofs. [Andrew V. Sutherland's checks](https://math.mit.edu/~drew/leopoldt/) cover both challenges. [Issue 10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) already lists all six. No new solution or priority is claimed.

## Gudermann pairs

[Jesse D. Wei and Guo Wei, §6](https://arxiv.org/html/2612.03572v1#S6) study positive real y, x = arctan(sinh y) and zᵣ = −y(π/2)^(2r). Under the explicit Schanuel bound, if x is algebraic then π, y and exp y are algebraically independent over ℚ, and y is transcendental over ℚ(π). The proof uses ix, y and iπ. The formula for exp(ix) puts it in the field generated by i and exp y.

For r ≥ 1 the possible algebraic/transcendental patterns of (x,y,zᵣ) are ATT, TAT, TTA and TTT. The four alternatives are disjoint by their stated truth values. The mean-point corollary takes the moment identity as a hypothesis. The integral representation and existence of a mean point are outside this calculation.

[Consequences.lean](GudermannPairs/Consequences.lean) identifies the algebraic scaled values with the real parametrization in Proposition 6.16 and proves at most one index works for a fixed pair. It also covers gd(π). [ExpExample.lean](GudermannPairs/ExpExample.lean) proves transcendence of gd(e) from the three inputs ix, e and 1. [ExponentialInputs.lean](ExponentialInputs.lean) checks the two upstream exponential statement types.

## Independent checks of the two MixedTate proof exports

For each of [ZagierMZV](https://math.mit.edu/~drew/leopoldt/#ZagierMZV) and [RiemannZetaValues](https://math.mit.edu/~drew/leopoldt/#RiemannZetaValues), we downloaded the challenge and solution exports, checked both uncompressed SHA-256 hashes, and ran Nanoda 0.4.17 from Lean 4.36.0 on the **solution** export. Nanoda printed the requested statements and accepted 135,463 and 135,402 declarations respectively, with no errors. The exports overlap. The counts must not be added as distinct declarations. The only permitted axioms were `propext`, `Classical.choice`, and `Quot.sound`.

[export-results.json](export-results.json) records the executable digest, source hashes, target names and exit codes. To reproduce a check, get the two .ndjson.zst files at the linked page, decompress them, compare the SHA-256 of each .ndjson file with the receipt, and run the bundled `nanoda_bin` with a JSON config. Use the solution path for `export_file_path`, the receipt's target array for `pp_declars`, its axiom array for `permitted_axioms`, and enable `nat_extension`, `string_extension`, `unpermitted_axiom_hard_error`, `print_success_message` and `pp_to_stdout`. Set `pp_options.proofs` to false.

This is a separate type check of published proof terms. The challenge-to-solution comparison reports come from Sutherland. We did not run a new build of all OpenAI modules. The other three upstream challenges are covered here by statement checks and inspection of the published reports.

[source-checks.json](source-checks.json) lists the hashes of the downstream files checked with Lean 4.34.1 and the declarations inspected with `#print axioms`. A premise that appears in a theorem type remains a premise even when the only reported axioms are standard.
