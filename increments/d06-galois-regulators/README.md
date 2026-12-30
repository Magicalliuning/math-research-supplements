# Galois regulators and the embedded real subfield

Liuning Peng (Magicalliuning), with AI-assisted Lean development and checks, 30 December 2026.

## Statements

Let K and D be finite Galois extensions of the rationals inside ℂ. Write K⁺ = K ∩ ℝ for the real part in the given embedding, r(K) for the unit rank, and R(K) for Mathlib’s Dirichlet regulator.

* R(K), R(D) are algebraically independent over ℚ exactly when both unit ranks are positive and K⁺ ≠ D⁺.
* Without any rank condition, K⁺ ≠ D⁺ is equivalent to transcendence of R(K)/R(D), and also to irrationality of this ratio. If K⁺ = D⁺ the quotient is rational even without the logarithm theorem.

These statements specialize [Iizuka and Konomi, Theorem 1.1 and Corollary 1.3](https://arxiv.org/html/2611.41051v1). Their paper assumes a weak Schanuel conjecture for positive real algebraic numbers. [OpenAI's subsequent application to ordinary regulators](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L6315-L6340) explicitly gives the unconditional pair deduction. The more general [regulator relations project](https://github.com/WillyNilsson/regulator-relations-lean/tree/edcc9dbddb74cb4f6e9416616481cc9e4a20f2be/Proof) supplies the formal rank and quotient tests. This supplement contributes a direct Lean specialization, with no claim of mathematical priority.

## Proof

1. In `RealRows.lean` we evaluate the rational trace of the regulator action. It is r(K) on the subgroup fixing K⁺ and −1 everywhere else. To see the first value, an embedding fixing K⁺ preserves the sum and product of each conjugate pair. This preserves absolute values at every place. For the second, normality makes the image of every embedding of K equal to K. Moving a real element prevents both the embedding and its conjugate from fixing that image pointwise.
2. In `Separation.lean`, the subgroup recovers K⁺ by Galois correspondence. Equal real parts give equal rows since each has mean zero. A positive-rank row is positive at the identity and attains −1. Two such rows can only be proportional when they are equal.
3. `Pair.lean` and `Ratio.lean` apply the rank and quotient tests. The scalar extension from ℚ to algebraic numbers and the embedding of ℝ into ℂ are made explicit. The only remaining transcendence input in these modules is `RegulatorRelations.LogarithmTheorem`.
4. `Unconditional.lean` applies F382 at universe zero. None of the resulting pair statements has a logarithm hypothesis.

## Reproduction

Use Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Fetch the [regulator library](https://github.com/WillyNilsson/regulator-relations-lean) separately at `edcc9dbddb74cb4f6e9416616481cc9e4a20f2be`. Its notice credits Willy Nilsson with direction and ChatGPT/Codex with the mathematics and formalization. Set `PROOF` to its absolute `Proof` directory and `LEAN_PATH` to the Mathlib and package build directories. The script checks the three input file hashes, uses a fresh output directory and runs Lean serially.

### Replaying the logarithm input

The checked file imports a proof-only module, `CheckedLogarithms`. Its input is the public [MIT solution export](https://math.mit.edu/~drew/schanuel/exports/ComplexLogarithms.solution.ndjson.zst) for [ComplexLogarithms](https://math.mit.edu/~drew/schanuel/), built from [OpenAI F382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean). Download and decompress it outside the repository. The script checks the SHA-256 digest of the uncompressed solution. The proof importer uses [lean4export's parser](https://github.com/leanprover/lean4export/blob/076e8e57707e813375e8f9da8bf989799ace9680/Export/Parse.lean) and Lean 4.34.1's kernel replay. It starts with Mathlib, rejects new axioms and primitive quotients, rejects unsafe or partial additions, and replays the remaining new declarations before writing the module. No challenge file is imported.

Choose the following commands with a clean Mathlib build on the Lean search path. The first route uses the exported proofs. The second route uses the ordinary source module with the same theorem name.

```sh
# Preload LEAN_PATH and PROOF as above.
export SOLUTION=/absolute/path/to/ComplexLogarithms.solution.ndjson
export PARSER_ROOT=/absolute/path/to/lean4export
bash check-logarithms.sh
# Use the last printed path.
LOGDIR=/absolute/path/to/output bash check.sh export

# Optional route through a build of the pinned OpenAI sources.
OAI_LIB=/absolute/path/to/lib/lean bash check.sh source
```

With only the regulator library and Mathlib available, `bash check.sh core` checks the reductions, leaving the logarithm hypothesis explicit.

### Verification boundaries

On Linux, the solution parser read 134,166 declarations. Lean 4.34.1 kernel replay accepted the 21,958 declarations absent from the existing Mathlib environment. The import and replay executable ran in 18 min 40 s with peak RSS 7,931,788 KiB. This is a replay against a prebuilt Mathlib, with the submitted regulator modules compiled from source. The 857-module F382 source build and a fresh replay of all of Mathlib were not performed here. The alternative source-import route is provided for reproducibility and has not been run in this check. No upstream source files or compiled proof objects are redistributed here.
### Scope of the check

The Mathlib source tree, umbrella module, manifest and toolchain matched the pinned revision. The existing dependency binaries were reused. The accompanying audit records the actual theorem types and their axiom reports. The Lean proof is an application of published results. There is no corresponding Left to Solve target or parent reduction in the catalog searches. The [official proof checker](https://lefttosolve.com/math.txt) requires a designated statement and restricts additional imports to Mathlib, whereas these files use the separate regulator library and the OpenAI theorem.

The [axiom audit](audit.txt) covers F382, the pair equivalence and both quotient criteria. All four depend only on `propext`, `Classical.choice` and `Quot.sound`. The [replay excerpt](replay.txt) records the upstream solution digest and Lean version.
