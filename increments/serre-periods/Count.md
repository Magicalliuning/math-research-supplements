# Serre uniformity from the class-number-one and geometric statements

[ClassReduction.lean](wang/SerreUniformity/ClassReduction.lean) is an implication with two external theorem arguments. The conclusion is the original [formal conjecture](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). The two inputs have the following sources.

* The geometric theorem uses the period-lattice condition from [Sernau's version](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) of the work of Alpöge, Anonymous and Claude.
* The class number input is [Frankie Wang's statement](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/Statement.lean). The reduction imports the statement. The proof in the separate [classification file](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/ClassNumberOne/Classification.lean) is not imported here.

For a prime $d>324$ congruent to three modulo eight, $-d$ is the field discriminant. The classification rules out class number one. The [counting theorem](https://github.com/WangFrankie/QuadraticNumberFields/blob/a458ae67e9a10e91355afaebfdd55ecbceebc4bc/FormClassGroup/ClassGroup/ClassNumber.lean) gives at least two distinct reduced primitive forms. Their triples meet the input of [the checked modular-polynomial reduction](Monic.md). This yields the rational CM list before any geometric uniformity input is used.

## Reproduction

Use a checkout of each external repository at the revisions linked above. Their sources are copyright 2026 Frankie Wang and contributors, Apache 2.0. Both are originally Lean 4.35.0 projects. The scripts work in separate fresh directories.

1. Prepare the 28-module modular-polynomial subset as described in [Monic.md](Monic.md).
2. Run `python3 wang/prepare-count.py /path/to/BakerHeegnerStark /path/to/QuadraticNumberFields /new/count-output`. This creates the 66 external modules used for the class number formula and the classification statement, with their licenses. The Lean 4.36.0 changes derive a finite-quotient instance from an existing finite module hypothesis and pass the coefficient explicitly to the polynomial degree lemma.
3. With `WANG_SUBSET`, `LEAN_PATH` and the sibling directory as above, set `COUNT_SUBSET` to the absolute count-output path and run [replay-count.sh](replay-count.sh).

Both class-group inverse laws, the counting formula and the local reduction compiled in the isolated 4.36.0 environment. All 66 prepared external sources matched the execution copy. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `forms_of_classification`, `rational_cm_of_classification` and `of_classification_and_geometric`. Individual checks used cached dependencies. The combined script was syntax-checked only. The implication does not certify either of its two external arguments.
