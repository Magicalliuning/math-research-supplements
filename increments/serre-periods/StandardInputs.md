# Three inputs for the rational list formulation

The [checked conditional theorem](wang/SerreUniformity/StandardInputs.lean) has the exact quantified conclusion in the [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). It requires the following inputs.

1. Geometric uniformity over the rationals with a common threshold. The signature follows [Luke Sernau's rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) of the work of Alpöge, Anonymous and Claude.
2. The [monic modular polynomial statement](wang/SerreUniformity/MonicInput.lean), matching the product theorem in [Frankie Wang's source](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/ModularForms/ModularPolynomial/Monic.lean).
3. The integer predicate [TwoReducedForms](combined/SerreUniformity/PrimeFormBound.lean). For a prime d greater than 324 congruent to three modulo eight, it asks for two different reduced positive integral forms of discriminant -d. The class number one classification and the form-count formula are relevant here.

The normalized integral numerator is now proved in this environment by [importing Wang's expansion](wang/SerreUniformity/NumeratorInput.lean). The [two graph identities](Division.md) follow by evaluating the one division equation at two points. See [the orbit criterion](Neighbors.md), [norm descent](Descent.md), [discriminant sieve](Sieve.md) and [thirteen cases](Thirteen.md) for the other steps.

## What was checked

Lean 4.36.0 checked the local modules using cached dependencies. The direct checks of `numerator_input` and `uniformity_of_standard_inputs` returned only `propext`, `Classical.choice` and `Quot.sound`. The three theorem inputs remain explicit. There is no claim here of a compiled unconditional proof, a new solution of the mathematical uniformity question, or a result with threshold 37.

The external source files in the recipe are by Frankie Wang, Copyright 2026, [Apache 2.0](LICENSE-Apache-2.0). The original checkout uses Lean 4.35.0. The preparation script makes a separate 4.36.0 subset with two changes. It omits a standalone level-two example, and proves the coefficient comparison for Δ/q by comparing the difference of the two series to the zero modular form. These changes preserve the theorem statements used by this reduction.

## Reproduction

Use the external checkout at [a5e0361](https://github.com/WangFrankie/BakerHeegnerStark/tree/a5e0361558db4d74736ca5965c1d8836eb62705e). From this directory run `python3 wang/prepare-numerator.py /path/to/BakerHeegnerStark /new/output`. Set `WANG_SUBSET` to the absolute output directory. Use the pinned Arithmetic environment with the external imports of CMReduction already built and the sibling numerical directory available. Run [replay-inputs.sh](replay-inputs.sh) for the local chain. The prepared external sources were compared with the checked inputs. The combined shell script was syntax-checked only.
