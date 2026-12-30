# Combining the reductions

[ArithmeticBridge.lean](combined/SerreUniformity/ArithmeticBridge.lean) combines the period normalization, the thirteen integral cases, the discriminant sieve and the reduction to modular equations. Its conclusion has the quantifiers and definitions of [SerreUniformity.serre_uniformity](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). Four inputs are explicit.

1. Geometric uniformity with some common bound. The signature is specialized from [Sernau's rewriting](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) of Alpöge, Anonymous and Claude. This work checked the definitions and the implication with that input. The large-image proof itself was not recompiled.
2. Division equations for the modular invariant, monic in the second variable, with unit leading coefficient on the diagonal at nonsquare levels.
3. Exclusion of small prime powers represented primitively in a discriminant supporting an integral singular modulus. See [the sieve](Sieve.md).
4. A bound of 324 on prime absolute discriminants congruent to 3 modulo 8 supporting such a value.

The last three imply the classification used by [CMReduction.lean](SerreUniformity/CMReduction.lean). No implication in this directory claims the four inputs jointly. For direct compilation use [replay-bridge.sh](replay-bridge.sh) with the pinned Arithmetic environment and the sibling numerical project.

The direct Lean 4.36.0 run of `uniformity_of_arithmetic` succeeded, with `propext`, `Classical.choice` and `Quot.sound` as the only reported axioms. The combined script was syntax-checked. No fresh build of the entire upstream project is claimed.
