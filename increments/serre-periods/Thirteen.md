# Integral values on thirteen discriminants

The proof in [Principal.lean](combined/SerreUniformity/Principal.lean) uses the already checked reduced-form lemma to force the leading coefficient to be one. It evaluates the two elliptic fixed points using the modular transformations of the weight-four and weight-six Eisenstein series. For the other eleven discriminants it computes the signed real Fourier parameter and invokes the [integer rounding theorem](../serre-uniformity/SerreUniformity/IntegralTable.lean).

The unconditional result `reduced_integral_value` concerns **an integer value of j on a reduced primitive form whose discriminant is already on the list**. Determining which forms have rational j remains a separate question.

[IntegralReduction.lean](SerreUniformity/IntegralReduction.lean) reduces integrality to a specific modular polynomial input. Scale a quadratic point by its leading coefficient. Translate the resulting monic point by a large integer so that four times its norm lies strictly between consecutive squares. Its invariant is integral by the unit leading coefficient of the diagonal specialization. A monic equation along the division branch then descends integrality to the original point. The modular equations are explicit hypotheses here. See the related [modular polynomial formalization by Frankie Wang](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/ModularForms/ModularPolynomial/Monic.lean), in a different Lean version.

[PrimeLeading.lean](SerreUniformity/PrimeLeading.lean) shows that the small-form obstruction already forces the leading coefficient to be one for all reduced forms of prime absolute discriminant greater than 28.

These three modules passed direct Lean 4.36.0 checks. The reported axiom sets of their main implications contained only `propext`, `Classical.choice` and `Quot.sound`. Run [replay-thirteen.sh](replay-thirteen.sh) with the adjacent numerical directory and the pinned Arithmetic environment. The script is a reproduction recipe. Only the individual module checks have been run.
