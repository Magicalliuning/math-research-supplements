# Periods, quadratic forms and Serre uniformity

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68) excludes thirteen rational values of j. The geometric [uniformity theorem over Q](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) excludes complex multiplication defined by a period lattice. The mathematical uniformity result belongs to Alpöge, Anonymous and Claude, with the latter Lean formulation by Luke Sernau. See the [independent verification](https://math.mit.edu/~drew/abc-lean/). This project studies the difference between those two input predicates.

## What the reduction proves

For a CM curve over Q, normalize the given lattice by its second period, choosing the sign of the first so that the ratio lies in the upper half-plane. The scaling identities for the Eisenstein sums of weights four and six and the relation for the discriminant identify the modular invariant with the curve's invariant. Writing the images of the two periods under a nonintegral multiplier in lattice coordinates yields an integral quadratic relation. Remove its content and choose the leading coefficient positive.

A representative can be chosen in the closed fundamental domain. The proof uses uniqueness of the period lattice after a change of variables to recover a multiplier at that representative. The real and imaginary parts of the relation imply the reduction inequalities. In particular the argument does not require a separate formula for the change of the content under basis transformations.

The conclusion of `uniformity_of_classification` is the full quantified type from Formal Conjectures. It has two explicit inputs, geometric uniformity with any common threshold and the classification of rational values on reduced primitive forms. The geometric input matches Sernau's type with the threshold specialized to $2^{2^{145}}$. This module imports the geometric definitions and the uniformization lemmas. It does not build or apply the large-image theorem. The classification input remains to be supplied.

## Scope and reproduction

Use Lean 4.36.0 and the pinned Arithmetic dependency in `lakefile.toml`. A Lake reproduction can target `lake build SerreUniformity.CMReduction`. The recorded check used Lean directly with cached dependencies, including the earlier D01 Statement and SmallDiscriminants modules. See NOTICE for attribution. The [numerical certificates](../serre-uniformity) use Mathlib alone.

The direct Lean run succeeded. The axiom checks for the primitive quadratic extraction, the final conditional implication and the two previously compiled arithmetic lemmas all reported only `propext`, `Classical.choice` and `Quot.sound`. There were style suggestions for sequencing tactics and for `haveI`. The Lake build recipe has not been independently replayed.
