# Cyclotomic action of residue powers

[Cyclotomic.lean](Cyclotomic.lean) proves that if an automorphism of an algebraic closure of a number field acts as the q-th power modulo a maximal ideal away from ℓ, its ℓ-adic cyclotomic character has value q. In particular inertia acts trivially. The proof specializes primitive roots of unity via the integral cyclotomic polynomial and checks all ℓ-power quotients of the character. No global continuation hypothesis is involved.

This lemma is used to twist the covariant Tate representation by the inverse cyclotomic character. It is independent of the scalar-action and eigenvector hypotheses of the other files.

Use [the Lean 4.34.1 environment](Replay.md) with Good.olean available, and run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Cyclotomic.olean" Cyclotomic.lean`.
