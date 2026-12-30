# Signed lines from smooth reduction

[LocalLine.lean](LocalLine.lean) works with the minimal model over the valuation ring of a finite place. It uses the [smooth-subgroup torsion theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/TameConductor.lean#L38-L78) from constantterm/gln to construct compatible division points. Inertia fixes them and the [reduction lift](ReductionLift.md) computes their Frobenius action. The [coordinate lemma](PointTower.md) recovers a single nonzero vector in the given Tate basis.

This construction uses no continuation hypothesis. It gives the input to [Covariant](Covariant.md) at every rational auxiliary prime, over a number field in Type 0.

After ReductionLift and Covariant, run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/LocalLine.olean" LocalLine.lean`.
