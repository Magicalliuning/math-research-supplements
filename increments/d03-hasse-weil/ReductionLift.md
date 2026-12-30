# Lifting Frobenius through nonsingular reduction

[ReductionLift.lean](ReductionLift.lean) compares the Galois image of a torsion point of the subgroup of nonsingular reduction with its predicted multiple. The multiple is already in that subgroup. The [nodal law](NodeAction.md) proves equality after reduction. The difference lies in the kernel of reduction, which has no nonzero torsion of the specified order. The proof only uses reduction of points where it is defined.

The comparison of the two valuation rings and the coordinate calculation adapt the local arguments of the Apache-2.0 gln [GoodReduction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/GoodReduction.lean) module to the subgroup of nonsingular reduction.

After [PointTower](PointTower.md) and [NodeAction](NodeAction.md), run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/ReductionLift.olean" ReductionLift.lean`.
