# From division points to a vector

[PointTower.lean](PointTower.lean) starts with an additive group whose ℓ-torsion has cardinality ℓ and on which multiplication by ℓ is surjective. It constructs a compatible division sequence with nonzero first positive level. The residue compactness and Tate-basis lemmas of [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Local/Periods/TateCurve/Basis.lean) realize the sequence as one vector in a given integral Tate basis.

For a curve, if inertia fixes the sequence and Frobenius multiplies it by the signed norm, the same holds for the vector. These are conditional statements about the sequence and do not assume a global analytic theorem.

After [Replay.md](Replay.md), run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/PointTower.olean" PointTower.lean` in that environment.
