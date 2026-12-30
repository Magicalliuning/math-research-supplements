# Good-place data for every elliptic curve

[Tate.lean](Tate.lean) uses the [Tate-module construction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/TateModule.lean) and [purity theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/Purity.lean) of constantterm/gln, under Apache-2.0. The cardinality argument is adapted from [InducedPrime](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/HeckeAlgebras/Congruences/InducedPrime.lean#L6-L15).

For an elliptic curve over a number field of type `Type` and any rational prime ℓ, `tate_data` constructs the data in [Good.lean](Good.lean). It uses the dual Tate representation. At good places away from ℓ, the reversed rational polynomial evaluates to the local denominator from Mathlib's `WeierstrassCurve.localPolynomial`. No gln global continuation hypothesis is used in this construction.

Use the toolchain and paths from [Good.md](Good.md) and the pinned gln checkout. Make the compiled gln module `Reciprocity.FontaineMazur.EllipticCurves.Purity` and its dependencies available on the same Lean search path as the statement module. Run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Tate.olean" Tate.lean`.
