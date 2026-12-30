# Tangent directions and the signed Euler factor

[Tangent.lean](Tangent.lean) uses the nodal model and [point count](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/LocalPolynomial.lean) of constantterm/gln. For the local polynomial 1 − δX with |δ| = 1 it distinguishes the two roots of the tangent quadratic in the algebraic closure. Positive sign means that Frobenius fixes both roots, negative sign that Frobenius exchanges them. The proof uses no division by 2.

After [Replay.md](Replay.md), run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Tangent.olean" Tangent.lean`.
