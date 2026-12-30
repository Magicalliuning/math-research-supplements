# Comparison at all good places

[Good.lean](Good.lean) works over a number field in Type 0. Its input `GoodData` consists of a continuous two-dimensional representation, a finite exceptional set S and pure integral Frobenius polynomials outside S, with their reversed evaluations giving the prescribed Euler denominators there.

* `lift_frobenius` lifts the residue Frobenius to the stabilizer of a prime in the algebraic closure. This makes the universal condition on inertia characteristic polynomials nonvacuous.
* `reverse_local` expresses the reversed evaluation of a monic polynomial as a product over its roots, with multiplicity.
* `GoodData.factor_at_good` compares the inverse local Euler factors at every place outside S. At these places inertia fixes the whole vector space.
* `GoodData.realizes` reduces the remaining comparison to places in S that do not lie over the auxiliary prime.

The proof adapts the Frobenius and restriction arguments from [Places](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Places.lean#L47-L75) and [Mackey](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Mackey.lean#L31-L33) in constantterm/gln (Apache-2.0). It specializes to the algebraic closure, works directly with Mathlib's profinite surjectivity theorem, and uses only the original global statement module through TrueFactors.

To replay, follow [TrueFactors.md](TrueFactors.md), generating the last olean with `-o "$out/TrueFactors.olean"`. Then run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Good.olean" Good.lean`. No global continuation or existence of the arithmetic system is asserted here.
