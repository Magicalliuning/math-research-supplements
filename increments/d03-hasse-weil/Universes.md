# Arbitrary number fields

[Universes.lean](Universes.lean) finishes the field-transport argument of the earlier D03 draft. It uses the original [unramified base-change lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/UnramifiedBaseChange.lean) in constantterm/gln to discharge the local polynomial condition in [FieldTransportPureCheck](earlier/FieldTransportPureCheck.lean).

The resulting transport of the L-series is unconditional. The meromorphic continuation conclusion for a number field of any universe still assumes `FontaineMazurTheory.HasseWeilWithTrueFactors`. It uses the unmodified Mathlib `WeierstrassCurve.LSeries` and the same meromorphic and half-plane conditions as the Formal Conjectures question. This Lean 4.34.1 result is separate from the pinned Left to Solve branch.

With the Lean environment from [Product.md](Product.md), generate Product.olean, then run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Universes.lean`.
