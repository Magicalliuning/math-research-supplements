# Euler product and conditional meromorphic continuation

[Product.lean](Product.lean) treats elliptic curves over number fields of type `Type`. It uses the actual Mathlib local polynomials and Dirichlet series. `euler_product` gives the full product on Re z > 3/2. The proof pads the reciprocal roots with zeros and uses a geometric majorant to pass from stabilized coefficients of finite products to the analytic Euler product.

`meromorphic_of_global` requires the global gln hypothesis `FontaineMazurTheory.HasseWeilWithTrueFactors`. With that input it gives a meromorphic function matching the original L-series on Re z > 3/2. The argument does not compare the inertia polynomials at bad places. It does not establish entire continuation.

The proof uses [EulerProduct](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/EllipticCurves/TotallyRealModularity/EulerProduct.lean) and [Places](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/LFunctions/DirichletSeriesPositivity/Places.lean), adapting estimates from [GoodModelTransport](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/EllipticCurves/TotallyRealModularity/GoodModelTransport.lean#L396-L492), all in constantterm/gln under Apache-2.0. The earlier field-transport module is used only for its unconditional residue-cardinality lemma.

Prepare [Tate](Tate.md) and [Incomplete](Incomplete.md) and the two gln modules above. With their compiled files on LEAN_PATH, run the following from the directory containing Product.lean.

```sh
lean -j1 -o "$out/FieldTransportPureCheck.olean" earlier/FieldTransportPureCheck.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Product.lean
```
