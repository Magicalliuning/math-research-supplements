# One global premise for both Hasse–Weil continuation statements

[Global.lean](Global.lean) assumes [FontaineMazurTheory.HasseWeilWithTrueFactors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Statement.lean#L17). With that input, one function is analytic and meromorphic throughout the plane and agrees with Mathlib's elliptic L-series on Re s > 3/2, with the number field in any universe.

The analytic implication uses no local hypotheses beyond ellipticity. The two auxiliary primes are 2 and 3. The covariant cyclotomic twist, smooth-reduction argument, and allowance for excess local roots together replace the earlier assumption on bad-place Frobenius. The formal global proof in the separate gln [Parameters module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Conclusions/Parameters.lean) is outside the replay of this implication.

Use the [4.34.1 replay environment](Replay.md) with its output directory on LEAN_PATH. Then compile the following modules in order.

```sh
for module in Periods Lines Excess OneVector Cyclotomic Twist Covariant PointTower Tangent NodeAction ReductionLift LocalLine Global; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$module.olean" "$module.lean" || exit 1
done
```
