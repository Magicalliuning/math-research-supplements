# The signed Frobenius law on a nodal cubic

[NodeAction.lean](NodeAction.lean) uses the smooth-point group of a Weierstrass cubic with zero discriminant over a finite field of size q. When the Euler factor is 1 − δX and |δ| = 1, the q-power Frobenius acts by integer multiplication by δq over an algebraically closed extension.

After a translation and a change of slope, the explicit multiplicative coordinate is 1 + d x/y. Its product formula uses the Apache-2.0 gln [node addition formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/SingularCubicTorsion.lean#L18-L50). The sign comes from [Tangent](Tangent.md). In the nonsplit case, exchanging the two tangent directions inverts the multiplicative coordinate.

Compile Tangent first and run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/NodeAction.olean" NodeAction.lean`.
