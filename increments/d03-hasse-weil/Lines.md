# A weaker comparison at bad places

[Lines.lean](Lines.lean) replaces a scalar action on the full invariant space by the existence of one signed eigenvector. At a bad place away from ℓ, when the curve's local polynomial is 1 − aX with a = ±1, require a nonzero vector fixed by inertia on which inverse Frobenius acts by a. One prime above the place and one Frobenius lift suffice. No equality of dimensions is imposed. When the curve's local polynomial is 1, there is no requirement.

The theorem `line_of_bad` derives this condition from the prior [BadPlaces](BadPlaces.md) hypothesis. The converse is not used. Theorem `tate_excess` proves polynomial divisibility and retains any leftover reciprocal roots, with their multiplicities. Its use of `eigenvalues_cases` comes from the unmodified gln [InverseRoots module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/EllipticCurves/InverseRoots.lean). No global analytic input is needed in this file.

Use the output path from [Replay.md](Replay.md), with the same Lean and Mathlib environment, and run `lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Lines.olean" Lines.lean`.
