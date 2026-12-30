# D03 verification guide

The main Lean 4.34.1 chain contains two **conditional** results for arbitrary number fields. [Universes.lean](Universes.lean) assumes the gln proposition `HasseWeilWithTrueFactors` for meromorphic continuation. [BadPlaces.lean](BadPlaces.lean) also assumes the local dimension and Frobenius action at bad places away from each of 2 and 3 for entire continuation. [Audit.lean](Audit.lean) checks their types with the two original continuation predicates expanded.

The independent results include the [Tate data](Tate.lean), the [full Euler product](Product.lean) in the half-plane of real part greater than 3/2, and the [transport of the L-series](Universes.lean) across number-field isomorphisms. See [Good.md](Good.md) and [Incomplete.md](Incomplete.md) for the distinction between good and exceptional places.

## Inputs and replay

Use Python 3.11 or later, Lean 4.34.1, the pinned Mathlib revision in [lakefile.toml](lakefile.toml), and the source of [constantterm/gln at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). The [manifest](gln-files.sha256) covers 50 unmodified gln files in dependency order, including the statement module. The large proof of that global proposition is outside this dependency list.

With the pinned Mathlib environment prepared, run from the directory of this guide. Use an absolute path for GLN.

```sh
python3 replay.py --plan "$GLN"
lake env python3 replay.py "$GLN"
```

The first command verifies the upstream source hashes. The second compiles in a fresh temporary directory, one file at a time, then checks 12 axiom reports. It uses the local sources only and leaves the build directory and logs available for inspection. The default Lake target alone only checks TwoPrime.

The author run used the same inputs in stages, reusing two prior gln builds and the Mathlib cache. It included a fresh compilation of [the earlier transport module](earlier/FieldTransportPureCheck.lean) for its residue-cardinality lemma. The one-command wrapper was checked in plan mode. The Left to Solve [4.33.1 branch](oma/README.md) is separate.
