# The true-factor statement and the two local corrections

[TrueFactors.lean](TrueFactors.lean) imports the original definition of
[HasseWeilWithTrueFactors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Statement.lean#L17)
and [TwoPrime](TwoPrime.lean). It works with elliptic curves over number fields in Type 0.

The input `EulerDescription` asks for a convergent Euler product on the half-plane of absolute convergence, and a bound on the two roots at each place, allowing zero roots. The input `RealizesAway` asks for a continuous two-dimensional representation, good-place Frobenius information, purity and integrality, and matching inertia invariants at every place away from the auxiliary prime. Bad reduction is included in this last comparison.

The argument identifies the norms of the removed places as powers of the auxiliary prime and uses the residue degrees to form the local polynomial. The order of pole vanishes by odd weight. It then transports the remaining product across the complementary set of places and applies `TwoPrime.entire_of_pair`.

The global gln statement is a hypothesis. This file does not prove the existence of the representations or the local comparisons. No claim of an unconditional continuation theorem is made.

## Replay

Use Lean 4.34.1 and the Mathlib pin of this directory. Use a local checkout of constantterm/gln at `9924a353b78b2920c20fdf585ae0e302d6206451`. Set `GLN` to that checkout's absolute path. Only the linked statement module, which directly imports Mathlib, is needed from gln.

```sh
module=Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/Statement
out=$(mktemp -d)
mkdir -p "$out/$(dirname "$module")"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -j1 -R "$GLN" -o "$out/$module.olean" "$GLN/$module.lean"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/TwoPrime.olean" TwoPrime.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false TrueFactors.lean
```
