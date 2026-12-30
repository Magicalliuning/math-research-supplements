# A shorter route to meromorphic continuation

[PureMero.lean](PureMero.lean) derives meromorphic continuation for every elliptic curve over every number field from the gln statement [HasseWeilForPureRepresentations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/Automorphy/HasseWeil/Statement.lean). No identification of the unspecified local parameters is required. This file checks an implication. The global proof is outside this check.

The auxiliary integer M is the product of the auxiliary prime, the absolute discriminant of the field and the norms of all excluded places. Its support contains the excluded set. At weight one the polar exponent vanishes. The reciprocal of the completion multiplier is entire, even with arbitrary complex archimedean shifts and a different multiset of unknown roots at each prime dividing M. Nonvanishing of the completed function on the right justifies cancellation there.

For the unramified product we use inverse Frobenius on the dual Tate representation and the reversed monic polynomial at each retained place. The complete Euler product already proved in [Product.lean](Product.lean) then restores the missing factors as meromorphic reciprocals. [Universes.lean](Universes.lean) transports the conclusion to every universe.

## Replay

Use the environment and output directory of [Replay.md](Replay.md). These two original gln modules import Mathlib directly. With GLN set to the pinned checkout and its original Mathlib environment available, compile the missing modules into the same output tree.

```sh
for file in Statement CompletedLFunction; do
  mod=Reciprocity/FontaineMazur/Automorphy/HasseWeil/$file
  mkdir -p "$out/$(dirname "$mod")"
  lean -j1 -R "$GLN" -o "$out/$mod.olean" "$GLN/$mod.lean" || exit 1
done
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/PureMero.olean" PureMero.lean
```

This result only concerns meromorphic continuation. For entire continuation, [Global.lean](Global.lean) uses the additional local information from the separate true-factor statement.
