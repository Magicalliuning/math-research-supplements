# `hypergraph-dualization.R1.H1`

Verified pure-Mathlib Lean 4.33.1 proof of `OMA.R_hypergraph_dualization_R1.H1` (minimal repairs after deleting a pivot `v` equal inclusion-minimal differences `U \ T` of global minimal transversals avoiding `v`).

## Proof Outline
Let `B = (H.filter (fun e => Disjoint e (T.erase v))).map (·.erase v)`.
1. Any transversal `U` of `H` with `v ∉ U` projects to a transversal `U \ T` of `B`.
2. Any transversal `Y` of `B` lifts to a transversal `Y ∪ T.erase v` of `H`, which contains a minimal transversal `U ⊆ Y ∪ T.erase v` (by minimum-cardinality extraction on `Fin n`) satisfying `U \ T ⊆ Y` and, when `v ∉ Y`, `v ∉ U`.
3. Every minimal transversal `X` of `B` avoids `v` (since every edge of `B` has `v` erased). Combining (1)–(3) yields both directions of the equivalence.

## Verification
- Compiled with Lean 4.33.1 (`lean -DautoImplicit=false`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and full catalog `tools/lint.py ... data/catalog.json`: `{"ok": true, "errors": []}`.
