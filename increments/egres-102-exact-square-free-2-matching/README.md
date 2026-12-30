# `egres-102-exact-square-free-2-matching.R1.H1`

Lean 4.33.1 proof of the square-free degree-2 score identity from the reduction `egres-102-exact-square-free-2-matching.R1`.

## Mathematical Outline
For any finite simple graph `F` on `Fin n` with maximum degree at most `2` and no 4-cycle:
1. Two distinct degree-2 vertices cannot share the same 2-element neighborhood `{x, y}`, because otherwise `(u, x, v, y)` would form a 4-cycle (irreflexivity excludes `u, v ∈ {x, y}`). Hence the neighborhood map `N` is injective on degree-2 vertices, so `(S2.image N).card = S2.card`.
2. Since every vertex has degree `0`, `1`, or `2`, `∑ v, deg n F v = S1.card + 2 * S2.card`.
3. By symmetry and irreflexivity of `F`, the directed edge set partitions disjointly into `u < v` and `v < u` (bijected by `Prod.swap`), giving the handshaking identity `∑ v, deg n F v = 2 * edgeCount n F`.

## Verification
- Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), zero `sorry`, zero warnings.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Upstream `tools/lint.py` passes cleanly.
