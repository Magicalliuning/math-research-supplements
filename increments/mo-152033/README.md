# Minimal Tutte Obstruction Transversals and Restricted Perfect Matchings (`mo-152033.R1.H1`)

- **Target**: `mo-152033.R1.H1` (from `@iKzN`'s reduction PR [#417526](https://github.com/lefttosolve2/open-math-agents/pull/417526))
- **Proof file**: `mo-152033.R1.H1.lean`
- **Verification**: Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), `#print axioms OMA.solution`, and upstream `tools/lint.py`.

## Proof Idea
Setting `H = G.deleteEdges (A \ X)`, perfect matchings of `G` avoiding `A \ X` correspond
identically to perfect matchings of `H`. By `SimpleGraph.tutte`, these exist iff `H` has no
Tutte violator; by `SimpleGraph.IsTutteViolator.mono` and `Finite.exists_le_minimal`, this
holds iff `X` intersects every minimal subset `F ⊆ A` whose deletion creates a Tutte violator.
