# Packing Bound in a Signed Cap under Correlation (`g-sq-sparse-halfspaces.R1.H1`)

- **Target**: `g-sq-sparse-halfspaces.R1.H1` (from `@iKzN`'s reduction PR [#417219](https://github.com/lefttosolve2/open-math-agents/pull/417219))
- **Proof file**: `g-sq-sparse-halfspaces.R1.H1.lean`
- **Verification**: Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), `#print axioms OMA.solution`, and upstream `tools/lint.py`.

## Proof Idea
Setting `S x = ∑ f ∈ T, f x`, weighted Cauchy-Schwarz via the nonnegativity of
`∑ x, ∑ y, D x * D y * (S x * h y - S y * h x) ^ 2` yields
`(|T| * u) ^ 2 ≤ (corr D S h) ^ 2 ≤ corr D S S * corr D h h ≤ corr D S S`.
Splitting `corr D S S` into diagonal terms (`≤ 1`) and off-diagonal terms (`≤ u ^ 2 / 2`) gives
`|T| ^ 2 * u ^ 2 ≤ |T| + |T| ^ 2 * (u ^ 2 / 2)`, hence `|T| ≤ 2 / u ^ 2`.
