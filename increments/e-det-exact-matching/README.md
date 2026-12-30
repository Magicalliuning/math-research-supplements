# Opposite Corner of an Interval of Perfect Matchings (`e-det-exact-matching.R1.H1`)

- **Target**: `e-det-exact-matching.R1.H1` (from `@iKzN`'s reduction PR [#417591](https://github.com/lefttosolve2/open-math-agents/pull/417591))
- **Proof file**: `e-det-exact-matching.R1.H1.lean`
- **Verification**: Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), `#print axioms OMA.solution`, and upstream `tools/lint.py`.

## Proof Idea
Define `d i := if b i = a i then c i else a i`. Pointwise splitting yields
`(b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)`, which immediately gives
`d i ≠ i`, `adj i (d i) = true`, and `w a + w c = w b + w d`.
For `d (d i) = i`, checking the two cross-cases uses `b (b x) = x` to deduce `a i = c i`.
