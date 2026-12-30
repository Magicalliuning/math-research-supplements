# Minc Conjecture 24 — Rectangle Lower Bound on Weighted Pinned Permutations

- **Target**: `minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R2.H2.R1.H2.R1.H1` (from `@iKzN`'s reduction PR [#407170](https://github.com/lefttosolve2/open-math-agents/pull/407170))
- **Proof file**: `minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R2.H2.R1.H2.R1.H1.lean`
- **Verification**: Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), `#print axioms OMA.solution`, and upstream `tools/lint.py`.

## Proof Idea
For every permutation `p : Equiv.Perm (Fin n)` with `p x = h` and `p v = i`, `p` maps `B ⊆ (univ.erase x).erase v` injectively into `R = (univ.erase h).erase i` of cardinality `n - 2`. Inclusion-exclusion on `A ∪ B.image p ⊆ R` yields
`A.card + B.card ≤ (n - 2) + (A ∩ B.image p).card = (n - 2) + ∑ j ∈ A, ∑ y ∈ B, 1_{p y = j}`.
Multiplying by the permutation weight `∏ b ∈ (univ.erase x).erase v, D (p b) b`, factoring `D j y` out of the product when `p y = j`, and summing over all `p : Equiv.Perm (Fin n)` yields
`P * (A.card + B.card) ≤ P * (n - 2) + ∑ j ∈ A, ∑ y ∈ B, D j y * F y j`.
