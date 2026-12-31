# `e-bip-euclid-subq.R1.H1`

Lean 4.33.1 proof of the grid-line minimizer-dislodgement bound from `e-bip-euclid-subq.R1`.

## Mathematical Outline
Fixing `i : Fin n` and the remaining coordinates of `w`, each permutation `a ∈ s` has linear objective
`f(t, a) = c(a) + t * (a i).val` along the `i`-th grid line, where `c(a) = ∑_{j ≠ i} w_j a_j` and `(a i).val ∈ {0, ..., n - 1}`.
For `s` nonempty, define `hi(t) := max { (a i).val | a ∈ argmin_{u ∈ s} f(t, u) }`:
1. Comparing a maximizer `u` of `x` in `argmin(t)` with a maximizer `v` in `argmin(t + 1)` gives `hi(t + 1) ≤ hi(t)`, so `hi` is antitone.
2. Whenever `k : Fin m` is `bad` (some `a ∈ argmin(k)` is strictly beaten at `k + 1`), any `v ∈ argmin(k + 1)` satisfies `f(k + 1, v) < f(k + 1, a)` and `f(k, a) ≤ f(k, v)`, forcing `(v i).val < (a i).val ≤ hi(k)`, hence `hi(k + 1) < hi(k)`.
3. Since `hi(t) ≤ n - 1` for all `t`, the map `k ↦ hi(k.val + 1)` injects the set of bad coordinates into `Finset.range (n - 1)`, proving the card bound `≤ n - 1`.

## Verification
- Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), zero `sorry`, zero warnings.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Upstream `tools/lint.py` passes cleanly.
