# Symplectic reduced-state Fourier bound, `Sp(4, 5)` transitivity, and all 156 Lagrangians on `(ℤ/5ℤ)²`

Liuning Peng (@Magicalliuning), with Antigravity, 29 December 2026.

[SymplecticBipartite.lean](SymplecticBipartite.lean) extends [Bipartite.lean](Bipartite.lean) from the coordinate splitting to the full symplectic geometry of `(ℤ/5ℤ)⁴`, proving constructive `Sp(4, 5)` transitivity on all `325` nondegenerate symplectic bipartitions and all `156` Lagrangian subspaces.

## Main theorems

All `39` declarations audited in [SymplecticBipartiteCheck.lean](SymplecticBipartiteCheck.lean) compile in Lean 4.33.1 with only `[propext, Classical.choice, Quot.sound]`:

1. **Reduced-state symplectic Fourier identity and fiberwise bound** (`fA_eq_sympFT`, `fB_eq_sympFT`, `fA_parseval`, `fB_parseval`, `bipartition_fourier_lower`, `bipartition_fourier_lower_B`, `bipartition_fourier_max`, `bipartition_fourier_strict_excess`):
   - Relates marginal sums `fA, fB` to the `25`-point Weyl distributions `pA, pB` via the exact symplectic Fourier transform on `(ℤ/5ℤ)²`, sharpening the coordinate bipartite bound with an explicit nonnegative fiberwise variance excess.

2. **Constructive `Sp(4, 5)` generators on pure states** (`Realizes.refl`, `Realizes.comp`, `Realizes.purity_eq`, `realizes_swap`, `realizes_shear_lin`, `realizes_quad_shear`, `realizes_pft1`, `realizes_pft0`, `realizes_shear_lin0`):
   - Realizes coordinate swap, linear shears, quadratic phase shears, and partial 1D Fourier transforms as norm- and purity-preserving actions on `ψ : F2 → ℂ`.

3. **Coordinate-free transitivity over all `325` symplectic bipartitions and all `156` Lagrangians** (`exists_realizes_symp_pair`, `bipartition_fourier_lower_symp`, `bipartition_fourier_lower_symp_orth`, `bipartition_window_symp`, `exists_realizes_lagrangian`, `exists_lagrangian_c_le_inv13`, `all_lagrangians_c_window`):
   - Every strict violation `purity ψ < 49/625` lies inside the bipartite purity window `(5γ - 25/13)² < 1728/4225` across **every** symplectic bipartition `sympSpan a b ⊕ sympOrth a b` (`symp a b ≠ 0`).
   - Every normalized pure state admits a Clifford-equivalent state `φ` with `purity φ = purity ψ` and `∑ x, ‖φ x‖⁴ ≤ 1/13` (`exists_lagrangian_c_le_inv13`), and any strict violation obeys the collision window across all `156` Lagrangians (`all_lagrangians_c_window`).

The universal conjecture `purity ψ ≥ 49/625` remains open.
