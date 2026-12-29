# Two-Ququint Spectral Envelope, Wigner Upper-Peak Bound, and Realignment Inertia Obstructions

**Files**: `SpectralEnvelope.lean`, `SpectralEnvelopeCheck.lean`  
**Author**: Liuning Peng (`@Magicalliuning`), with Antigravity (`Gemini Neon XHigh`).

## Summary of Formally Verified Results

Building on `Realignment.lean` and `WignerMoments.lean` (Lean `4.33.1` + Mathlib, `-DwarningAsError=true`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), this module establishes universal two-sided spectral and Wigner obstructions for every normalized two-ququint state `ψ : (Fin 2 → ZMod 5) → ℂ`:

1. **Sharp Wigner Upper-Peak Obstruction (`wignerM3_of_cap`, `wigner_cap_lower_sharp`, `wigner_peak_and_trough_of_lt_49_625`)**:
   - Whenever `∀ r, wignerVal ψ r ≤ M`, exact Cauchy–Schwarz yields
     `(M - 1)² ≤ (25 M - 1)(M - M₃)`.
   - At the exact root `M* = (√145 - 5) / 50 ≈ 0.140832` of `125 M² + 25 M - 6 = 0`, this forces `M₃ ≤ -19/125`, which via the `3 × 3` Hankel bound `Q_ge_hankel_M3` forces `purity ψ ≥ 49/625`.
   - Combined with `wigner_floor_lower_sharp`, any state violating `purity ψ ≥ 49/625` must simultaneously attain a negative Wigner trough `< -(√105 - 5)/50 ≈ -0.104939` and a positive Wigner peak `> (√145 - 5)/50 ≈ +0.140832`.

2. **Sharp Realignment Eigenvalue Envelope (`realignEv_quartic_lower`, `realignEv_sq_lt_of_lt_49_625`, `realignEv_cap_lower_sharp`, `realignEv_floor_lower_sharp`, `realign_spectrum_envelope_of_lt_49_625`)**:
   - Every eigenvalue `λᵢ` of the `25 × 25` Hermitian realignment matrix `realign ψ` satisfies `λᵢ⁴ + (1 - λᵢ²)² / 24 ≤ Q(ψ) ≤ purity(ψ)`.
   - Factoring `λᵢ⁴ + (1 - λᵢ²)² / 24 - 49/625 = (125 λᵢ² - 29)(125 λᵢ² + 19) / 15000`, every strict violation `purity ψ < 49/625` obeys `λᵢ² < 29/125` (`|λᵢ| < √(29/125) ≈ 0.481664`) for all `25` eigenvalues, while simultaneously containing an eigenvalue `< -(√105 - 5)/50` and an eigenvalue `> (√145 - 5)/50`.

3. **Realignment Trace-Norm, Negativity, and Spectral Inertia (`realignL1_sq_mul_Q_ge_one`, `realign_negativity_gt_of_lt_49_625`, `realign_inertia_bounds_of_lt_49_625`, `realign_pos_card_ge_8`, `realign_neg_card_ge_4`)**:
   - Exact Hölder inequality gives `1 ≤ ‖realign ψ‖₁² · Q(ψ) ≤ ‖realign ψ‖₁² · purity(ψ)`.
   - Hence any strict violation `purity ψ < 49/625` satisfies `‖realign ψ‖₁ > 25/7`, positive spectral mass `S₊ > 16/7`, negative spectral mass `S₋ > 9/7`, coupled inertia bounds `256/k₊ + 81/k₋ < 49` and `65536/k₊³ + 6561/k₋³ < 117649/625`, and strictly `k₊ ≥ 8` positive eigenvalues and `k₋ ≥ 4` negative eigenvalues.
