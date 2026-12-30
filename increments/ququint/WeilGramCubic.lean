import WeilGram

/-!
# Exact two-sided cubic trace corridor for the `13 × 13` even-Weil Gram matrix `weilGram ψ`
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Builds on `WeilGram.lean` to prove universal cubic-moment identities and obstructions for the
`13 × 13` positive-semidefinite even-Weil Gram matrix `weilGram ψ = (weilV ψ)ᴴ * weilV ψ`:

1. **Spectral cubic trace and universal PSD lower bounds (`weilGram_trace_cube_eq_sum_ev`,
   `purity_sq_le_weilGram_trace_cube`, `one_div_169_le_weilGram_trace_cube`)**:
   - `((weilGram ψ ^ 3).trace).re = ∑ k : Fin 13, weilEv ψ k ^ 3`;
   - `1 / 169 ≤ purity ψ ^ 2 ≤ ((weilGram ψ ^ 3).trace).re` for every normalized `ψ`.
2. **Exact two-sided sharp cubic trace corridor (`weilGram_cubic_lower_identity`,
   `weilGram_cubic_upper_identity`, `weilGram_cubic_corridor_of_lt_49_625`)**:
   - Every strict violation `purity ψ < 49 / 625` traps `Tr(H³)` inside the razor-thin corridor
     `(1 / 5) * purity ψ - 148 / 15625 < Tr(H³) < (17 / 65) * purity ψ - 37488 / 2640625`,
     and in particular forces `Tr(H³) < 16657 / 2640625`.
3. **Unconditional cubic-trace purity obstructions (`purity_ge_49_625_of_weilGram_trace_cube_le`,
   `purity_ge_49_625_of_weilGram_trace_cube_ge`, `purity_ge_49_625_of_weilGram_trace_cube_ge_const`)**:
   - `Tr(H³) ≤ (1 / 5) * purity ψ - 148 / 15625 → 49 / 625 ≤ purity ψ`;
   - `(17 / 65) * purity ψ - 37488 / 2640625 ≤ Tr(H³) → 49 / 625 ≤ purity ψ`;
   - `16657 / 2640625 ≤ Tr(H³) → 49 / 625 ≤ purity ψ`.
4. **Exact sharpness witnesses (`weilGram_trace_cube_splitAlltop`, `weilGram_trace_cube_irredCubic`)**:
   - Both Clifford-inequivalent cubic minimizers `splitAlltop` and `irredCubic` attain
     `Tr(H³) = 97 / 15625 = (1 / 5) * (49 / 625) - 148 / 15625`, proving the lower corridor
     boundary is sharp with exact equality.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments QuquintCubicMinimizers QuquintWeilGram Finset
open scoped Matrix ComplexOrder

namespace QuquintWeilGramCubic
noncomputable section

/-- Cubic trace of `weilGram ψ` as the sum of cubed eigenvalues `∑ k : Fin 13, weilEv ψ k ^ 3`. -/
theorem weilGram_trace_cube_eq_sum_ev (ψ : F2 → ℂ) :
    ((weilGram ψ ^ 3).trace).re = ∑ k : Fin 13, weilEv ψ k ^ 3 := by
  let hH : (weilGram ψ).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian
  let U : Matrix (Fin 13) (Fin 13) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℂ)
  let D : Matrix (Fin 13) (Fin 13) ℂ := Matrix.diagonal (fun k => (weilEv ψ k : ℂ))
  have hspec : weilGram ψ = U * D * Uᴴ := by
    have hev : ∀ k : Fin 13, hH.eigenvalues k = weilEv ψ k := fun _ => rfl
    have h := hH.spectral_theorem
    simpa [U, D, hev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hcube : weilGram ψ ^ 3 = U * (D * D * D) * Uᴴ := by
    rw [pow_succ, pow_succ, pow_one, hspec]
    calc
      U * D * Uᴴ * (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D * D) * Uᴴ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hD3 : D * D * D = Matrix.diagonal (fun k => ((weilEv ψ k ^ 3 : ℝ) : ℂ)) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; push_cast; ring
  rw [hcube, hD3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

/-- Universal PSD cubic lower bound `purity ψ ^ 2 ≤ Tr((weilGram ψ)³)`. -/
theorem purity_sq_le_weilGram_trace_cube (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ ^ 2 ≤ ((weilGram ψ ^ 3).trace).re := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 13))
    (fun k => Real.sqrt (weilEv ψ k))
    (fun k => weilEv ψ k * Real.sqrt (weilEv ψ k))
  have hl : (∑ k : Fin 13, Real.sqrt (weilEv ψ k) * (weilEv ψ k * Real.sqrt (weilEv ψ k))) =
      purity ψ := by
    have hpt (k : Fin 13) :
        Real.sqrt (weilEv ψ k) * (weilEv ψ k * Real.sqrt (weilEv ψ k)) = weilEv ψ k ^ 2 := by
      have hsq := Real.mul_self_sqrt (weilEv_nonneg ψ k)
      calc
        Real.sqrt (weilEv ψ k) * (weilEv ψ k * Real.sqrt (weilEv ψ k))
            = weilEv ψ k * (Real.sqrt (weilEv ψ k) * Real.sqrt (weilEv ψ k)) := by ring
        _ = weilEv ψ k * weilEv ψ k := by rw [hsq]
        _ = weilEv ψ k ^ 2 := by ring
    simp_rw [hpt]; exact weilEv_sum_sq ψ
  have hr1 : (∑ k : Fin 13, Real.sqrt (weilEv ψ k) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (weilEv_nonneg ψ _)]; exact weilEv_sum ψ hn
  have hr2 : (∑ k : Fin 13, (weilEv ψ k * Real.sqrt (weilEv ψ k)) ^ 2) =
      ((weilGram ψ ^ 3).trace).re := by
    have hpt (k : Fin 13) : (weilEv ψ k * Real.sqrt (weilEv ψ k)) ^ 2 = weilEv ψ k ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (weilEv_nonneg ψ k)]; ring
    simp_rw [hpt]; exact (weilGram_trace_cube_eq_sum_ev ψ).symm
  rw [hl, hr1, hr2, one_mul] at hcs
  exact hcs

/-- Universal Welch cubic trace lower bound `1 / 169 ≤ Tr((weilGram ψ)³)`. -/
theorem one_div_169_le_weilGram_trace_cube (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 / 169 ≤ ((weilGram ψ ^ 3).trace).re := by
  have h1 := purity_ge_one_thirteenth ψ hn
  have h2 := purity_sq_le_weilGram_trace_cube ψ hn
  nlinarith only [h1, h2]

/-- Exact cubic polynomial identity vanishing on `{1 / 25, 2 / 25}` (the spectrum of `splitAlltop`). -/
theorem weilGram_cubic_lower_identity (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ k : Fin 13, (weilEv ψ k - 1 / 25) * (weilEv ψ k - 2 / 25) ^ 2) =
    ((weilGram ψ ^ 3).trace).re - (1 / 5) * purity ψ + 148 / 15625 := by
  have hpt (k : Fin 13) :
      (weilEv ψ k - 1 / 25) * (weilEv ψ k - 2 / 25) ^ 2 =
      weilEv ψ k ^ 3 - (1 / 5) * weilEv ψ k ^ 2 + (8 / 625) * weilEv ψ k - 4 / 15625 := by ring
  simp_rw [hpt]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← weilGram_trace_cube_eq_sum_ev ψ, weilEv_sum_sq ψ, weilEv_sum ψ hn]
  ring

/-- Exact cubic polynomial identity vanishing on `{37 / 325, 24 / 325}` (the upper extreme spectrum). -/
theorem weilGram_cubic_upper_identity (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ k : Fin 13, (37 / 325 - weilEv ψ k) * (weilEv ψ k - 24 / 325) ^ 2) =
    -((weilGram ψ ^ 3).trace).re + (17 / 65) * purity ψ - 37488 / 2640625 := by
  have hpt (k : Fin 13) :
      (37 / 325 - weilEv ψ k) * (weilEv ψ k - 24 / 325) ^ 2 =
      -weilEv ψ k ^ 3 + (17 / 65) * weilEv ψ k ^ 2 - (2352 / 105625) * weilEv ψ k +
        21312 / 34328125 := by ring
  simp_rw [hpt]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← weilGram_trace_cube_eq_sum_ev ψ, weilEv_sum_sq ψ, weilEv_sum ψ hn]
  ring

/-- Exact two-sided sharp cubic trace corridor whenever `purity ψ < 49 / 625`. -/
theorem weilGram_cubic_corridor_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    (1 / 5) * purity ψ - 148 / 15625 < ((weilGram ψ ^ 3).trace).re ∧
    ((weilGram ψ ^ 3).trace).re < (17 / 65) * purity ψ - 37488 / 2640625 ∧
    ((weilGram ψ ^ 3).trace).re < 16657 / 2640625 := by
  have hlo : (1 / 5) * purity ψ - 148 / 15625 < ((weilGram ψ ^ 3).trace).re := by
    have hex : ∃ k₀ : Fin 13, weilEv ψ k₀ ≠ 2 / 25 := by
      by_contra h; push Not at h
      have hs := weilEv_sum ψ hn
      simp_rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      norm_num at hs
    obtain ⟨k₀, hk₀⟩ := hex
    have hpos : 0 < ∑ k : Fin 13, (weilEv ψ k - 1 / 25) * (weilEv ψ k - 2 / 25) ^ 2 := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
      · have h1 := (weilEv_window_of_lt_49_625 ψ hn hbad k).1
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · have h1 := (weilEv_window_of_lt_49_625 ψ hn hbad k₀).1
        exact mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀))
    rw [weilGram_cubic_lower_identity ψ hn] at hpos
    linarith only [hpos]
  have hhi : ((weilGram ψ ^ 3).trace).re < (17 / 65) * purity ψ - 37488 / 2640625 := by
    have hex : ∃ k₁ : Fin 13, weilEv ψ k₁ ≠ 24 / 325 := by
      by_contra h; push Not at h
      have hs := weilEv_sum ψ hn
      simp_rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      norm_num at hs
    obtain ⟨k₁, hk₁⟩ := hex
    have hpos : 0 < ∑ k : Fin 13, (37 / 325 - weilEv ψ k) * (weilEv ψ k - 24 / 325) ^ 2 := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k₁, mem_univ k₁, ?_⟩
      · have h2 := (weilEv_window_of_lt_49_625 ψ hn hbad k).2
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · have h2 := (weilEv_window_of_lt_49_625 ψ hn hbad k₁).2
        exact mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk₁))
    rw [weilGram_cubic_upper_identity ψ hn] at hpos
    linarith only [hpos]
  have hconst : ((weilGram ψ ^ 3).trace).re < 16657 / 2640625 := by
    linarith only [hhi, hbad]
  exact ⟨hlo, hhi, hconst⟩

/-- Lower cubic-trace obstruction (sharp at `splitAlltop` & `irredCubic`). -/
theorem purity_ge_49_625_of_weilGram_trace_cube_le (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hle : ((weilGram ψ ^ 3).trace).re ≤ (1 / 5) * purity ψ - 148 / 15625) :
    49 / 625 ≤ purity ψ := by
  by_contra hlt; push Not at hlt
  linarith only [hle, (weilGram_cubic_corridor_of_lt_49_625 ψ hn hlt).1]

/-- Upper cubic-trace obstruction (sharp at `{37 / 325, (24 / 325) × 12}`). -/
theorem purity_ge_49_625_of_weilGram_trace_cube_ge (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hge : (17 / 65) * purity ψ - 37488 / 2640625 ≤ ((weilGram ψ ^ 3).trace).re) :
    49 / 625 ≤ purity ψ := by
  by_contra hlt; push Not at hlt
  linarith only [hge, (weilGram_cubic_corridor_of_lt_49_625 ψ hn hlt).2.1]

/-- Pure constant cubic-trace obstruction: `16657 / 2640625 ≤ Tr((weilGram ψ)³) → 49 / 625 ≤ purity ψ`. -/
theorem purity_ge_49_625_of_weilGram_trace_cube_ge_const (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hge : 16657 / 2640625 ≤ ((weilGram ψ ^ 3).trace).re) :
    49 / 625 ≤ purity ψ := by
  by_contra hlt; push Not at hlt
  linarith only [hge, (weilGram_cubic_corridor_of_lt_49_625 ψ hn hlt).2.2]

private lemma trace_cube_of_diag_flat {ψ : F2 → ℂ}
    (hdiag : weilGram ψ =
      Matrix.diagonal (fun k : Fin 13 => if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ))) :
    ((weilGram ψ ^ 3).trace).re = 97 / 15625 := by
  let d : Fin 13 → ℂ := fun k => if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ)
  have hpow : weilGram ψ ^ 3 = Matrix.diagonal (fun k : Fin 13 => d k ^ 3) := by
    rw [hdiag, pow_succ, pow_succ, pow_one, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext k; ring
  rw [hpow, Matrix.trace_diagonal, Complex.re_sum]
  have hpt (k : Fin 13) : (d k ^ 3).re = if k = 0 then (1 / 15625 : ℝ) else 8 / 15625 := by
    dsimp only [d]; split_ifs <;> norm_num
  simp_rw [hpt]
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Sharpness witness 1: `splitAlltop` hits the exact lower cubic boundary `97 / 15625`. -/
theorem weilGram_trace_cube_splitAlltop :
    ((weilGram splitAlltop ^ 3).trace).re = 97 / 15625 :=
  trace_cube_of_diag_flat weilGram_splitAlltop_eq_diagonal

/-- Sharpness witness 2: `irredCubic` hits the exact lower cubic boundary `97 / 15625`. -/
theorem weilGram_trace_cube_irredCubic :
    ((weilGram irredCubic ^ 3).trace).re = 97 / 15625 :=
  trace_cube_of_diag_flat weilGram_irredCubic_eq_diagonal

end
end QuquintWeilGramCubic
