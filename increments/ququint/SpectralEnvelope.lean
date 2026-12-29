import WignerMoments

/-!
# Spectral envelope, Wigner upper-peak bound, and realignment inertia obstructions for two-ququint stabilizer purity
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Builds on `Realignment.lean` and `WignerMoments.lean` to prove universal two-sided bounds on both
the discrete Gross Wigner function `wignerVal ψ : F4 → ℝ` and the eigenvalue spectrum
`ev : F2 → ℝ` of the `25 × 25` Hermitian realignment matrix `realign ψ`:

1. **Sharp Wigner Upper-Peak Obstruction (`wignerM3_of_cap`, `wigner_cap_lower_sharp`,
   `wigner_peak_and_trough_of_lt_49_625`)**:
   - If `∀ r : F4, wignerVal ψ r ≤ M`, then `(M - 1)^2 ≤ (25 * M - 1) * (M - wignerM3 ψ)`.
   - Consequently, `∀ r, wignerVal ψ r ≤ (√145 - 5) / 50` (≈ `0.140832`) forces
     `wignerM3 ψ ≤ -19 / 125` and hence `49 / 625 ≤ purity ψ`.
   - Pairing with `wigner_floor_lower_sharp`, every state with `purity ψ < 49 / 625` must attain
     both a negative Wigner trough `< -(√105 - 5) / 50` (≈ `-0.104939`) and a positive Wigner peak
     `> (√145 - 5) / 50` (≈ `+0.140832`).

2. **Sharp Realignment Spectral Envelope (`realign_ev_abs_sq_lt_of_lt_49_625`,
   `realign_ev_cap_lower_sharp`, `realign_ev_floor_lower_sharp`, `realign_spectrum_envelope_of_lt_49_625`)**:
   - For every eigenvalue `ev i` of `realign ψ`, `ev i ^ 4 + (1 - ev i ^ 2) ^ 2 / 24 ≤ Q ψ ≤ purity ψ`.
   - Hence `purity ψ < 49 / 625` traps EVERY eigenvalue inside `ev i ^ 2 < 29 / 125`
     (`|ev i| < √(29 / 125) ≈ 0.481664`), while simultaneously requiring
     `∃ i, ev i < -(√105 - 5) / 50` and `∃ j, (√145 - 5) / 50 < ev j`.

3. **Realignment Trace-Norm, Negativity, and Inertia Bounds (`realignL1_sq_mul_Q_ge_one`,
   `realign_negativity_gt_of_lt_49_625`, `realign_inertia_quad_lt`, `realign_inertia_cubic_lt`,
   `realign_pos_card_ge_8`, `realign_neg_card_ge_4`)**:
   - `1 ≤ (∑ i, |ev i|) ^ 2 * Q ψ ≤ (∑ i, |ev i|) ^ 2 * purity ψ`.
   - Hence `purity ψ < 49 / 625` implies trace norm `∑ |ev i| > 25 / 7`, positive spectral mass
     `S₊ > 16 / 7`, negative spectral mass `S₋ > 9 / 7`, coupled inertia inequalities
     `256 / k₊ + 81 / k₋ < 49` and `65536 / k₊³ + 6561 / k₋³ < 117649 / 625`, and strictly
     at least `8` positive eigenvalues (`k₊ ≥ 8`) and at least `4` negative eigenvalues (`k₋ ≥ 4`).
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments Finset
open scoped Matrix ComplexOrder

namespace QuquintSpectralEnvelope
noncomputable section

/-- Eigenvalues of the `25 × 25` Hermitian realignment matrix `realign ψ`. -/
def realignEv (ψ : F2 → ℂ) : F2 → ℝ :=
  (realign_isHermitian ψ).eigenvalues

/-- Realignment trace norm `‖realign ψ‖₁ = ∑ i, |ev i|`. -/
def realignL1 (ψ : F2 → ℂ) : ℝ :=
  ∑ i : F2, |realignEv ψ i|

/-- Strictly positive eigenvalues index set of `realign ψ`. -/
def realignPosSet (ψ : F2 → ℂ) : Finset F2 :=
  univ.filter fun i : F2 => 0 < realignEv ψ i

/-- Strictly negative eigenvalues index set of `realign ψ`. -/
def realignNegSet (ψ : F2 → ℂ) : Finset F2 :=
  univ.filter fun i : F2 => realignEv ψ i < 0

/-- Positive spectral sum `S₊ = ∑_{λᵢ > 0} λᵢ`. -/
def realignPosSum (ψ : F2 → ℂ) : ℝ :=
  ∑ i ∈ realignPosSet ψ, realignEv ψ i

/-- Negative spectral sum (realignment negativity) `S₋ = ∑_{λᵢ < 0} (-λᵢ)`. -/
def realignNegSum (ψ : F2 → ℂ) : ℝ :=
  ∑ i ∈ realignNegSet ψ, -realignEv ψ i

private lemma herm_trace_pow_eq_sum_eigenvalues {A : Matrix F2 F2 ℂ} (hA : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ i : F2, (hA.eigenvalues i) ^ n := by
  let U : Matrix F2 F2 ℂ := (hA.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      have hU1 : U * Uᴴ = 1 := by
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using h
      simp [hU1]
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i : F2 => ((hA.eigenvalues i ^ k : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) =
                  (fun i : F2 => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) := by
                funext i; push_cast; rw [pow_succ]
              rw [hdiag]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

theorem realignEv_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ i : F2, realignEv ψ i = 1 := by
  have h := herm_trace_pow_eq_sum_eigenvalues (realign_isHermitian ψ) 1
  simp only [pow_one] at h
  rw [realign_trace ψ hn] at h
  simpa [realignEv] using h.symm

theorem realignEv_sum_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ i : F2, realignEv ψ i ^ 2 = 1 := by
  have h := herm_trace_pow_eq_sum_eigenvalues (realign_isHermitian ψ) 2
  rw [realign_trace_sq ψ hn] at h
  simpa [realignEv] using h.symm

theorem realignEv_sum_cube (ψ : F2 → ℂ) :
    ∑ i : F2, realignEv ψ i ^ 3 = wignerM3 ψ := by
  have h := herm_trace_pow_eq_sum_eigenvalues (realign_isHermitian ψ) 3
  rw [realign_trace_cube_eq_wigner_cube ψ] at h
  simpa [realignEv] using h.symm

theorem realignEv_sum_pow4 (ψ : F2 → ℂ) :
    ∑ i : F2, realignEv ψ i ^ 4 = Q ψ := by
  have h := herm_trace_pow_eq_sum_eigenvalues (realign_isHermitian ψ) 4
  rw [realign_trace_pow4 ψ] at h
  simpa [realignEv] using h.symm

/-! ### 1. Sharp Wigner upper-peak obstruction -/

/-- Exact cubic-moment upper bound from a uniform Wigner upper cap `∀ r, wignerVal ψ r ≤ M`. -/
theorem wignerM3_of_cap (ψ : F2 → ℂ) (hn : IsNormalized ψ) (M : ℝ)
    (hcap : ∀ r : F4, wignerVal ψ r ≤ M) :
    (M - 1) ^ 2 ≤ (25 * M - 1) * (M - wignerM3 ψ) := by
  have hnn (r : F4) : 0 ≤ M - wignerVal ψ r := sub_nonneg.mpr (hcap r)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F4)
    (fun r => Real.sqrt (M - wignerVal ψ r))
    (fun r => wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))
  have hl : (∑ r : F4, Real.sqrt (M - wignerVal ψ r) *
      (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))) = 25 * (M - 1) := by
    have hpt (r : F4) : Real.sqrt (M - wignerVal ψ r) *
        (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) =
        M * wignerVal ψ r - wignerVal ψ r ^ 2 := by
      have : Real.sqrt (M - wignerVal ψ r) * Real.sqrt (M - wignerVal ψ r) =
          M - wignerVal ψ r := Real.mul_self_sqrt (hnn r)
      calc
        Real.sqrt (M - wignerVal ψ r) * (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))
            = wignerVal ψ r * (Real.sqrt (M - wignerVal ψ r) * Real.sqrt (M - wignerVal ψ r)) := by ring
        _ = wignerVal ψ r * (M - wignerVal ψ r) := by rw [this]
        _ = M * wignerVal ψ r - wignerVal ψ r ^ 2 := by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, wignerVal_sum ψ hn, wignerVal_sum_sq ψ hn]
    ring
  have hr1 : (∑ r : F4, Real.sqrt (M - wignerVal ψ r) ^ 2) = 25 * (25 * M - 1) := by
    have hpt (r : F4) : Real.sqrt (M - wignerVal ψ r) ^ 2 = M - wignerVal ψ r :=
      Real.sq_sqrt (hnn r)
    have hcard : ((univ : Finset F4).card : ℝ) = 625 := by
      have : (univ : Finset F4).card = 625 := by simp [F4, F2, ZMod.card]
      exact_mod_cast this
    simp_rw [hpt, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, wignerVal_sum ψ hn]
    ring
  have hr2 : (∑ r : F4, (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) ^ 2) =
      25 * (M - wignerM3 ψ) := by
    have hpt (r : F4) : (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) ^ 2 =
        M * wignerVal ψ r ^ 2 - wignerVal ψ r ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (hnn r)]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, wignerVal_sum_sq ψ hn]
    unfold wignerM3; ring
  rw [hl, hr1, hr2] at hcs
  linarith

/-- Sharp Wigner upper-peak obstruction: `∀ r, wignerVal ψ r ≤ (√145 - 5) / 50` (≈ `0.140832`)
forces `wignerM3 ψ ≤ -19 / 125` and hence `49 / 625 ≤ purity ψ`. -/
theorem wigner_cap_lower_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hcap : ∀ r : F4, wignerVal ψ r ≤ (Real.sqrt 145 - 5) / 50) :
    49 / 625 ≤ purity ψ := by
  set M := (Real.sqrt 145 - 5) / 50
  have hsq145 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 145 := Real.sqrt_pos.mpr (by norm_num)
  have hM_gt : 1 / 25 < M := by
    have : (7 : ℝ) < Real.sqrt 145 := by nlinarith
    dsimp only [M]; linarith
  have hM_quad : 125 * M ^ 2 + 25 * M - 6 = 0 := by
    dsimp only [M]; nlinarith [hsq145]
  have hm := wignerM3_of_cap ψ hn M hcap
  have hM19 : wignerM3 ψ ≤ -19 / 125 := by
    have h1 : 0 < 25 * M - 1 := by linarith
    have hid : (25 * M - 1) * (M + 19 / 125) - (M - 1) ^ 2 =
        (24 / 125) * (125 * M ^ 2 + 25 * M - 6) := by ring
    rw [hM_quad, mul_zero] at hid
    nlinarith
  have hQ : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 ≤ purity ψ :=
    (Q_ge_hankel_M3 ψ hn).trans (Q_le_purity ψ)
  have hfac : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 - 49 / 625 =
      (125 * wignerM3 ψ - 29) * (125 * wignerM3 ψ + 19) / 15000 := by ring
  nlinarith only [hQ, hfac, hM19]

/-- Every strict violation `purity ψ < 49 / 625` must attain both a negative Wigner trough
`< -(√105 - 5) / 50` and a positive Wigner peak `> (√145 - 5) / 50`. -/
theorem wigner_peak_and_trough_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    (∃ r₁ : F4, wignerVal ψ r₁ < -((Real.sqrt 105 - 5) / 50)) ∧
    (∃ r₂ : F4, (Real.sqrt 145 - 5) / 50 < wignerVal ψ r₂) := by
  refine ⟨(wigner_two_sided_min_window ψ hn hbad).2, ?_⟩
  by_contra h
  push Not at h
  exact (not_le_of_gt hbad) (wigner_cap_lower_sharp ψ hn h)

/-! ### 2. Sharp realignment spectral envelope -/

/-- Single-eigenvalue Cauchy–Schwarz lower bound on `Q ψ = ∑ ev i ^ 4`. -/
theorem realignEv_quartic_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (i₀ : F2) :
    realignEv ψ i₀ ^ 4 + (1 - realignEv ψ i₀ ^ 2) ^ 2 / 24 ≤ Q ψ := by
  let T : Finset F2 := (univ : Finset F2).erase i₀
  have hTcard : (T.card : ℝ) = 24 := by
    have : T.card = 24 := by simp [T, F2, ZMod.card]
    exact_mod_cast this
  have hsum2 : ∑ i ∈ T, realignEv ψ i ^ 2 = 1 - realignEv ψ i₀ ^ 2 := by
    have h := realignEv_sum_sq ψ hn
    rw [← add_sum_erase _ _ (mem_univ i₀)] at h
    linarith
  have hsum4 : ∑ i ∈ T, realignEv ψ i ^ 4 = Q ψ - realignEv ψ i₀ ^ 4 := by
    have h := realignEv_sum_pow4 ψ
    rw [← add_sum_erase _ _ (mem_univ i₀)] at h
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => realignEv ψ i ^ 2)
  have hpow4 : (∑ i ∈ T, (realignEv ψ i ^ 2) ^ 2) = ∑ i ∈ T, realignEv ψ i ^ 4 :=
    sum_congr rfl fun _ _ => by ring
  rw [hTcard, hsum2, hpow4, hsum4] at hcs
  linarith

/-- Sharp realignment spectral norm cap: every strict violation `purity ψ < 49 / 625` satisfies
`ev i ^ 2 < 29 / 125` (i.e. `|ev i| < √(29 / 125) ≈ 0.481664`) for every eigenvalue `ev i`. -/
theorem realignEv_sq_lt_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (i : F2) :
    realignEv ψ i ^ 2 < 29 / 125 := by
  have hq : realignEv ψ i ^ 4 + (1 - realignEv ψ i ^ 2) ^ 2 / 24 < 49 / 625 :=
    lt_of_le_of_lt ((realignEv_quartic_lower ψ hn i).trans (Q_le_purity ψ)) hbad
  have hfac : realignEv ψ i ^ 4 + (1 - realignEv ψ i ^ 2) ^ 2 / 24 - 49 / 625 =
      (125 * realignEv ψ i ^ 2 - 29) * (125 * realignEv ψ i ^ 2 + 19) / 15000 := by ring
  nlinarith only [hq, hfac, sq_nonneg (realignEv ψ i)]

/-- Sharp realignment upper-peak obstruction: `∀ i, ev i ≤ (√145 - 5) / 50` forces `49/625 ≤ purity ψ`. -/
theorem realignEv_cap_lower_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hcap : ∀ i : F2, realignEv ψ i ≤ (Real.sqrt 145 - 5) / 50) :
    49 / 625 ≤ purity ψ := by
  set M := (Real.sqrt 145 - 5) / 50
  have hnn (i : F2) : 0 ≤ M - realignEv ψ i := sub_nonneg.mpr (hcap i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun i => Real.sqrt (M - realignEv ψ i))
    (fun i => realignEv ψ i * Real.sqrt (M - realignEv ψ i))
  have hl : (∑ i : F2, Real.sqrt (M - realignEv ψ i) *
      (realignEv ψ i * Real.sqrt (M - realignEv ψ i))) = M - 1 := by
    have hpt (i : F2) : Real.sqrt (M - realignEv ψ i) *
        (realignEv ψ i * Real.sqrt (M - realignEv ψ i)) =
        M * realignEv ψ i - realignEv ψ i ^ 2 := by
      have hsq : Real.sqrt (M - realignEv ψ i) * Real.sqrt (M - realignEv ψ i) =
          M - realignEv ψ i := Real.mul_self_sqrt (hnn i)
      calc
        Real.sqrt (M - realignEv ψ i) * (realignEv ψ i * Real.sqrt (M - realignEv ψ i))
            = realignEv ψ i * (Real.sqrt (M - realignEv ψ i) * Real.sqrt (M - realignEv ψ i)) := by ring
        _ = realignEv ψ i * (M - realignEv ψ i) := by rw [hsq]
        _ = M * realignEv ψ i - realignEv ψ i ^ 2 := by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, realignEv_sum ψ hn, realignEv_sum_sq ψ hn]
    ring
  have hr1 : (∑ i : F2, Real.sqrt (M - realignEv ψ i) ^ 2) = 25 * M - 1 := by
    have hpt (i : F2) : Real.sqrt (M - realignEv ψ i) ^ 2 = M - realignEv ψ i :=
      Real.sq_sqrt (hnn i)
    have hcard : ((univ : Finset F2).card : ℝ) = 25 := by
      have : (univ : Finset F2).card = 25 := by simp [F2, ZMod.card]
      exact_mod_cast this
    simp_rw [hpt, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, realignEv_sum ψ hn]
  have hr2 : (∑ i : F2, (realignEv ψ i * Real.sqrt (M - realignEv ψ i)) ^ 2) = M - wignerM3 ψ := by
    have hpt (i : F2) : (realignEv ψ i * Real.sqrt (M - realignEv ψ i)) ^ 2 =
        M * realignEv ψ i ^ 2 - realignEv ψ i ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (hnn i)]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, realignEv_sum_sq ψ hn, realignEv_sum_cube ψ]
    ring
  rw [hl, hr1, hr2] at hcs
  have hsq145 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 145 := Real.sqrt_pos.mpr (by norm_num)
  have hM_gt : 1 / 25 < M := by
    have : (7 : ℝ) < Real.sqrt 145 := by nlinarith
    dsimp only [M]; linarith
  have hM_quad : 125 * M ^ 2 + 25 * M - 6 = 0 := by
    dsimp only [M]; nlinarith [hsq145]
  have hM19 : wignerM3 ψ ≤ -19 / 125 := by
    have h1 : 0 < 25 * M - 1 := by linarith
    have hid : (25 * M - 1) * (M + 19 / 125) - (M - 1) ^ 2 =
        (24 / 125) * (125 * M ^ 2 + 25 * M - 6) := by ring
    rw [hM_quad, mul_zero] at hid
    nlinarith
  have hQ : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 ≤ purity ψ :=
    (Q_ge_hankel_M3 ψ hn).trans (Q_le_purity ψ)
  have hfac : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 - 49 / 625 =
      (125 * wignerM3 ψ - 29) * (125 * wignerM3 ψ + 19) / 15000 := by ring
  nlinarith only [hQ, hfac, hM19]

/-- Sharp realignment negative-trough obstruction: `∀ i, -(√105 - 5) / 50 ≤ ev i` forces
`49/625 ≤ purity ψ`. -/
theorem realignEv_floor_lower_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hfl : ∀ i : F2, -((Real.sqrt 105 - 5) / 50) ≤ realignEv ψ i) :
    49 / 625 ≤ purity ψ := by
  set δ := (Real.sqrt 105 - 5) / 50
  have hnn (i : F2) : 0 ≤ realignEv ψ i + δ := by linarith [hfl i]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun i => Real.sqrt (realignEv ψ i + δ))
    (fun i => realignEv ψ i * Real.sqrt (realignEv ψ i + δ))
  have hl : (∑ i : F2, Real.sqrt (realignEv ψ i + δ) *
      (realignEv ψ i * Real.sqrt (realignEv ψ i + δ))) = 1 + δ := by
    have hpt (i : F2) : Real.sqrt (realignEv ψ i + δ) *
        (realignEv ψ i * Real.sqrt (realignEv ψ i + δ)) =
        realignEv ψ i ^ 2 + δ * realignEv ψ i := by
      have hsq : Real.sqrt (realignEv ψ i + δ) * Real.sqrt (realignEv ψ i + δ) =
          realignEv ψ i + δ := Real.mul_self_sqrt (hnn i)
      calc
        Real.sqrt (realignEv ψ i + δ) * (realignEv ψ i * Real.sqrt (realignEv ψ i + δ))
            = realignEv ψ i * (Real.sqrt (realignEv ψ i + δ) * Real.sqrt (realignEv ψ i + δ)) := by ring
        _ = realignEv ψ i * (realignEv ψ i + δ) := by rw [hsq]
        _ = realignEv ψ i ^ 2 + δ * realignEv ψ i := by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, realignEv_sum_sq ψ hn, realignEv_sum ψ hn]
    ring
  have hr1 : (∑ i : F2, Real.sqrt (realignEv ψ i + δ) ^ 2) = 1 + 25 * δ := by
    have hpt (i : F2) : Real.sqrt (realignEv ψ i + δ) ^ 2 = realignEv ψ i + δ :=
      Real.sq_sqrt (hnn i)
    have hcard : ((univ : Finset F2).card : ℝ) = 25 := by
      have : (univ : Finset F2).card = 25 := by simp [F2, ZMod.card]
      exact_mod_cast this
    simp_rw [hpt, sum_add_distrib, sum_const, nsmul_eq_mul, hcard, realignEv_sum ψ hn]
  have hr2 : (∑ i : F2, (realignEv ψ i * Real.sqrt (realignEv ψ i + δ)) ^ 2) = wignerM3 ψ + δ := by
    have hpt (i : F2) : (realignEv ψ i * Real.sqrt (realignEv ψ i + δ)) ^ 2 =
        realignEv ψ i ^ 3 + δ * realignEv ψ i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hnn i)]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, realignEv_sum_cube ψ, realignEv_sum_sq ψ hn]
    ring
  rw [hl, hr1, hr2] at hcs
  have hsq105 : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < δ := by
    have : (5 : ℝ) < Real.sqrt 105 := by nlinarith
    dsimp only [δ]; linarith
  have hδ_quad : 125 * δ ^ 2 + 25 * δ - 4 = 0 := by
    dsimp only [δ]; nlinarith [hsq105]
  have hM29 : 29 / 125 ≤ wignerM3 ψ := by
    have h1 : 0 < 1 + 25 * δ := by linarith
    have hid : (1 + δ) ^ 2 - (1 + 25 * δ) * (29 / 125 + δ) =
        -(24 / 125) * (125 * δ ^ 2 + 25 * δ - 4) := by ring
    rw [hδ_quad, mul_zero] at hid
    nlinarith
  have hQ : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 ≤ purity ψ :=
    (Q_ge_hankel_M3 ψ hn).trans (Q_le_purity ψ)
  have hfac : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 - 49 / 625 =
      (125 * wignerM3 ψ - 29) * (125 * wignerM3 ψ + 19) / 15000 := by ring
  nlinarith only [hQ, hfac, hM29]

/-- Combined spectral envelope of `realign ψ` whenever `purity ψ < 49 / 625`. -/
theorem realign_spectrum_envelope_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    (∀ i : F2, realignEv ψ i ^ 2 < 29 / 125) ∧
    (∃ i₁ : F2, realignEv ψ i₁ < -((Real.sqrt 105 - 5) / 50)) ∧
    (∃ i₂ : F2, (Real.sqrt 145 - 5) / 50 < realignEv ψ i₂) := by
  refine ⟨fun i => realignEv_sq_lt_of_lt_49_625 ψ hn hbad i, ?_, ?_⟩
  · by_contra h; push Not at h
    exact (not_le_of_gt hbad) (realignEv_floor_lower_sharp ψ hn h)
  · by_contra h; push Not at h
    exact (not_le_of_gt hbad) (realignEv_cap_lower_sharp ψ hn h)

/-! ### 3. Realignment trace-norm, negativity, and spectral inertia `(k₊, k₋)` bounds -/

/-- Exact Hölder trace-norm bound `1 ≤ ‖realign ψ‖₁² * Q ψ ≤ ‖realign ψ‖₁² * purity ψ`. -/
theorem realignL1_sq_mul_Q_ge_one (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 ≤ realignL1 ψ ^ 2 * Q ψ := by
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun i => Real.sqrt |realignEv ψ i|)
    (fun i => |realignEv ψ i| * Real.sqrt |realignEv ψ i|)
  have h1_l : (∑ i : F2, Real.sqrt |realignEv ψ i| *
      (|realignEv ψ i| * Real.sqrt |realignEv ψ i|)) = 1 := by
    have hpt (i : F2) : Real.sqrt |realignEv ψ i| *
        (|realignEv ψ i| * Real.sqrt |realignEv ψ i|) = realignEv ψ i ^ 2 := by
      have hsq : Real.sqrt |realignEv ψ i| * Real.sqrt |realignEv ψ i| = |realignEv ψ i| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc
        Real.sqrt |realignEv ψ i| * (|realignEv ψ i| * Real.sqrt |realignEv ψ i|)
            = |realignEv ψ i| * (Real.sqrt |realignEv ψ i| * Real.sqrt |realignEv ψ i|) := by ring
        _ = |realignEv ψ i| * |realignEv ψ i| := by rw [hsq]
        _ = |realignEv ψ i| ^ 2 := by ring
        _ = realignEv ψ i ^ 2 := sq_abs _
    simp_rw [hpt]; exact realignEv_sum_sq ψ hn
  have h1_r1 : (∑ i : F2, Real.sqrt |realignEv ψ i| ^ 2) = realignL1 ψ := by
    unfold realignL1
    exact sum_congr rfl fun _ _ => Real.sq_sqrt (abs_nonneg _)
  have h1_r2 : (∑ i : F2, (|realignEv ψ i| * Real.sqrt |realignEv ψ i|) ^ 2) =
      ∑ i : F2, |realignEv ψ i| ^ 3 :=
    sum_congr rfl fun _ _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  rw [h1_l, h1_r1, h1_r2] at hcs1
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun i => |realignEv ψ i|)
    (fun i => realignEv ψ i ^ 2)
  have h2_l : (∑ i : F2, |realignEv ψ i| * realignEv ψ i ^ 2) = ∑ i : F2, |realignEv ψ i| ^ 3 :=
    sum_congr rfl fun _ _ => by rw [← sq_abs (realignEv ψ _)]; ring
  have h2_r1 : (∑ i : F2, |realignEv ψ i| ^ 2) = 1 := by
    simp_rw [sq_abs]; exact realignEv_sum_sq ψ hn
  have h2_r2 : (∑ i : F2, (realignEv ψ i ^ 2) ^ 2) = Q ψ := by
    have : (∑ i : F2, (realignEv ψ i ^ 2) ^ 2) = ∑ i : F2, realignEv ψ i ^ 4 :=
      sum_congr rfl fun _ _ => by ring
    rw [this]; exact realignEv_sum_pow4 ψ
  rw [h2_l, h2_r1, h2_r2, one_mul] at hcs2
  have hL1_nn : 0 ≤ realignL1 ψ := sum_nonneg fun _ _ => abs_nonneg _
  have hQ_nn : 0 ≤ Q ψ := by
    rw [← realignEv_sum_pow4 ψ]
    exact sum_nonneg fun _ _ => by positivity
  set s3 : ℝ := ∑ i : F2, |realignEv ψ i| ^ 3
  have hs3_nn : 0 ≤ s3 := sum_nonneg fun _ _ => by positivity
  have hprod_nn : 0 ≤ realignL1 ψ * s3 := mul_nonneg hL1_nn hs3_nn
  have h1sq : (1 : ℝ) ≤ (realignL1 ψ * s3) ^ 2 := by nlinarith
  have h2mul : (realignL1 ψ * s3) ^ 2 ≤ realignL1 ψ ^ 2 * Q ψ := by
    have : (realignL1 ψ * s3) ^ 2 = realignL1 ψ ^ 2 * s3 ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  linarith

theorem realignPosSum_sub_realignNegSum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    realignPosSum ψ - realignNegSum ψ = 1 := by
  unfold realignPosSum realignNegSum realignPosSet realignNegSet
  rw [sum_neg_distrib, sub_neg_eq_add]
  have hsplit : (∑ i : F2, realignEv ψ i) =
      (∑ i ∈ univ.filter (fun i => 0 < realignEv ψ i), realignEv ψ i) +
      (∑ i ∈ univ.filter (fun i => realignEv ψ i < 0), realignEv ψ i) := by
    have hdisj : Disjoint (univ.filter fun i : F2 => 0 < realignEv ψ i)
        (univ.filter fun i : F2 => realignEv ψ i < 0) := by
      rw [disjoint_left]; intro i hp hn'; simp only [mem_filter] at hp hn'; linarith
    rw [← sum_union hdisj]
    refine (Finset.sum_subset (subset_univ _) fun i _ hi => ?_).symm
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hi
    linarith
  rw [← hsplit]; exact realignEv_sum ψ hn

theorem realignPosSum_add_realignNegSum (ψ : F2 → ℂ) :
    realignPosSum ψ + realignNegSum ψ = realignL1 ψ := by
  unfold realignPosSum realignNegSum realignPosSet realignNegSet realignL1
  have hp : (∑ i ∈ univ.filter (fun i : F2 => 0 < realignEv ψ i), realignEv ψ i) =
      ∑ i ∈ univ.filter (fun i : F2 => 0 < realignEv ψ i), |realignEv ψ i| :=
    sum_congr rfl fun i hi => by
      simp only [mem_filter] at hi; exact (abs_of_pos hi.2).symm
  have hneg : (∑ i ∈ univ.filter (fun i : F2 => realignEv ψ i < 0), -realignEv ψ i) =
      ∑ i ∈ univ.filter (fun i : F2 => realignEv ψ i < 0), |realignEv ψ i| :=
    sum_congr rfl fun i hi => by
      simp only [mem_filter] at hi; exact (abs_of_neg hi.2).symm
  rw [hp, hneg]
  have hdisj : Disjoint (univ.filter fun i : F2 => 0 < realignEv ψ i)
      (univ.filter fun i : F2 => realignEv ψ i < 0) := by
    rw [disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; linarith
  rw [← sum_union hdisj]
  refine Finset.sum_subset (subset_univ _) fun i _ hi => ?_
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hi
  have h0 : realignEv ψ i = 0 := by linarith
  simp [h0]

/-- Trace-norm and negativity lower bounds whenever `purity ψ < 49 / 625`:
`‖realign ψ‖₁ > 25 / 7`, `S₊ > 16 / 7`, `S₋ > 9 / 7`. -/
theorem realign_negativity_gt_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    25 / 7 < realignL1 ψ ∧ 16 / 7 < realignPosSum ψ ∧ 9 / 7 < realignNegSum ψ := by
  have hL1_nn : 0 ≤ realignL1 ψ := sum_nonneg fun _ _ => abs_nonneg _
  have hQ_le : Q ψ ≤ purity ψ := Q_le_purity ψ
  have h1 : 1 ≤ realignL1 ψ ^ 2 * Q ψ := realignL1_sq_mul_Q_ge_one ψ hn
  have hL1_gt : 25 / 7 < realignL1 ψ := by
    by_contra hle; push Not at hle
    have hQ_lt : Q ψ < 49 / 625 := lt_of_le_of_lt hQ_le hbad
    have hsq : realignL1 ψ ^ 2 ≤ (25 / 7 : ℝ) ^ 2 := by nlinarith only [hL1_nn, hle]
    by_cases h0 : realignL1 ψ = 0
    · rw [h0] at h1; norm_num at h1
    · have hpos : 0 < realignL1 ψ ^ 2 := sq_pos_of_ne_zero h0
      have hmul_lt : realignL1 ψ ^ 2 * Q ψ < realignL1 ψ ^ 2 * (49 / 625) :=
        mul_lt_mul_of_pos_left hQ_lt hpos
      linarith only [h1, hmul_lt, hsq]
  have hsub := realignPosSum_sub_realignNegSum ψ hn
  have hadd := realignPosSum_add_realignNegSum ψ
  refine ⟨hL1_gt, by linarith, by linarith⟩

/-- Coupled quadratic and quartic spectral inertia inequalities on `(k₊, k₋)` whenever
`purity ψ < 49 / 625`. -/
theorem realign_inertia_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    let kp : ℝ := (realignPosSet ψ).card
    let km : ℝ := (realignNegSet ψ).card
    0 < kp ∧ 0 < km ∧
    256 / kp + 81 / km < 49 ∧
    65536 / kp ^ 3 + 6561 / km ^ 3 < 117649 / 625 := by
  intro kp km
  obtain ⟨_, hSp, hSm⟩ := realign_negativity_gt_of_lt_49_625 ψ hn hbad
  have hkp_pos : 0 < kp := by
    by_contra h0
    have hkp0 : ((realignPosSet ψ).card : ℝ) ≤ 0 := not_lt.mp h0
    have hcard0 : (realignPosSet ψ).card = 0 := by
      have : (realignPosSet ψ).card ≤ 0 := by exact_mod_cast hkp0
      omega
    have hempty : realignPosSet ψ = ∅ := card_eq_zero.mp hcard0
    have hsp0 : realignPosSum ψ = 0 := by unfold realignPosSum; rw [hempty, sum_empty]
    linarith
  have hkm_pos : 0 < km := by
    by_contra h0
    have hkm0 : ((realignNegSet ψ).card : ℝ) ≤ 0 := not_lt.mp h0
    have hcard0 : (realignNegSet ψ).card = 0 := by
      have : (realignNegSet ψ).card ≤ 0 := by exact_mod_cast hkm0
      omega
    have hempty : realignNegSet ψ = ∅ := card_eq_zero.mp hcard0
    have hsm0 : realignNegSum ψ = 0 := by unfold realignNegSum; rw [hempty, sum_empty]
    linarith
  have hdisj : Disjoint (realignPosSet ψ) (realignNegSet ψ) := by
    rw [disjoint_left]; intro i h1 h2
    simp only [realignPosSet, realignNegSet, mem_filter] at h1 h2; linarith
  -- L1 -> L2 Cauchy-Schwarz on P+ and P-
  have hcs_p2 := sq_sum_le_card_mul_sum_sq (s := realignPosSet ψ) (f := fun i => realignEv ψ i)
  have hcs_m2 := sq_sum_le_card_mul_sum_sq (s := realignNegSet ψ) (f := fun i => -realignEv ψ i)
  have hneg_sq : (∑ i ∈ realignNegSet ψ, (-realignEv ψ i) ^ 2) =
      ∑ i ∈ realignNegSet ψ, realignEv ψ i ^ 2 := sum_congr rfl fun _ _ => by ring
  rw [hneg_sq] at hcs_m2
  set E2p := ∑ i ∈ realignPosSet ψ, realignEv ψ i ^ 2
  set E2m := ∑ i ∈ realignNegSet ψ, realignEv ψ i ^ 2
  have hE2_le : E2p + E2m ≤ 1 := by
    rw [← sum_union hdisj, ← realignEv_sum_sq ψ hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hdiv_p2 : realignPosSum ψ ^ 2 / kp ≤ E2p := by
    rw [div_le_iff₀ hkp_pos]; change realignPosSum ψ ^ 2 ≤ kp * E2p at hcs_p2; linarith
  have hdiv_m2 : realignNegSum ψ ^ 2 / km ≤ E2m := by
    rw [div_le_iff₀ hkm_pos]; change realignNegSum ψ ^ 2 ≤ km * E2m at hcs_m2; linarith
  have hquad : 256 / kp + 81 / km < 49 := by
    have hp_lt : (256 / 49 : ℝ) / kp < realignPosSum ψ ^ 2 / kp := by
      apply div_lt_div_of_pos_right _ hkp_pos; nlinarith
    have hm_lt : (81 / 49 : ℝ) / km < realignNegSum ψ ^ 2 / km := by
      apply div_lt_div_of_pos_right _ hkm_pos; nlinarith
    have hsum_lt : (256 / 49 : ℝ) / kp + (81 / 49 : ℝ) / km < 1 := by linarith
    have hmul : (256 / 49 : ℝ) / kp * 49 + (81 / 49 : ℝ) / km * 49 = 256 / kp + 81 / km := by ring
    linarith
  -- L2 -> L4 Cauchy-Schwarz on P+ and P-
  have hcs_p4 := sq_sum_le_card_mul_sum_sq (s := realignPosSet ψ) (f := fun i => realignEv ψ i ^ 2)
  have hcs_m4 := sq_sum_le_card_mul_sum_sq (s := realignNegSet ψ) (f := fun i => realignEv ψ i ^ 2)
  have hp4_eq : (∑ i ∈ realignPosSet ψ, (realignEv ψ i ^ 2) ^ 2) =
      ∑ i ∈ realignPosSet ψ, realignEv ψ i ^ 4 := sum_congr rfl fun _ _ => by ring
  have hm4_eq : (∑ i ∈ realignNegSet ψ, (realignEv ψ i ^ 2) ^ 2) =
      ∑ i ∈ realignNegSet ψ, realignEv ψ i ^ 4 := sum_congr rfl fun _ _ => by ring
  rw [hp4_eq] at hcs_p4; rw [hm4_eq] at hcs_m4
  set E4p := ∑ i ∈ realignPosSet ψ, realignEv ψ i ^ 4
  set E4m := ∑ i ∈ realignNegSet ψ, realignEv ψ i ^ 4
  have hE4_lt : E4p + E4m < 49 / 625 := by
    have hle : E4p + E4m ≤ Q ψ := by
      rw [← sum_union hdisj, ← realignEv_sum_pow4 ψ]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    exact lt_of_le_of_lt (hle.trans (Q_le_purity ψ)) hbad
  have hdiv_p4 : realignPosSum ψ ^ 4 / kp ^ 3 ≤ E4p := by
    have hkp3 : 0 < kp ^ 3 := pow_pos hkp_pos 3
    rw [div_le_iff₀ hkp3]
    have h1 : realignPosSum ψ ^ 2 ≤ kp * E2p := hcs_p2
    have h2 : E2p ^ 2 ≤ kp * E4p := hcs_p4
    have hsq1 : (realignPosSum ψ ^ 2) ^ 2 ≤ (kp * E2p) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have hsq2 : kp ^ 2 * E2p ^ 2 ≤ kp ^ 2 * (kp * E4p) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have heq1 : realignPosSum ψ ^ 4 = (realignPosSum ψ ^ 2) ^ 2 := by ring
    have heq2 : (kp * E2p) ^ 2 = kp ^ 2 * E2p ^ 2 := by ring
    have heq3 : kp ^ 2 * (kp * E4p) = E4p * kp ^ 3 := by ring
    linarith
  have hdiv_m4 : realignNegSum ψ ^ 4 / km ^ 3 ≤ E4m := by
    have hkm3 : 0 < km ^ 3 := pow_pos hkm_pos 3
    rw [div_le_iff₀ hkm3]
    have h1 : realignNegSum ψ ^ 2 ≤ km * E2m := hcs_m2
    have h2 : E2m ^ 2 ≤ km * E4m := hcs_m4
    have hsq1 : (realignNegSum ψ ^ 2) ^ 2 ≤ (km * E2m) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have hsq2 : km ^ 2 * E2m ^ 2 ≤ km ^ 2 * (km * E4m) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have heq1 : realignNegSum ψ ^ 4 = (realignNegSum ψ ^ 2) ^ 2 := by ring
    have heq2 : (km * E2m) ^ 2 = km ^ 2 * E2m ^ 2 := by ring
    have heq3 : km ^ 2 * (km * E4m) = E4m * km ^ 3 := by ring
    linarith
  have hcubic : 65536 / kp ^ 3 + 6561 / km ^ 3 < 117649 / 625 := by
    have hkp3 : 0 < kp ^ 3 := pow_pos hkp_pos 3
    have hkm3 : 0 < km ^ 3 := pow_pos hkm_pos 3
    have hp4_lt : (65536 / 2401 : ℝ) < realignPosSum ψ ^ 4 := by
      have hsp2 : (256 / 49 : ℝ) < realignPosSum ψ ^ 2 := by nlinarith
      have hsq : (256 / 49 : ℝ) ^ 2 < (realignPosSum ψ ^ 2) ^ 2 := by nlinarith
      have heq : realignPosSum ψ ^ 4 = (realignPosSum ψ ^ 2) ^ 2 := by ring
      linarith
    have hm4_lt : (6561 / 2401 : ℝ) < realignNegSum ψ ^ 4 := by
      have hsm2 : (81 / 49 : ℝ) < realignNegSum ψ ^ 2 := by nlinarith
      have hsq : (81 / 49 : ℝ) ^ 2 < (realignNegSum ψ ^ 2) ^ 2 := by nlinarith
      have heq : realignNegSum ψ ^ 4 = (realignNegSum ψ ^ 2) ^ 2 := by ring
      linarith
    have h1 : (65536 / 2401 : ℝ) / kp ^ 3 < realignPosSum ψ ^ 4 / kp ^ 3 :=
      div_lt_div_of_pos_right hp4_lt hkp3
    have h2 : (6561 / 2401 : ℝ) / km ^ 3 < realignNegSum ψ ^ 4 / km ^ 3 :=
      div_lt_div_of_pos_right hm4_lt hkm3
    have hsum : (65536 / 2401 : ℝ) / kp ^ 3 + (6561 / 2401 : ℝ) / km ^ 3 < 49 / 625 := by linarith
    have hmul : ((65536 / 2401 : ℝ) / kp ^ 3 + (6561 / 2401 : ℝ) / km ^ 3) * 2401 =
        65536 / kp ^ 3 + 6561 / km ^ 3 := by ring
    linarith
  exact ⟨hkp_pos, hkm_pos, hquad, hcubic⟩

/-- Every strict violation `purity ψ < 49 / 625` has at least `8` strictly positive eigenvalues
of `realign ψ` (`k₊ ≥ 8`). -/
theorem realign_pos_card_ge_8 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    8 ≤ (realignPosSet ψ).card := by
  obtain ⟨hkp_pos, hkm_pos, _, hcubic⟩ := realign_inertia_bounds_of_lt_49_625 ψ hn hbad
  by_contra hlt
  push Not at hlt
  have hle7 : ((realignPosSet ψ).card : ℝ) ≤ 7 := by exact_mod_cast (Nat.lt_succ_iff.mp hlt)
  have hkp3_pos : (0 : ℝ) < ((realignPosSet ψ).card : ℝ) ^ 3 := pow_pos hkp_pos 3
  have hkp3_le : ((realignPosSet ψ).card : ℝ) ^ 3 ≤ 343 := by
    calc ((realignPosSet ψ).card : ℝ) ^ 3 ≤ (7 : ℝ) ^ 3 := pow_le_pow_left₀ hkp_pos.le hle7 3
      _ = 343 := by norm_num
  have hdiv_ge : (65536 / 343 : ℝ) ≤ 65536 / ((realignPosSet ψ).card : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by norm_num) hkp3_pos]; linarith
  have hneg_nn : (0 : ℝ) ≤ 6561 / ((realignNegSet ψ).card : ℝ) ^ 3 := by positivity
  linarith

/-- Every strict violation `purity ψ < 49 / 625` has at least `4` strictly negative eigenvalues
of `realign ψ` (`k₋ ≥ 4`). -/
theorem realign_neg_card_ge_4 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    4 ≤ (realignNegSet ψ).card := by
  obtain ⟨hkp_pos, hkm_pos, _, hcubic⟩ := realign_inertia_bounds_of_lt_49_625 ψ hn hbad
  by_contra hlt
  push Not at hlt
  have hle3 : ((realignNegSet ψ).card : ℝ) ≤ 3 := by exact_mod_cast (Nat.lt_succ_iff.mp hlt)
  have hkm3_pos : (0 : ℝ) < ((realignNegSet ψ).card : ℝ) ^ 3 := pow_pos hkm_pos 3
  have hkm3_le : ((realignNegSet ψ).card : ℝ) ^ 3 ≤ 27 := by
    calc ((realignNegSet ψ).card : ℝ) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ hkm_pos.le hle3 3
      _ = 27 := by norm_num
  have hdiv_ge : (6561 / 27 : ℝ) ≤ 6561 / ((realignNegSet ψ).card : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by norm_num) hkm3_pos]; linarith
  have hpos_nn : (0 : ℝ) ≤ 65536 / ((realignPosSet ψ).card : ℝ) ^ 3 := by positivity
  linarith

end
end QuquintSpectralEnvelope
