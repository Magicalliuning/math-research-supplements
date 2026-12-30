import GeneralPhase

/-!
# Sharpened diagonal lower bound via `∑ p⁴ ≥ c³` and `c ≤ 1/13` coherence thresholds

Liuning Peng (@Magicalliuning), with Antigravity.

Improves `QuquintGeneral.diag_lower` from `(1 - c)²/24 - (24/25)c² + V/2` to the strictly
stronger `(1 - c)²/24 + c³ - c² + V/2` using `c³ ≤ ∑ x, ‖ψ x‖⁸` (two Cauchy–Schwarz steps):
1. Window-free: `(501 / 10000) * diag ψ ≤ off ψ` (`5.01%`, down from `2/39 ≈ 5.128%`)
   implies `49/625 + 1/2000000 ≤ purity ψ` (and same for `cross` / pointwise phase sectors).
2. Minimum-Lagrangian branch (`c ≤ 1/13`):
   - `(123 / 2500) * diag ψ ≤ off ψ` (`4.92%`, within `0.00052` of `FT(Alltop)`'s `0.04868`)
     implies `49/625 + 1/1000000 ≤ purity ψ`;
   - `(1 / 20) * diag ψ ≤ off ψ` (`5%` exact) implies `49/625 + 1/40000 ≤ purity ψ`.
3. Equivalent cross-correlation and pointwise phase-sector corollaries.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintAlignment QuquintPeak QuquintGeneral
namespace QuquintGlobalSharp
noncomputable section

/-- Two Cauchy–Schwarz steps give `c³ ≤ ∑ x, p x ^ 4` for any probability vector `p`. -/
lemma sum_pow4_ge_cube (p : F2 → ℝ) (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x : F2, p x = 1) :
    (∑ x : F2, p x ^ 2) ^ 3 ≤ ∑ x : F2, p x ^ 4 := by
  let c := ∑ x : F2, p x ^ 2
  let s3 := ∑ x : F2, p x ^ 3
  let s4 := ∑ x : F2, p x ^ 4
  have hc_nn : 0 ≤ c := sum_nonneg fun x _ => sq_nonneg (p x)
  have h1 : c ^ 2 ≤ (∑ x : F2, p x) * s3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * p x)
    have hl : (∑ x : F2, Real.sqrt (p x) * (Real.sqrt (p x) * p x)) = c := by
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn x), sq]
    have hr1 : (∑ x : F2, Real.sqrt (p x) ^ 2) = ∑ x : F2, p x :=
      sum_congr rfl fun x _ => Real.sq_sqrt (hnn x)
    have hr2 : (∑ x : F2, (Real.sqrt (p x) * p x) ^ 2) = s3 := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (hnn x)]
      ring
    rw [hl, hr1, hr2] at hcs
    exact hcs
  rw [hsum, one_mul] at h1
  have h2 : s3 ^ 2 ≤ c * s4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => p x) (fun x => p x ^ 2)
    have hl : (∑ x : F2, p x * p x ^ 2) = s3 :=
      sum_congr rfl fun x _ => by ring
    have hr2 : (∑ x : F2, (p x ^ 2) ^ 2) = s4 :=
      sum_congr rfl fun x _ => by ring
    rw [hl, hr2] at hcs
    exact hcs
  have h4 : c ^ 4 ≤ c * s4 := by
    have h1sq : (c ^ 2) ^ 2 ≤ s3 ^ 2 := pow_le_pow_left₀ (sq_nonneg c) h1 2
    linarith [h1sq, h2, show (c ^ 2) ^ 2 = c ^ 4 by ring]
  by_cases hcz : c = 0
  · change c ^ 3 ≤ s4
    rw [hcz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sum_nonneg fun x _ => by positivity
  · have hcpos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hcz)
    have h4' : c * c ^ 3 ≤ c * s4 := by linarith only [h4, show c * c ^ 3 = c ^ 4 by ring]
    exact le_of_mul_le_mul_left h4' hcpos

lemma c_ge_inv25 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 / 25 ≤ C ψ 0 := by
  have hp : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
  have hc : (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) = C ψ 0 := by
    unfold C
    refine sum_congr rfl fun x _ => by rw [add_zero, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun _ => (1 : ℝ)) (fun x => ‖ψ x‖ ^ 2)
  simp_rw [one_mul] at hcs
  rw [hp, hc] at hcs
  have hcard : (∑ _ : F2, (1 : ℝ) ^ 2) = 25 := by simp [F2, ZMod.card]
  rw [hcard] at hcs
  linarith only [hcs]

lemma c_le_one (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    C ψ 0 ≤ 1 := by
  have hp : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
  have hc : C ψ 0 = ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2 := by
    unfold C
    refine sum_congr rfl fun x _ => by rw [add_zero]; ring
  rw [hc]
  have hle : ∀ x : F2, (‖ψ x‖ ^ 2) ^ 2 ≤ ‖ψ x‖ ^ 2 := fun x => by
    have h0 : 0 ≤ ‖ψ x‖ ^ 2 := sq_nonneg _
    have h1 : ‖ψ x‖ ^ 2 ≤ 1 := by
      rw [← hp]
      exact single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun y _ => sq_nonneg _) (mem_univ x)
    nlinarith
  exact (sum_le_sum fun x _ => hle x).trans_eq hp

/-- Strictly stronger diagonal lower bound: `(1 - c)²/24 + c³ - c² + V/2 ≤ diag ψ`.
The improvement over `QuquintGeneral.diag_lower` is `c²(c - 1/25) > 0` for all `c > 1/25`. -/
lemma diag_lower_c3 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let c := C ψ 0
    (1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2 + V ψ / 2 ≤ QuquintGeneral.diag ψ := by
  intro c
  have hdeq := diag_eq ψ
  have hp : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
  have hpow4 : c ^ 3 ≤ ∑ x : F2, ‖ψ x‖ ^ 8 := by
    have h := sum_pow4_ge_cube (fun x => ‖ψ x‖ ^ 2) (fun _ => sq_nonneg _) hp
    have hceq : (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) = c := by
      unfold c C
      refine sum_congr rfl fun x _ => by rw [add_zero, sq]
    have h8eq : (∑ x : F2, (‖ψ x‖ ^ 2) ^ 4) = ∑ x : F2, ‖ψ x‖ ^ 8 :=
      sum_congr rfl fun x _ => by ring
    rw [hceq, h8eq] at h
    exact h
  have hmass : (∑ u ∈ S, C ψ u) = 1 - c := (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 ψ hn).1
  have hV : V ψ = 2 * ((∑ u ∈ S, C ψ u ^ 2) - (1 - c) ^ 2 / 24) := by
    let a := (1 - c) / 24
    have hex (u : F2) : (C ψ u - a) ^ 2 = C ψ u ^ 2 - 2 * a * C ψ u + a ^ 2 := by ring
    change 2 * (∑ u ∈ S, (C ψ u - a) ^ 2) = _
    simp_rw [hex]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmass, sum_const,
      show S.card = 24 by simp [S, F2, ZMod.card], nsmul_eq_mul]
    unfold a
    ring
  rw [hdeq]
  linarith only [hpow4, hV]

/-- Window-free global threshold `α = 501/10000` (`5.01%`), improving `2/39 ≈ 5.128%`. -/
lemma cubic_global_501 (c : ℝ) (hc : 0 ≤ c) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) + 9 / 10000000 ≤
      (501 / 10000 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) := by
  have hid : (501 / 10000 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) -
      13 / 12 * (c - 1 / 25) * (37 / 325 - c) =
      (501 / 10000) * c * (c - 41 / 500) ^ 2 +
      (31306117 / 30000000) * (c - 1283839043 / 15653058500) ^ 2 +
      73344983364717 / 78265292500000000000 := by ring
  have h1 : 0 ≤ (501 / 10000 : ℝ) * c * (c - 41 / 500) ^ 2 := by positivity
  have h2 : 0 ≤ (31306117 / 30000000 : ℝ) * (c - 1283839043 / 15653058500) ^ 2 := by positivity
  linarith only [hid, h1, h2]

/-- On `0 ≤ c ≤ 1/13`, `α = 123/2500 = 0.0492` suffices with margin `1/1000000`. -/
lemma cubic_minLag_492 (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 13) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) + 1 / 1000000 ≤
      (123 / 2500 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) := by
  have hfac : (123 / 2500 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) -
      13 / 12 * (c - 1 / 25) * (37 / 325 - c) - 3 / 2746250 =
      (1 / 13 - c) * (-(123 / 2500) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000) := by
    ring
  have hmid : 0 ≤ -(123 / 2500 : ℝ) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000 := by
    have hcsq : c ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by nlinarith only [hc0, hc1]
    linarith only [hcsq, hc1]
  have hprod : 0 ≤ (1 / 13 - c) *
      (-(123 / 2500 : ℝ) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000) :=
    mul_nonneg (by linarith only [hc1]) hmid
  linarith only [hfac, hprod]

/-- Global window-free bound: `(501 / 10000) * diag ψ ≤ off ψ → 49/625 + 9/10000000 ≤ purity ψ`. -/
theorem global_energy_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : (501 / 10000 : ℝ) * QuquintGeneral.diag ψ ≤ off ψ) :
    49 / 625 + 9 / 10000000 ≤ purity ψ := by
  have hd := diag_lower_c3 ψ hn
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have hc0 : 0 ≤ C ψ 0 := le_trans (by norm_num) (c_ge_inv25 ψ hn)
  have hcub := cubic_global_501 (C ψ 0) hc0
  have hf := QuquintAlignment.formula ψ hn
  linarith only [h, hd, hv, hcub, hf]

/-- Equivalent cross-correlation form of `global_energy_sharp`. -/
theorem global_cross_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : -(9499 / 10000 : ℝ) * QuquintGeneral.diag ψ ≤ cross ψ) :
    49 / 625 + 9 / 10000000 ≤ purity ψ := by
  apply global_energy_sharp ψ hn
  rw [off_eq_diag_add_cross]
  linarith only [h]

/-- Minimum-Lagrangian regime (`c ≤ 1/13`): `(123 / 2500) * diag ψ ≤ off ψ` (`4.92%`) suffices. -/
theorem global_energy_minLag (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 1 / 13) (h : (123 / 2500 : ℝ) * QuquintGeneral.diag ψ ≤ off ψ) :
    49 / 625 + 1 / 1000000 ≤ purity ψ := by
  have hd := diag_lower_c3 ψ hn
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have hc0 : 0 ≤ C ψ 0 := le_trans (by norm_num) (c_ge_inv25 ψ hn)
  have hcub := cubic_minLag_492 (C ψ 0) hc0 hc
  have hf := QuquintAlignment.formula ψ hn
  linarith only [h, hd, hv, hcub, hf]

/-- Clean `5%` threshold on `c ≤ 1/13` with margin `1/40000`. -/
theorem global_energy_minLag_5pct (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 1 / 13) (h : (1 / 20 : ℝ) * QuquintGeneral.diag ψ ≤ off ψ) :
    49 / 625 + 1 / 40000 ≤ purity ψ := by
  have hd := diag_lower_c3 ψ hn
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have hc0 : 0 ≤ C ψ 0 := le_trans (by norm_num) (c_ge_inv25 ψ hn)
  have hfac : (1 / 20 : ℝ) * ((1 - C ψ 0) ^ 2 / 24 + C ψ 0 ^ 3 - C ψ 0 ^ 2) -
      13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) - 69 / 2746250 =
      (1 / 13 - C ψ 0) * (-(1 / 20) * C ψ 0 ^ 2 - (1297 / 1248) * C ψ 0 + 7373 / 81120) := by
    ring
  have hmid : 0 ≤ -(1 / 20 : ℝ) * C ψ 0 ^ 2 - (1297 / 1248) * C ψ 0 + 7373 / 81120 := by
    have hcsq : C ψ 0 ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by nlinarith only [hc0, hc]
    linarith only [hcsq, hc]
  have hprod : 0 ≤ (1 / 13 - C ψ 0) *
      (-(1 / 20 : ℝ) * C ψ 0 ^ 2 - (1297 / 1248) * C ψ 0 + 7373 / 81120) :=
    mul_nonneg (by linarith only [hc]) hmid
  have hcub : 13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) + 1 / 40000 ≤
      (1 / 20 : ℝ) * ((1 - C ψ 0) ^ 2 / 24 + C ψ 0 ^ 3 - C ψ 0 ^ 2) := by
    linarith only [hfac, hprod]
  have hf := QuquintAlignment.formula ψ hn
  linarith only [h, hd, hv, hcub, hf]

private lemma off_of_sector (ψ : F2 → ℂ) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ u ∈ S, ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ x : F2,
      Real.sqrt α * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re) :
    α * QuquintGeneral.diag ψ ≤ off ψ := by
  unfold QuquintGeneral.diag off
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨γ, hγ, hp⟩ := h u hu w hw
  let q := term ψ u w
  have leg : Real.sqrt α * (∑ x, ‖q x‖) ≤ ‖∑ x, q x‖ := by
    have h1 : Real.sqrt α * (∑ x, ‖q x‖) ≤ (γ * ∑ x, q x).re := by
      rw [mul_sum, mul_sum, Complex.re_sum]
      exact sum_le_sum fun x _ => hp x
    apply h1.trans
    simpa only [norm_mul, hγ, one_mul] using Complex.re_le_norm (γ * ∑ x, q x)
  have hs : (∑ x, ‖q x‖ ^ 2) ≤ (∑ x, ‖q x‖) ^ 2 := by
    rw [pow_two (∑ x, ‖q x‖), mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun y => ‖q y‖) (fun y _ => norm_nonneg _) hx) (norm_nonneg _)
  have g := pow_le_pow_left₀ (by positivity) leg 2
  rw [mul_pow, Real.sq_sqrt hα] at g
  exact le_trans (mul_le_mul_of_nonneg_left hs hα) g

/-- Pointwise sector corollary of `global_energy_sharp` (half-angle `arccos(√0.0501) ≈ 77.07°`). -/
theorem global_phase_sharp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : ∀ u ∈ S, ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ x : F2,
      Real.sqrt (501 / 10000) * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re) :
    49 / 625 + 9 / 10000000 ≤ purity ψ :=
  global_energy_sharp ψ hn (off_of_sector ψ (by norm_num) h)

/-- Pointwise sector corollary of `global_energy_minLag` (half-angle `arccos(√0.0492) ≈ 77.19°`). -/
theorem global_phase_minLag (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 1 / 13)
    (h : ∀ u ∈ S, ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ x : F2,
      Real.sqrt (123 / 2500) * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re) :
    49 / 625 + 1 / 1000000 ≤ purity ψ :=
  global_energy_minLag ψ hn hc (off_of_sector ψ (by norm_num) h)

end
end QuquintGlobalSharp
