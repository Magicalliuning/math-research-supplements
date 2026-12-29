import LogCost

/-!
# Shift-Free One-Sided Logarithmic Energy Lower Bound for All `v ≥ 1`

Eliminates ALL dependence on the unknown omitted column `c`, the inverse map `invH`, the active
window `Active(N)`, and the entropy kernel `Φ` from `LogCost.least_omission_log_cost`, producing
a completely shift-free, one-sided theorem in terms ONLY of the concrete negative-column positions
`x(g) = n - g` where `V n (-g) = v`:

* **Early bound (`H1`, shift-free, `a = 1`, >8× weaker than `LRC07`)**:
  `√2 * g - (n - g) ≤ log g + C` whenever `V n (-g) = v` (`g ≥ g₀`).
  By injectivity of `h` on `U`, this implies BOTH:
  1. the uniform early-count bound `#(U ∩ [0, ⌊s⌋]) ≤ s / √2 + (log N + C₁ + 2) / √2 + 1`, and
  2. a FINITE `O(1)` upper bound on the ENTIRE early-mark `Φ`-cost (`i ≤ √2 h(i)`), via the
     elementary telescoping bound `∑ (log k)² / k² ≤ ∑ 16 / (k √k) ≤ 32`.
* **Late weighted `L²` lower bound (`H2`, shift-free, purely quadratic)**:
  The remaining `(1 / 2 - μ / √2) log N > (1 / 100) log N` of `Φ`-cost MUST be carried entirely
  by late marks `x(g) > √2 g`, forcing
  `(3 / 50) * log M ≤ ∑_{g = g₀}^M (max 0 (x g - √2 g))² / g² + K_sf`
  for all sufficiently large `M`!

Zero `sorry`, zero `set_option`, default 200,000 heartbeats.
-/

namespace OMA.ShiftFreeLogCost
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open OMA.LogCost
open scoped Classical

section Sec_ShiftFreeElem

lemma s2_lt_1415 : s2 < 1415 / 1000 := by
  have h1 : s2 ^ 2 < (1415 / 1000 : ℝ) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

lemma u0_mul_v0_lt_quarter : u0 * v0 < 1 / 4 := by
  have h1 : u0 * v0 = 3 * s2 - 4 := by
    unfold u0 v0; nlinarith [s2_sq]
  linarith [s2_lt_1415]

/-- Elementary bound `Phi z ≤ u0 * v0 * (z - 1)² / z` for all `z > 0`. -/
lemma Phi_le_quad {z : ℝ} (hz : 0 < z) :
    Phi z ≤ u0 * v0 * (z - 1) ^ 2 / z := by
  unfold Phi
  have hnn : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u0 * v0 * (z - 1) ^ 2 / z by linarith)
  linarith

/-- Elementary `log x ≤ 4 √(√x)` for all `x > 0` (avoids `rpow`). -/
lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hsq1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsq1
  have hle := Real.log_le_sub_one_of_pos hsq2
  rw [Real.log_sqrt hsq1.le, Real.log_sqrt hx.le] at hle
  linarith

/-- Elementary `log² x ≤ 16 √x` for all `1 ≤ x`. -/
lemma log_sq_le_16_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 := log_le_four_sqrt_sqrt hx0
  have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg (Real.sqrt x)]

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / k² ≤ 1 - 1 / max 1 M` (hence `≤ 1`). -/
lemma sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 - 1 / ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
        push_cast; nlinarith
      linarith

/-- Elementary finite telescoping bound `∑_{k ∈ Icc 2 M} 1 / (k √k) ≤ 2 - 2 / √(max 1 M)` (hence `≤ 2`). -/
lemma sum_inv_mul_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 - 2 / Real.sqrt ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hsm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        push_cast at h1 ⊢; nlinarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
        have hnum : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
          field_simp [hsm_pos.ne', hsm1_pos.ne', hsum_pos.ne']
          linarith [hsq_diff]
        rw [hnum]
        have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by positivity
        have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1_pos.le
          have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hsm_le, hsm1_pos, hsq1]
          have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            linarith
          nlinarith [h1, h2, hsm_pos, hsm1_pos]
        rw [div_le_div_iff₀ (mul_pos hm1_pos hsm1_pos) hden_pos]
        linarith
      linarith

lemma log_six_le_two : Real.log 6 ≤ 2 := by
  have h3 : Real.log 3 ≤ 6 / 5 := by
    have : (3 : ℝ) ≤ Real.exp (6 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h2 : Real.log 2 ≤ 4 / 5 := by
    have : (2 : ℝ) ≤ Real.exp (4 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end Sec_ShiftFreeElem

section Sec_ShiftFreeHelpers

/-- Helper 1: Uniform early-count bound on `[0, N]` from a one-sided logarithmic early bound
`s2 * k - invH k ≤ log k + C₁` and injectivity of `h` on `U`. -/
lemma shift_free_early_cnt (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (hN : max (Nat.ceil C₁ + 2) 2 ≤ N)
    (s : ℝ) (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ)) :
    (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 + 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hC1_le_N : C₁ ≤ (N : ℝ) := by
    have h1 : C₁ ≤ (Nat.ceil C₁ : ℝ) := Nat.le_ceil C₁
    have h2 : (Nat.ceil C₁ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  let B : ℕ := ⌊(s + (Real.log (N : ℝ) + C₁ + 2)) / s2⌋₊
  have hinj : Set.InjOn h (((range (⌊s⌋₊ + 1)).filter U : Finset ℕ) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    exact hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq
  have hmaps : (((range (⌊s⌋₊ + 1)).filter U).image h) ⊆ Icc 1 B := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hUi : U i := (mem_filter.mp hi).2
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hi_le_s : (i : ℝ) ≤ s := by
      have h1 : i ≤ ⌊s⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hs0)
    have he := hearly_k (h i) hk1
    rw [hinv_eq i hUi] at he
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    have hlog_le_k : Real.log (h i : ℝ) ≤ (h i : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hu0_ge : (1 / 3 : ℝ) ≤ u0 := by unfold u0; linarith [s2_gt]
    have hk_crude : (h i : ℝ) ≤ 6 * (N : ℝ) := by
      have h1 : u0 * (h i : ℝ) ≤ (i : ℝ) + C₁ := by unfold u0; linarith
      nlinarith [hi_le_s, hsN, hC1_le_N, hu0_ge]
    have hlog_hi : Real.log (h i : ℝ) ≤ Real.log (N : ℝ) + 2 := by
      have h1 : Real.log (h i : ℝ) ≤ Real.log (6 * (N : ℝ)) :=
        Real.log_le_log hk_pos hk_crude
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith [log_six_le_two]
    have hk_le_frac : (h i : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 := by
      rw [le_div_iff₀ s2_pos]; linarith
    exact mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le_frac⟩
  have hcard : ((range (⌊s⌋₊ + 1)).filter U).card ≤ B := by
    calc ((range (⌊s⌋₊ + 1)).filter U).card
        = (((range (⌊s⌋₊ + 1)).filter U).image h).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 B).card := card_le_card hmaps
      _ = B := by rw [Nat.card_Icc]; omega
  have hB_le : (B : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 :=
    Nat.floor_le (div_nonneg (by linarith) s2_pos.le)
  have hcardR : (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcard
  have hdiv_add : (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 =
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 := add_div _ _ _
  linarith

/-- Helper 2: Pointwise early-mark `Φ`-cost bound for `k > K_e`. -/
lemma early_phi_pointwise {k i : ℕ} {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hk_gt : max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4 < k)
    (hi1 : 1 ≤ i) (hi_le : (i : ℝ) ≤ s2 * (k : ℝ))
    (he_i : s2 * (k : ℝ) - (i : ℝ) ≤ Real.log (k : ℝ) + C₁) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
  have hk_ge4 : 4 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge_sq : (2 * (4 + C₁)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (2 * (4 + C₁)) ^ 2 ≤ (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) + 4 ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hk_gt.le
    linarith
  have hsq_ge : 2 * (4 + C₁) ≤ Real.sqrt (k : ℝ) := by
    have hnn : 0 ≤ 2 * (4 + C₁) := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hk_ge_sq
  have hsq4_le : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
    calc Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (Real.sqrt (k : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (k : ℝ) := Real.sqrt_sq (by linarith)
  have hlog_le := log_le_four_sqrt_sqrt hk_pos
  have hdev_le : Real.log (k : ℝ) + C₁ ≤ (1 / 2 : ℝ) * (k : ℝ) := by
    have hsq_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk_pos.le
    have h1 : Real.log (k : ℝ) + C₁ ≤ (4 + C₁) * Real.sqrt (k : ℝ) := by
      have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
      nlinarith [hlog_le, hsq4_le, hC₁_nn]
    nlinarith [hsq_ge, hsq_mul, h1]
  have hi_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) := by
    nlinarith [s2_gt, hk_pos, he_i, hdev_le]
  let z := (i : ℝ) / (s2 * (k : ℝ))
  have hz_ge : (1 / 3 : ℝ) ≤ z := by
    dsimp [z]; rw [div_le_div_iff₀ (by norm_num) (mul_pos s2_pos hk_pos)]
    nlinarith [s2_lt, hi_ge]
  have hz_pos : 0 < z := by linarith
  have hphi_q := Phi_le_quad hz_pos
  have h1mz : (z - 1) ^ 2 = (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    dsimp [z]
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hdev_sq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ 2 * (Real.log (k : ℝ)) ^ 2 + 2 * C₁ ^ 2 := by
    have hnn : 0 ≤ s2 * (k : ℝ) - (i : ℝ) := by linarith
    have hsq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ (Real.log (k : ℝ) + C₁) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log (k : ℝ) - C₁)]
  have hlog_sq := log_sq_le_16_sqrt (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have huv : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hphi_bd1 : Phi z ≤ (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
    have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
    have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ 3 * u0 * v0 * (z - 1) ^ 2 := by
      rw [div_le_iff₀ hz_pos]
      have h1 : u0 * v0 * (z - 1) ^ 2 * 1 ≤ u0 * v0 * (z - 1) ^ 2 * (3 * z) :=
        mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      linarith
    have hdiv_le2 : u0 * v0 * (z - 1) ^ 2 / z ≤
        3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) := by
      rwa [← h1mz]
    have hsq_nn : 0 ≤ (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by positivity
    have hrew1 : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) =
        (3 / 2 * (u0 * v0)) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hrew2 : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 =
        (3 / 8 : ℝ) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hfrac : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
      rw [hrew1, hrew2]; nlinarith only [huv, hsq_nn]
    exact hphi_q.trans (hdiv_le2.trans hfrac)
  have hnum : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤
      12 * Real.sqrt (k : ℝ) + C₁ ^ 2 := by nlinarith only [hdev_sq, hlog_sq]
  have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (k : ℝ))
  have hrhs : (12 * Real.sqrt (k : ℝ) + C₁ ^ 2) / (k : ℝ) ^ 2 =
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    field_simp [hk_pos.ne', hsq_pos.ne']
    nlinarith only [hsq_sq]
  have _ := hi1
  linarith only [hphi_bd1, hdiv, hrhs]

/-- Helper 3: Entire early-mark `Φ`-cost sum is bounded by a fixed constant `K_early_tot` independent of `N`. -/
lemma shift_free_early_phi_bd (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (Early : Finset ℕ)
    (hE_U : ∀ i ∈ Early, U i) (hE_le : ∀ i ∈ Early, (i : ℝ) ≤ s2 * (h i : ℝ)) :
    let K_e := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
    (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
        24 + C₁ ^ 2 := by
  intro K_e
  have hinj_E : Set.InjOn h (Early : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hE_U i₁ h1) (hE_U i₂ h2) heq
  let E_k := Early.image h
  have hrew_E : (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) := by
    rw [sum_image hinj_E]
    apply sum_le_sum; intro i hi
    have hUi : U i := hE_U i hi
    have hi_le : (i : ℝ) ≤ s2 * (h i : ℝ) := hE_le i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hmin_eq : min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) = (i : ℝ) :=
      min_eq_left (hi_le.trans (le_max_right _ _))
    rw [hmin_eq, hinv_eq i hUi]
    by_cases hks : h i ≤ K_e
    · simp only [hks, ↓reduceIte]; exact le_rfl
    · simp only [hks, ↓reduceIte]
      by_cases hi1 : 1 ≤ i
      · simp only [hi1, ↓reduceIte]
        have he_i := hearly_k (h i) hk1
        rw [hinv_eq i hUi] at he_i
        exact early_phi_pointwise hC₁_nn (by omega) hi1 hi_le he_i
      · simp only [hi1, ↓reduceIte]; positivity
  let M_max := E_k.sup id + 2
  have hEk_sub1 : E_k.filter (fun k => k ≤ K_e) ⊆ Icc 1 K_e := by
    intro k hk
    obtain ⟨hkE, hkle⟩ := mem_filter.mp hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hkE
    exact mem_Icc.mpr ⟨hh_pos i (hE_U i hi), hkle⟩
  have hEk_sub2 : E_k.filter (fun k => ¬ (k ≤ K_e)) ⊆ Icc 2 M_max := by
    intro k hk
    obtain ⟨hkE, hkgt⟩ := mem_filter.mp hk
    have hk2 : 2 ≤ k := by dsimp [K_e] at hkgt; omega
    have hkle : k ≤ M_max := le_trans (le_sup (f := id) hkE) (by dsimp [M_max]; omega)
    exact mem_Icc.mpr ⟨hk2, hkle⟩
  have hsplit_Ek : (∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) =
      (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
      (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)), (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) := by
    rw [← sum_filter_add_sum_filter_not E_k (fun k => k ≤ K_e)]
    congr 1
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
  have h1_le : (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) ≤
      ∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0 := by
    apply sum_le_sum_of_subset_of_nonneg hEk_sub1
    intro k hk _
    split_ifs with h1
    · have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hi1 : (0 : ℝ) < (invH k : ℝ) := by exact_mod_cast h1
      exact Phi_nonneg (div_pos hi1 (mul_pos s2_pos hk1))
    · exact le_rfl
  have h2_le : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
        (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤ 24 + C₁ ^ 2 := by
    have hsub : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
          (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤
        ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) :=
      sum_le_sum_of_subset_of_nonneg hEk_sub2 (fun k _ _ => by positivity)
    have hsum_rhs : ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) =
        (∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ))) +
        (∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2)) := sum_add_distrib
    have hA_eq : ∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) =
        12 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hB_eq : ∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2) =
        C₁ ^ 2 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hA_bd := sum_inv_mul_sqrt_le M_max
    have hB_bd := sum_inv_sq_le M_max
    have hA_2 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
      have : 0 ≤ 2 / Real.sqrt ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    have hB_1 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
      have : 0 ≤ 1 / ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    nlinarith only [hsub, hsum_rhs, hA_eq, hB_eq, hA_2, hB_1, sq_nonneg C₁]
  linarith [hrew_E, hsplit_Ek, h1_le, h2_le]

/-- Helper 4: Pointwise late-mark shift-removal bound. -/
lemma late_phi_pointwise {k g xg : ℕ} {c : ℤ}
    (hk_pos_n : 0 < k) (hg_pos_n : 0 < g)
    (habs_le : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c)
    (hk_late : s2 * (k : ℝ) < (xg : ℝ)) :
    u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      (1 / 6 : ℝ) * (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 +
        11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have h1 : 20 * (c.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs_le
    have hc_ge : -(c.natAbs : ℝ) ≤ (c : ℝ) := by
      have : -(c.natAbs : ℤ) ≤ c := by omega
      exact_mod_cast this
    linarith
  have hinv_k_le : (1 : ℝ) / (k : ℝ) ^ 2 ≤ (441 / 400 : ℝ) / (g : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (sq_pos_of_pos hg_pos)]
    nlinarith [hg_le_k, hg_pos, hk_pos]
  have hsq_eq : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hshift_split : (xg : ℝ) - s2 * (k : ℝ) ≤
      max 0 ((xg : ℝ) - s2 * (g : ℝ)) + s2 * |(c : ℝ)| := by
    have h1 : (xg : ℝ) - s2 * (k : ℝ) = ((xg : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
      rw [hgR]; ring
    have h2 : - (c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
    have h3 : (xg : ℝ) - s2 * (g : ℝ) ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_right _ _
    nlinarith [s2_pos]
  have hdiff_nn : 0 ≤ (xg : ℝ) - s2 * (k : ℝ) := by linarith
  have hsq_cs : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤
      (11 / 10 : ℝ) * (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 + 22 * (c : ℝ) ^ 2 := by
    let a := max 0 ((xg : ℝ) - s2 * (g : ℝ))
    let b := s2 * |(c : ℝ)|
    have h1 : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (a + b) ^ 2 := by
      have ha_nn : 0 ≤ a := le_max_left _ _
      have hb_nn : 0 ≤ b := mul_nonneg s2_pos.le (abs_nonneg _)
      nlinarith
    have h2 : (a + b) ^ 2 ≤ (11 / 10 : ℝ) * a ^ 2 + 11 * b ^ 2 := by
      nlinarith [sq_nonneg (a - 10 * b)]
    have hb2 : b ^ 2 = 2 * (c : ℝ) ^ 2 := by
      dsimp [b]; rw [mul_pow, s2_sq, sq_abs]
    nlinarith
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  rw [hsq_eq]
  have hstep1 : u0 * v0 * (((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
      (u0 * v0 * (11 / 20)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * (1 / (k : ℝ) ^ 2)) +
      11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsq_cs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)) huv_nn
    have heq : u0 * v0 * (((11 / 10 : ℝ) * (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 + 22 * (c : ℝ) ^ 2) / (2 * (k : ℝ) ^ 2)) =
        (u0 * v0 * (11 / 20)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * (1 / (k : ℝ) ^ 2)) +
        11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
    linarith
  have hstep2 : (u0 * v0 * (11 / 20)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * (1 / (k : ℝ) ^ 2)) ≤
      (1 / 6 : ℝ) * (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by
    have hm_nn : 0 ≤ (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 := sq_nonneg _
    have hmul1 : (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * (1 / (k : ℝ) ^ 2) ≤
        (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * ((441 / 400 : ℝ) / (g : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hinv_k_le hm_nn
    have hmul2 : (u0 * v0 * (11 / 20)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * (1 / (k : ℝ) ^ 2)) ≤
        (u0 * v0 * (11 / 20) * (441 / 400)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hmul1 (by positivity : (0 : ℝ) ≤ u0 * v0 * (11 / 20))
      have hrew : (u0 * v0 * (11 / 20)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 * ((441 / 400 : ℝ) / (g : ℝ) ^ 2)) =
          (u0 * v0 * (11 / 20) * (441 / 400)) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2) := by ring
      linarith only [h1, hrew]
    have hcoef : u0 * v0 * (11 / 20) * (441 / 400) ≤ 1 / 6 := by nlinarith only [huv_lt]
    have hq_nn : 0 ≤ (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by positivity
    have hrew2 : (1 / 6 : ℝ) * ((max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2) =
        (1 / 6 : ℝ) * (max 0 ((xg : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by ring
    nlinarith only [hmul2, hcoef, hq_nn, hrew2]
  linarith

/-- Helper 5: Entire late-mark `Φ`-cost sum is bounded by `K_late_err + (1 / 6) * L²(Icc g₀ (N + J))`. -/
lemma shift_free_late_phi_bd (U : ℕ → Prop) [DecidablePred U] (h invH x : ℕ → ℕ)
    (c : ℤ) (g₀ K_sh N : ℕ)
    (hKsh_ge : max (max (g₀ + c.toNat + 2) (20 * c.natAbs + 2)) 2 ≤ K_sh)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (hinvH : ∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k)
    (hshift_id : ∀ k, K_sh ≤ k →
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g)
    (Late : Finset ℕ)
    (hL_sub : Late ⊆ (range N).filter U ∪ (Icc 1 N).image invH)
    (hL_U : ∀ i ∈ Late, U i) (hL_gt : ∀ i ∈ Late, s2 * (h i : ℝ) < (i : ℝ)) :
    (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
        11 * u0 * v0 * (c : ℝ) ^ 2 +
        (1 / 6 : ℝ) * ∑ g ∈ Icc g₀ (N + (-c).toNat),
          (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by
  have hinj_L : Set.InjOn h (Late : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hL_U i₁ h1) (hL_U i₂ h2) heq
  let L_k := Late.image h
  have hLk_sub : L_k ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hAct_i := hL_sub hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i (hL_U i hi)
    have hkN : h i ≤ N := by
      rcases mem_union.mp hAct_i with hi1 | hi2
      · have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast mem_range.mp (mem_filter.mp hi1).1
        have : (h i : ℝ) < (N : ℝ) := by nlinarith [s2_gt, hgt, hiN]
        exact_mod_cast this.le
      · obtain ⟨k', hk', heq⟩ := mem_image.mp hi2
        have : h i = k' := by rw [← heq]; exact (hinvH k' (mem_Icc.mp hk').1).2
        rw [this]; exact (mem_Icc.mp hk').2
    exact mem_Icc.mpr ⟨hk1, hkN⟩
  have hrew_L : (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    rw [sum_image hinj_L]
    apply sum_le_sum; intro i hi
    have hUi := hL_U i hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    rw [hinv_eq i hUi]
    split_ifs with hi1
    · let z := min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))
      have hz_ge1 : 1 ≤ z := by
        dsimp [z]; rw [one_le_div (mul_pos s2_pos hk_pos)]
        exact le_min hgt.le (le_max_right _ _)
      have hz_le : z ≤ (i : ℝ) / (s2 * (h i : ℝ)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (mul_pos s2_pos hk_pos).le
      have hq := Phi_le_quad (show 0 < z by linarith)
      have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
      have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ u0 * v0 * (z - 1) ^ 2 := by
        rw [div_le_iff₀ (show 0 < z by linarith)]
        have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hz_ge1 hprod_nn
        linarith only [h1]
      have hsq_le : (z - 1) ^ 2 ≤ ((i : ℝ) / (s2 * (h i : ℝ)) - 1) ^ 2 := by
        nlinarith [hz_ge1, hz_le]
      exact hq.trans (hdiv_le.trans (mul_le_mul_of_nonneg_left hsq_le huv_nn))
    · have := u0_pos; have := v0_pos; positivity
  have hsplit_Lk : ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      (∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
      (∑ k ∈ L_k.filter (fun k => ¬ (k ≤ K_sh)), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) :=
    (sum_filter_add_sum_filter_not L_k (fun k => k ≤ K_sh) _).symm
  have hL1 : ∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      ∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩
    · intro k _ _; have := u0_pos; have := v0_pos; positivity
  let L_big := L_k.filter (fun k => ¬ (k ≤ K_sh))
  have hL2_sub : L_big ⊆ Icc K_sh N := by
    intro k hk
    exact mem_Icc.mpr ⟨by have := (mem_filter.mp hk).2; omega, (mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).2⟩
  let shiftG (k : ℕ) : ℕ := ((k : ℤ) - c).toNat
  have hL2_term (k : ℕ) (hk : k ∈ L_big) :
      u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (1 / 6 : ℝ) * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ))) ^ 2 / (shiftG k : ℝ) ^ 2 +
          11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hk_ge : K_sh ≤ k := (mem_Icc.mp (hL2_sub hk)).1
    have hk_late : s2 * (k : ℝ) < (invH k : ℝ) := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hk).1
      rw [hinv_eq i (hL_U i hi)]
      exact hL_gt i hi
    obtain ⟨_, hg2, hg_int, hinv_x⟩ := hshift_id k hk_ge
    rw [hinv_x] at hk_late ⊢
    have hk_pos_n : 0 < k := by
      have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
      omega
    have h20 : 20 * c.natAbs ≤ k := by
      have h1 : 20 * c.natAbs + 2 ≤ K_sh := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKsh_ge
      omega
    exact late_phi_pointwise hk_pos_n (by dsimp [shiftG]; omega) h20 hg_int hk_late
  have hL2_sum := sum_le_sum hL2_term
  rw [sum_add_distrib] at hL2_sum
  have hinj_G : Set.InjOn shiftG (L_big : Set ℕ) := by
    intro k₁ h1 k₂ h2 heq
    have h1' := (hshift_id k₁ (mem_Icc.mp (hL2_sub h1)).1).2.2.1
    have h2' := (hshift_id k₂ (mem_Icc.mp (hL2_sub h2)).1).2.2.1
    dsimp [shiftG] at heq; omega
  have hG_sub : L_big.image shiftG ⊆ Icc g₀ (N + (-c).toNat) := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    have hk_Icc := hL2_sub hk
    have hsh := hshift_id k (mem_Icc.mp hk_Icc).1
    have hkN : k ≤ N := (mem_Icc.mp hk_Icc).2
    refine mem_Icc.mpr ⟨hsh.1, ?_⟩
    dsimp [shiftG]; omega
  have hG_bd : (∑ k ∈ L_big, (1 / 6 : ℝ) * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ))) ^ 2 / (shiftG k : ℝ) ^ 2) ≤
      (1 / 6 : ℝ) * ∑ g ∈ Icc g₀ (N + (-c).toNat), (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by
    have h1 : (∑ k ∈ L_big, (1 / 6 : ℝ) * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ))) ^ 2 / (shiftG k : ℝ) ^ 2) =
        (1 / 6 : ℝ) * ∑ g ∈ L_big.image shiftG, (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by
      rw [sum_image hinj_G, mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg hG_sub (fun g _ _ => by positivity)
  have hErr_sub : L_big ⊆ Icc 2 N := by
    intro k hk
    have hk_Icc := hL2_sub hk
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hk_Icc).1; omega, (mem_Icc.mp hk_Icc).2⟩
  have hErr_bd : (∑ k ∈ L_big, 11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 11 * u0 * v0 * (c : ℝ) ^ 2 := by
    have huv_nn : 0 ≤ 11 * u0 * v0 * (c : ℝ) ^ 2 := by
      have := u0_pos; have := v0_pos; positivity
    have hsub : (∑ k ∈ L_big, 11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        ∑ k ∈ Icc 2 N, 11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hErr_sub (fun k _ _ => by positivity)
    have hfac : ∑ k ∈ Icc 2 N, 11 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
        (11 * u0 * v0 * (c : ℝ) ^ 2) * ∑ k ∈ Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hsq1 := sum_inv_sq_le N
    have hpos : (0 : ℝ) ≤ 1 / ((max 1 N : ℕ) : ℝ) := by positivity
    nlinarith [hsub, hfac, hsq1, hpos, huv_nn]
  linarith [hrew_L, hsplit_Lk, hL1, hL2_sum, hG_bd, hErr_bd]

end Sec_ShiftFreeHelpers

section Sec_ShiftFreeMain

/-- Shift-free one-sided logarithmic weighted `L²` lower bound:
For ANY value `v : ℕ` with ray-indexed rows `r`, ANY least omitted column `c : ℤ` (`mc`, `hleft`),
and ANY negative-column position sequence `x : ℕ → ℕ` satisfying `V (x g + g) (-g) = v` for all
`g ≥ g₀`, if the one-sided early bound `√2 * g - x g ≤ log g + C_e` holds for all `g ≥ g₀`,
then there exist `M₀ : ℕ` and `K_sf : ℝ` such that for ALL `M ≥ M₀`,
`(3 / 50) * log M ≤ ∑_{g ∈ Icc g₀ M} (max 0 (x g - √2 g))² / g² + K_sf`! -/
theorem least_omission_shift_free_l2_lower {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e) :
    ∃ (M₀ : ℕ) (K_sf : ℝ), ∀ M : ℕ, M₀ ≤ M →
      (3 / 50 : ℝ) * Real.log (M : ℝ) ≤
        (∑ g ∈ Icc g₀ M, (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2) + K_sf := by
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  let K_sh : ℕ := max (max (g₀ + C + 2) (20 * c.natAbs + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g := by
    intro g
    have hk_ge1 : 1 ≤ k := by dsimp [K_sh] at hk; omega
    have hg_int : (g : ℤ) = (k : ℤ) - c := by dsimp [g, K_sh, C] at hk ⊢; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh, C] at hk; omega
    have hV_eq := hx g hg0
    let n := x g + g
    have hi_le : x g ≤ 2 * n := by dsimp [n]; omega
    have ha_eq : a (n * n + x g) = v := by
      unfold V at hV_eq
      have heq_int : (n : ℤ) ^ 2 + (n : ℤ) + -(g : ℤ) = ((n * n + x g : ℕ) : ℤ) := by
        dsimp [n]; ring
      rw [heq_int, Int.toNat_natCast] at hV_eq
      exact hV_eq
    have hrx : r (x g) = n :=
      actual_left_injective (hr (x g)).1 hi_le ((hr (x g)).2.trans ha_eq.symm)
    have hUx : U (x g) := by dsimp [U, J, C]; omega
    have hhx : h (x g) = k := by dsimp [h, J, C]; omega
    have hinv_x : invH k = x g :=
      hh_inj _ _ (hinvH k hk_ge1).1 hUx ((hinvH k hk_ge1).2.trans hhx.symm)
    exact ⟨hg0, hg2, hg_int, hinv_x⟩
  let C₁ : ℝ := max (C_e + 1 + s2 * (c.natAbs : ℝ)) (s2 * (K_sh : ℝ))
  have hC₁_nn : 0 ≤ C₁ := le_trans (mul_nonneg s2_pos.le (Nat.cast_nonneg K_sh)) (le_max_right _ _)
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, hg_int, hinv_x⟩ := hshift_id k hbig
      have he := hearly ((k : ℤ) - c).toNat hg0 hg2
      rw [← hinv_x] at he
      have hgR : (((((k : ℤ) - c).toNat : ℕ) : ℝ)) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
      have hc_le : (c : ℝ) ≤ (c.natAbs : ℝ) := by
        have h1 : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        simpa using h1
      have hg_le2k : ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : ((k : ℤ) - c).toNat ≤ 2 * k := by dsimp [K_sh] at hbig; omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hg_pos : (0 : ℝ) < ((((k : ℤ) - c).toNat : ℕ) : ℝ) := by exact_mod_cast (show 0 < ((k : ℤ) - c).toNat by omega)
      have hlog_le : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (k : ℝ) + 1 := by
        have h1 : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
          Real.log_le_log hg_pos hg_le2k
        rw [Real.log_mul (by norm_num) hk_pos.ne'] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hC_le : C_e + 1 + s2 * (c.natAbs : ℝ) ≤ C₁ := le_max_left _ _
      rw [hgR] at he hlog_le
      nlinarith [s2_pos]
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hC_le : s2 * (K_sh : ℝ) ≤ C₁ := le_max_right _ _
      nlinarith [s2_pos]
  let N_cnt : ℕ := max (Nat.ceil C₁ + 2) 2
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) + 11 * u0 * v0 * (c : ℝ) ^ 2
  let M₀ : ℕ := max (max (H₀ + J + 2) (N_cnt + J + 2)) (2 * J + 4)
  let K_raw : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K
  let K_sf : ℝ := 6 * K_raw + 3 / 50
  refine ⟨M₀, K_sf, fun M hM => ?_⟩
  let N : ℕ := M - J
  have hN_ge_H0 : H₀ ≤ N := by dsimp [N, M₀] at hM ⊢; omega
  have hN_ge_cnt : N_cnt ≤ N := by dsimp [N, M₀] at hM ⊢; omega
  have hN_ge2 : 2 ≤ N := by dsimp [N, M₀] at hM ⊢; omega
  have hNJ_eq : N + J = M := by dsimp [N, M₀] at hM ⊢; omega
  have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : M ≤ 2 * N := by dsimp [N, M₀] at hM ⊢; omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M₀] at hM; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hM_pos hM_le_2N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hcnt := shift_free_early_cnt U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_phi_bd U h invH x c g₀ K_sh N le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        (1 / 6 : ℝ) * ∑ g ∈ Icc g₀ M, (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2 := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-c).toNat = M := hNJ_eq
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have _ := hCe_nn
  dsimp [K_sf, K_raw]
  linarith [hmain, hphi_tot, hmu_log, hlogM_le]

/-- Shift-free one-sided refutation corollary:
If under a least omitted column `c` for value `v`, negative-column positions `x g = n - g`
(`V (x g + g) (-g) = v`, `g ≥ g₀`) satisfy BOTH:
1. the one-sided logarithmic early bound `√2 g - x g ≤ log g + C_e`, and
2. the one-sided late weighted `L²` bound `∑_{g ∈ Icc g₀ M} (max 0 (x g - √2 g))² / g² ≤ (1 / 20) log M`
along arbitrarily large `M`, then `False`! -/
theorem least_omission_shift_free_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (hlate : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, (max 0 ((x g : ℝ) - s2 * (g : ℝ))) ^ 2 / (g : ℝ) ^ 2) ≤
        (1 / 20 : ℝ) * Real.log (M : ℝ)) :
    False := by
  obtain ⟨M₀, K_sf, hlb⟩ := least_omission_shift_free_l2_lower r hr c mc hleft g₀ x hx C_e hCe_nn hearly
  let M₁ : ℕ := max M₀ (Nat.ceil (Real.exp (200 * (|K_sf| + 1))) + 2)
  obtain ⟨M, hM, hl⟩ := hlate M₁
  have hM0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hM_big : Real.exp (200 * (|K_sf| + 1)) < (M : ℝ) := by
    have h1 : Real.exp (200 * (|K_sf| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_sf| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_sf| + 1))) : ℝ) + 2 ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hM
    linarith
  have hlogM_gt : 200 * (|K_sf| + 1) < Real.log (M : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hM_big
    rwa [Real.log_exp] at this
  have hK_le : K_sf ≤ |K_sf| := le_abs_self K_sf
  have hbound := hlb M hM0
  linarith [hbound, hl, hlogM_gt, hK_le, abs_nonneg K_sf]

end Sec_ShiftFreeMain

end OMA.ShiftFreeLogCost
