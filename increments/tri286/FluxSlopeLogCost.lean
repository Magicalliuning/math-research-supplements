import ShiftFreeL1

/-!
# Unconditional Logarithmic `Φ`-Cost Bound from Zero-Cut Flux Slope `≥ 1`

Proves **without assuming any omitted column** that whenever all negative columns `-g` (`g ≥ 1`)
are covered by `v : ℕ` and the zero-cut flux
`F(n) = ∑_{i < n, i < r i} ((n - i) - (n - r i)_+ - (n - (2*r i - i))_+)`
satisfies `(999 / 1000) * n ≤ F(n)` for all `n ≥ H₁` (in particular whenever `F(n) / n → q`
for any integer `q ≥ 1`):

1. **Exact piecewise-linear interpolation (`Hsum_linear_interp`)**: for any predicate `P`,
   `Hsum P t = (1 - θ) * Hsum P ⌊t⌋₊ + θ * Hsum P (⌊t⌋₊ + 1)` with `θ = t - ⌊t⌋₊`.
2. **Exact integer flux identity (`flux_eq_Hsum_diff`)**:
   `Hsum U₀ n - Hsum M₀ n - Hsum Y₀ n = F(n)`.
3. **Unconditional logarithmic `Φ`-cost master bound (`flux_slope_ge_one_log_cost`)**:
   `(499 / 1000) * log N ≤ (μ / √2) * A + ∑_{i ∈ Active₀(N), 1 ≤ i} Φ(z_cut(i, N)) + K`.
4. **Constant-free shift-free `L¹` refutation (`flux_slope_ge_one_shift_free_l1_refuted`)**:
   since `μ / √2 < 490 / 1000`, `F(n) / n → q ≥ 1` is unconditionally incompatible with the
   shift-free `a = 1` early bound (`H1`) and constant-free `L¹` harmonic + upper slope `√2`
   late bound (`H2`).

Zero `sorry`, default 200,000 heartbeats.
-/

namespace OMA.FluxSlopeLogCost
open Finset MeasureTheory intervalIntegral
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open OMA.LogCost
open OMA.ShiftFreeLogCost
open OMA.ShiftFreeL1
open scoped Classical

section Sec_FluxSlopeHelpers

/-- `Hsum P (n : ℝ)` equals the exact finite sum over `x < n` with `P x`. -/
lemma Hsum_natCast (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  have h1 := Hsum_eq_sum_range_max P (Nat.cast_nonneg n) (N := n + 1) (by rw [Nat.floor_natCast]; omega)
  rw [h1]
  have hsplit : (range (n + 1)).filter P =
      if P n then insert n ((range n).filter P) else (range n).filter P := by
    rw [range_add_one, filter_insert]
  rw [hsplit]
  have hnotmem : n ∉ (range n).filter P := by simp
  have hsum_eq : ∑ x ∈ (range n).filter P, max 0 ((n : ℝ) - (x : ℝ)) =
      ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn.le
    rw [max_eq_right (by linarith), Nat.cast_sub hxn.le]
  split_ifs
  · rw [sum_insert hnotmem, sub_self, max_self, zero_add, hsum_eq]
  · exact hsum_eq

/-- Exact piecewise-linear interpolation of `Hsum P t` between `⌊t⌋₊` and `⌊t⌋₊ + 1`. -/
lemma Hsum_linear_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) :
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    Hsum P t = (1 - θ) * Hsum P (n : ℝ) + θ * Hsum P ((n + 1 : ℕ) : ℝ) := by
  intro n θ
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hN1 : ⌊t⌋₊ < n + 2 := by dsimp [n]; omega
  have hN2 : ⌊(n : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  have hN3 : ⌊((n + 1 : ℕ) : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  rw [Hsum_eq_sum_range_max P ht hN1,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg n) hN2,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg (n + 1)) hN3,
      mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hx_lt : x < n + 2 := mem_range.mp (mem_filter.mp hx).1
  by_cases hxn : x ≤ n
  · have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn
    have h1 : max 0 (t - (x : ℝ)) = t - (x : ℝ) := max_eq_right (by linarith)
    have h2 : max 0 ((n : ℝ) - (x : ℝ)) = (n : ℝ) - (x : ℝ) := max_eq_right (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - (x : ℝ)) = (n : ℝ) + 1 - (x : ℝ) := by
      push_cast; exact max_eq_right (by linarith)
    rw [h1, h2, h3]; dsimp [θ]; ring
  · have hxe : x = n + 1 := by omega
    subst hxe
    have h1 : max 0 (t - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h2 : max 0 ((n : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by simp
    rw [h1, h2, h3]; ring

/-- Exact identity connecting `Hsum U₀ n - Hsum M₀ n - Hsum Y₀ n` to the integer zero-cut flux `F n`. -/
lemma flux_eq_Hsum_diff {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) (n : ℕ) :
    let U₀ (i : ℕ) := i < r i
    let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
    Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) =
      ((∑ i ∈ range n, if i < r i then
        ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) := by
  intro U₀ M₀ Y₀
  have hU := Hsum_natCast U₀ n
  have hM : Hsum M₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - r i : ℕ) : ℝ) := by
    rw [Hsum_natCast M₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ r i < n)
    have himg : S.image r = (range n).filter M₀ := by
      ext x; simp only [S, M₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, rfl⟩
      · rintro ⟨hxn, i, hU, rfl⟩; exact ⟨i, ⟨by omega, hU, hxn⟩, rfl⟩
    rw [← himg, sum_image (fun i₁ _ i₂ _ h => row_inj_Y r hr h)]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ r i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - r i = 0 := by omega
    rw [this, Nat.cast_zero]
  have hY : Hsum Y₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - (2 * r i - i) : ℕ) : ℝ) := by
    rw [Hsum_natCast Y₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ 2 * r i - i < n)
    have himg : S.image (fun i => 2 * r i - i) = (range n).filter Y₀ := by
      ext x; simp only [S, Y₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, by omega⟩
      · rintro ⟨hxn, i, hU, heq⟩; exact ⟨i, ⟨by omega, hU, by omega⟩, by omega⟩
    rw [← himg, sum_image (fun i₁ hi₁ i₂ hi₂ h => by
      have h1 := (mem_filter.mp hi₁).2.1
      have h2 := (mem_filter.mp hi₂).2.1
      exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega)))]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ 2 * r i - i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - (2 * r i - i) = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hU, hM, hY, ← sum_sub_distrib, ← sum_sub_distrib]
  rw [Int.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [Int.cast_sub, Int.cast_natCast]

end Sec_FluxSlopeHelpers

section Sec_FluxSlopeMain

/-- Unconditional logarithmic `Φ`-cost master bound from zero-cut flux slope `≥ 999 / 1000`
(no omitted column assumption required; only that all negative columns `-g`, `g ≥ 1`, are covered). -/
theorem flux_slope_ge_one_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ)) :
    let U₀ (i : ℕ) := i < r i
    let h₀ (i : ℕ) := r i - i
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U₀ (invH k) ∧ h₀ (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
          (((range (⌊s⌋₊ + 1)).filter U₀).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (499 / 1000 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
            else 0) + K := by
  intro U₀ h₀
  let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
  let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_ex (k : ℕ) : ∃ i, 1 ≤ k → U₀ i ∧ h₀ i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hkn, hV⟩ := hneg k hk
      let i := n - k
      have hi_le : i ≤ 2 * n := by dsimp [i]; omega
      have ha_eq : a (n * n + i) = v := by
        unfold V at hV
        have heq : ((n : ℤ) ^ 2 + (n : ℤ) + -(k : ℤ)).toNat = n * n + i := by
          dsimp [i]; rw [sq]; omega
        rwa [heq] at hV
      have hr_eq : r i = n := actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      exact ⟨i, fun _ => ⟨by dsimp [U₀]; omega, by dsimp [h₀]; omega⟩⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose invH hinvH using hinv_ex
  have hM_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + h₀ i₁ = i₂ + h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact row_inj_Y r hr (by omega)
  have hM_iff (x : ℕ) : M₀ x ↔ ∃ i, U₀ i ∧ i + h₀ i = x := by
    dsimp [M₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  have hY_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + 2 * h₀ i₁ = i₂ + 2 * h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega))
  have hY_iff (x : ℕ) : Y₀ x ↔ ∃ i, U₀ i ∧ i + 2 * h₀ i = x := by
    dsimp [Y₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hline_real (t : ℝ) (ht : (H₀ : ℝ) ≤ t) :
      (999 / 1000 : ℝ) * t ≤ Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hn_ge : H₁ ≤ n := by
      have h1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht
      exact Nat.le_floor h1
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht0]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hU := Hsum_linear_interp U₀ ht0
    have hM := Hsum_linear_interp M₀ ht0
    have hY := Hsum_linear_interp Y₀ ht0
    have hFn := hF_ge n hn_ge
    have hFn1 := hF_ge (n + 1) (by omega)
    have hEn := flux_eq_Hsum_diff r hr n
    have hEn1 := flux_eq_Hsum_diff r hr (n + 1)
    have h1 : (999 / 1000 : ℝ) * (n : ℝ) ≤ Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) := by
      linarith [hFn, hEn]
    have h2 : (999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
        Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ) := by
      linarith [hFn1, hEn1]
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ1
    have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
    have hcomb : (1 - θ) * ((999 / 1000 : ℝ) * (n : ℝ)) + θ * ((999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (999 / 1000 : ℝ) * t := by
      dsimp [θ]; push_cast; ring
    have hrhs : Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t =
        (1 - θ) * (Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) +
        θ * (Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; ring
    linarith [hm1, hm2, hcomb, hrhs]
  let K0 : ℝ := (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hHN_nat hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hH₀_pos hHN
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U₀ t - t ^ 2 / (2 * s2)
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((499 / 1000 : ℝ) * t) / t ^ 2 ≤
      (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le ht.2
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U₀ M₀ h₀ invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U₀ Y₀ h₀ invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL := hline_real t ht.1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) =
        (Hsum U₀ (v0 * t) + FJ (u0 * t) - Hsum M₀ t) +
        (Hsum U₀ (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y₀ t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hcore : (499 / 1000 : ℝ) * t ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U₀ (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  have hlhs_eval : (499 / 1000 : ℝ) * Real.log (N : ℝ) - (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) =
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((499 / 1000 : ℝ) * t) / t ^ 2 := by
    have hrew : Set.EqOn (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2)
        (fun t : ℝ => (499 / 1000 : ℝ) * t⁻¹) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le hHN] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
      dsimp only; field_simp [ht_pos.ne']
    rw [integral_congr hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos, Real.log_div hN_pos.ne' hH₀_pos.ne']
    ring
  have hD_bd := D_integral_tel U₀ (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
        else 0) + (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U₀ := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    have hsplit : ∑ i ∈ (range N_big).filter U₀,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U₀ i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h₀ i := by
        by_contra! hle
        have hh1 : 1 ≤ h₀ i := hh_pos i hUi
        have hinv_eq : invH (h₀ i) = i := hh_inj _ _ (hinvH (h₀ i) hh1).1 hUi (hinvH (h₀ i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h₀ i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) +
        (if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) := by
      have hUi : U₀ i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h₀ i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤
            (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri; rw [max_eq_right ha]
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b), le_max_right (0 : ℝ) (a + b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) ≤ (h₀ 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h₀ 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h₀ 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ)) ≤ 2 * (h₀ 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h₀ 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h₀ 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤ (3 * (h₀ 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h₀ 0 : ℝ)) / t ^ 2 = (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h₀ i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) ≤
        if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U₀ 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Unconditional refutation of zero-cut flux slope `≥ 999 / 1000` (in particular `F(n)/n → q ≥ 1`)
from the constant-free shift-free `L¹` hypotheses `H1` and `H2`, with zero omitted-column assumption! -/
theorem flux_slope_ge_one_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let U₀ (i : ℕ) := i < r i
  let h₀ (i : ℕ) := r i - i
  obtain ⟨invH, K_log, H₀, hinvH, hlog⟩ := flux_slope_ge_one_log_cost r hr hneg H₁ hF_ge
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_eq (i : ℕ) (hi : U₀ i) : invH (h₀ i) = i :=
    hh_inj _ _ (hinvH (h₀ i) (hh_pos i hi)).1 hi (hinvH (h₀ i) (hh_pos i hi)).2
  let K_sh : ℕ := max (max (max (g₀ + (0 : ℤ).toNat + 2) (20 * (0 : ℤ).natAbs + 2))
    (g₁ + (0 : ℤ).toNat + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - (0 : ℤ)).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - (0 : ℤ) ∧ invH k = x g := by
    intro g
    have hg_eq : g = k := by dsimp [g]; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh] at hk; omega
    refine ⟨hg0, hg2, hg1, by omega, ?_⟩
    have hV := hx g hg0
    have h1 : x g ≤ 2 * (x g + g) := by omega
    have h2 : a ((x g + g) * (x g + g) + x g) = v := by
      unfold V at hV
      have heq : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)).toNat =
          (x g + g) * (x g + g) + x g := by
        have hZ : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)) =
            (((x g + g) * (x g + g) + x g : ℕ) : ℤ) := by push_cast; ring
        rw [hZ, Int.toNat_natCast]
      rwa [heq] at hV
    have hr_x : r (x g) = x g + g :=
      actual_left_injective (hr (x g)).1 h1 ((hr (x g)).2.trans h2.symm)
    have hUx : U₀ (x g) := by dsimp [U₀]; omega
    have hhx : h₀ (x g) = k := by dsimp [h₀]; omega
    exact hh_inj _ _ (hinvH k (by omega)).1 hUx ((hinvH k (by omega)).2.trans hhx.symm)
  let C₁ : ℝ := C_e + s2 * (K_sh : ℝ) + 1
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; have := s2_pos; positivity
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, _, heq_x⟩ := hshift_id k hbig
      have hgk : ((k : ℤ) - (0 : ℤ)).toNat = k := by omega
      rw [hgk] at hg0 hg2 heq_x
      rw [heq_x]
      have he := hearly k hg0 hg2
      have hK_nn : 0 ≤ s2 * (K_sh : ℝ) + 1 := by have := s2_pos; positivity
      dsimp [C₁]; linarith
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hs2_mul : s2 * (k : ℝ) ≤ s2 * (K_sh : ℝ) := mul_le_mul_of_nonneg_left hk_lt s2_pos.le
      dsimp [C₁]; linarith
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
    121 * u0 * v0 * ((0 : ℤ) : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K_log
  let N_cut : ℕ := max (max H₀ (max (Nat.ceil C₁ + 2) 2))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2)
  obtain ⟨N, hN, hl1⟩ := hlate_l1 N_cut
  have hN_ge_H0 : H₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_ge_cnt : max (Nat.ceil C₁ + 2) 2 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N_cut] at hN; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N_cut] at hN; omega))
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U₀ i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h₀ i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h₀ i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U₀ h₀ invH x (0 : ℤ) g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-(0 : ℤ)).toNat = N := by simp
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hl1_B : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * Real.log (N : ℝ) := by
    have h1 : B_raw * Real.log (N : ℝ) ≤ B * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogN_nn
    have h2 : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (N : ℝ)) = (1 / 500 : ℝ) * Real.log (N : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_FluxSlopeMain

end OMA.FluxSlopeLogCost
