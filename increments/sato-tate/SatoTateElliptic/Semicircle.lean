/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import SatoTateElliptic.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Semicircle measure and its moment recurrence

The interior derivative calculation follows the Formal Conjectures test
`satoTateMeasure_eq_satoTateIntegral` (Formal Conjectures Authors, Apache 2.0).
For the moments, integrate the derivative of a power times (1-x²)^(3/2).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.Semicircle

open MeasureTheory Real Set SatoTateConjecture

def d (x : ℝ) := 2 / π * √(1 - x ^ 2)

def μ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (d x)

lemma nonneg (x : ℝ) : 0 ≤ d x := by unfold d; positivity
lemma cont : Continuous d := by unfold d; fun_prop

lemma outside (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : d x = 0 := by
  have h : 1 - x ^ 2 ≤ 0 := by
    by_contra! hn
    exact hx ⟨by nlinarith, by nlinarith⟩
  rw [d, Real.sqrt_eq_zero_of_nonpos h, mul_zero]

lemma integral_formula (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = ∫ x in (-1 : ℝ)..1, d x * f x := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul
    (cont.measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [outside x hx, zero_mul])]
  simp_rw [ENNReal.toReal_ofReal (nonneg _), smul_eq_mul]

lemma interior (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, d x) = satoTateMeasure a b := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt satoTateCDF (d x) x := by
    intro x hx
    have hx1 : -1 < x := ha.trans_lt hx.1
    have hx2 : x < 1 := hx.2.trans_le hb
    have hp : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have heq : 1 * √(1 - x ^ 2) + x * (-(2 * x) / (2 * √(1 - x ^ 2))) + 1 / √(1 - x ^ 2) =
        2 * √(1 - x ^ 2) := by
      have hne := (sqrt_pos.mpr hp).ne'
      field_simp
      nlinarith [sq_sqrt hp.le]
    rw [d, show 2 / π * √(1 - x ^ 2) = (2 * √(1 - x ^ 2)) / π by ring, ← heq]
    exact ((((hasDerivAt_id x).mul (hsq.sqrt hp.ne')).add
      (hasDerivAt_arcsin hx1.ne' hx2.ne)).div_const π).add_const (1 / 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (by unfold satoTateCDF; fun_prop) hd (cont.intervalIntegrable _ _)

lemma cdf_left {x : ℝ} (hx : x ≤ -1) : satoTateCDF x = 0 := by
  have h : 1 - x ^ 2 ≤ 0 := by nlinarith
  rw [satoTateCDF, Real.sqrt_eq_zero_of_nonpos h, mul_zero, zero_add,
    Real.arcsin_eq_neg_pi_div_two.mpr hx]
  field_simp [Real.pi_ne_zero]
  ring

lemma cdf_right {x : ℝ} (hx : 1 ≤ x) : satoTateCDF x = 1 := by
  have h : 1 - x ^ 2 ≤ 0 := by nlinarith
  rw [satoTateCDF, Real.sqrt_eq_zero_of_nonpos h, mul_zero, zero_add,
    Real.arcsin_eq_pi_div_two.mpr hx]
  field_simp [Real.pi_ne_zero]
  ring

instance prob : IsProbabilityMeasure μ := by
  have h := integral_formula (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, interior (-1) 1 le_rfl
    (by norm_num) le_rfl, satoTateMeasure, cdf_left le_rfl, cdf_right le_rfl, sub_zero] at h
  change (μ univ).toReal = 1 at h
  constructor
  have hn : μ univ ≠ ⊤ := by intro ht; rw [ht, ENNReal.toReal_top] at h; norm_num at h
  rw [← ENNReal.ofReal_toReal hn, h, ENNReal.ofReal_one]

theorem mass_inside (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ.real (Icc a b) = satoTateMeasure a b := by
  rw [← setIntegral_one_eq_measureReal, μ,
    setIntegral_withDensity_eq_setIntegral_toReal_smul cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  simp only [ENNReal.toReal_ofReal (nonneg _), smul_eq_mul, mul_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, interior a b ha hab hb]

theorem support : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1 := by
  apply (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr
  have h := mass_inside (-1) 1 le_rfl (by norm_num) le_rfl
  rw [satoTateMeasure, cdf_left le_rfl, cdf_right le_rfl, sub_zero] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), show (μ (Icc (-1) 1)).toReal = 1 from h,
    ENNReal.ofReal_one]

theorem mass (a b : ℝ) (hab : a ≤ b) : μ.real (Icc a b) = satoTateMeasure a b := by
  have he : μ (Icc a b) = μ (Icc a b ∩ Icc (-1) 1) := by
    apply measure_congr
    filter_upwards [support] with x hx
    simp [hx]
  rw [measureReal_def, he, Icc_inter_Icc]
  change μ.real (Icc (max a (-1)) (min b 1)) = _
  by_cases hl : b < -1
  · rw [Icc_eq_empty_of_lt (lt_of_le_of_lt (min_le_left b 1)
      (hl.trans_le (le_max_right a (-1)))), measureReal_empty,
      satoTateMeasure, cdf_left hl.le, cdf_left (hab.trans hl.le), sub_self]
  by_cases hr : 1 < a
  · rw [Icc_eq_empty_of_lt (lt_of_le_of_lt (min_le_right b 1)
      (hr.trans_le (le_max_left a (-1)))), measureReal_empty,
      satoTateMeasure, cdf_right hr.le, cdf_right (hr.le.trans hab), sub_self]
  have hab' : max a (-1) ≤ min b 1 := max_le
    (le_min hab (not_lt.mp hr)) (le_min (not_lt.mp hl) (by norm_num))
  rw [mass_inside _ _ (le_max_right _ _) hab' (min_le_right _ _), satoTateMeasure, satoTateMeasure]
  congr 1
  · rcases le_total b 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, cdf_right le_rfl, cdf_right h]
  · rcases le_total a (-1) with h | h
    · rw [max_eq_right h, cdf_left le_rfl, cdf_left h]
    · rw [max_eq_left h]


private lemma core_derivative (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => (1 - z ^ 2) * d z) (-3 * x * d x) x := by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hh := hs.mul ((hs.sqrt hp.ne').const_mul (2 / π))
  unfold d
  convert hh using 1
  have hne := (sqrt_pos.mpr hp).ne'
  have he : (1 - x ^ 2) * (2 / π * (-(2 * x) / (2 * √(1 - x ^ 2)))) =
      -(x * (2 / π * √(1 - x ^ 2))) := by
    field_simp
    rw [sq_sqrt hp.le]
  rw [he]
  ring

private lemma recurrence_aux (n : ℕ) :
    ((n : ℝ) + 3) * (∫ x, x ^ (n + 1) ∂μ) = (n : ℝ) * (∫ x, x ^ (n - 1) ∂μ) := by
  let F : ℝ → ℝ := fun t => t ^ n * ((1 - t ^ 2) * d t)
  let D : ℝ → ℝ := fun t => (n : ℝ) * (d t * t ^ (n - 1)) -
    ((n : ℝ) + 3) * (d t * t ^ (n + 1))
  have hF : Continuous F := by unfold F d; fun_prop
  have hD : Continuous D := by unfold D d; fun_prop
  have h (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (D x) x := by
    have hh := (hasDerivAt_pow n x).mul (core_derivative x hx)
    convert hh using 1
    cases n <;> simp [D, pow_succ] <;> ring
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hF.continuousOn h (hD.intervalIntegrable _ _)
  have h0 : F 1 - F (-1) = 0 := by simp [F]
  rw [h0] at hv
  unfold D at hv
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by unfold d; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold d; fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hv
  rw [integral_formula, integral_formula]
  exact (sub_eq_zero.mp hv).symm

theorem mean_zero : (∫ x, x ∂μ) = 0 := by
  have h := recurrence_aux 0
  norm_num at h
  linarith

theorem recurrence (n : ℕ) :
    ((n : ℝ) + 4) * (∫ x, x ^ (n + 2) ∂μ) =
      ((n : ℝ) + 1) * (∫ x, x ^ n ∂μ) := by
  have h := recurrence_aux (n + 1)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show (n : ℝ) + 1 + 3 = n + 4 by ring] at h
  exact h

end SatoTateElliptic.Semicircle
