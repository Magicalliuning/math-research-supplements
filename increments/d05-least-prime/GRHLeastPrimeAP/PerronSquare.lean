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

import SchoenfeldRH.Explicit.Weighted

open Complex MeasureTheory Set Filter Real
open SchoenfeldRH.Explicit SchoenfeldRH.Lemmas.p6
open scoped Topology

namespace GRHLeastPrimeAP

/-- Vertical-line Perron integral for `1 / s^2`:
`(1 / (2π)) ∫_{t : ℝ} y^(c + i t) / (c + i t)^2 dt = log y` for `1 ≤ y` and `0 < c`,
proved by dominated convergence from `SchoenfeldRH.Lemmas.p6.perron_diff`. -/
theorem perron_inv_sq {y c : ℝ} (hy : 1 ≤ y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2
      = (Real.log y : ℂ) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  let a (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let z (t : ℝ) := (c : ℂ) + t * I
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hz (t : ℝ) : z t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [z] at this
    linarith
  have hza (n : ℕ) (t : ℝ) : z t + (a n : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [z] at this
    linarith [ha n]
  let F (n : ℕ) (t : ℝ) := (y : ℂ) ^ z t / (z t * (z t + (a n : ℂ)))
  let g (t : ℝ) := (y : ℂ) ^ z t / (z t) ^ 2
  let m := min c 1
  have hm0 : 0 < m := lt_min hc one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmc : m ≤ c := min_le_left _ _
  let bound (t : ℝ) := y ^ c * ((2 / m) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)))
  have hbound_int : Integrable bound := by
    have h : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
      simpa using integrable_rpow_shift 0 2 one_lt_two
    exact (h.const_mul _).const_mul _
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    apply Measurable.aestronglyMeasurable
    unfold F z
    fun_prop
  have hF_bound : ∀ n, ∀ᵐ t, ‖F n t‖ ≤ bound t := by
    intro n
    refine Filter.Eventually.of_forall fun t => ?_
    have h1 := inv_sq_le (z t) hm0 hm1 (by simpa [z] using hmc)
    have h2 := inv_sq_le (z t + (a n : ℂ)) hm0 hm1 (by simp [z]; linarith [ha n])
    rw [show (z t).im = t by simp [z]] at h1
    rw [show (z t + (a n : ℂ)).im = t by simp [z]] at h2
    unfold F bound
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
        show (z t).re = c by simp [z], div_eq_mul_inv, mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [h1, h2, sq_nonneg (‖z t‖⁻¹ - ‖z t + (a n : ℂ)‖⁻¹)]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [a, one_div] using h
  have hF_lim : ∀ᵐ t, Tendsto (fun n => F n t) atTop (𝓝 (g t)) := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ha0
    have hd : Tendsto (fun n => z t * (z t + (a n : ℂ))) atTop (𝓝 (z t ^ 2)) := by
      have h : Tendsto (fun _ : ℕ => z t) atTop (𝓝 (z t)) := tendsto_const_nhds
      simpa [sq] using h.mul (h.add h0)
    exact tendsto_const_nhds.div hd (pow_ne_zero _ (hz t))
  have hint_lim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hFn_val (n : ℕ) : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F n t
      = (((-a n)⁻¹ * (Real.exp ((-a n) * Real.log y) - 1) : ℝ) : ℂ) := by
    have hn : (a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha n).ne'
    have hpt (t : ℝ) : F n t = (a n : ℂ)⁻¹ * ((y : ℂ) ^ z t *
        (1 / (z t + (0 : ℂ)) - 1 / (z t + (a n : ℂ)))) := by
      unfold F
      rw [add_zero]
      field_simp [hz t, hza n t, hn]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, mul_left_comm]
    have hpd := perron_diff (σ := c) (a := (0 : ℂ)) (b := (a n : ℂ))
      (by simpa using hc) (by simp; linarith [ha n]) hy0
    simp only [hy, ↓reduceIte, neg_zero, cpow_zero] at hpd
    unfold z
    rw [hpd, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hy0.le, Real.rpow_def_of_pos hy0,
        mul_comm (Real.log y)]
    push_cast
    ring
  have hrhs_lim : Tendsto (fun n : ℕ =>
      (((-a n)⁻¹ * (Real.exp ((-a n) * Real.log y) - 1) : ℝ) : ℂ)) atTop (𝓝 (Real.log y : ℂ)) := by
    have hd : HasDerivAt (fun x : ℝ => Real.exp (x * Real.log y)) (Real.log y) 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.log y)).exp
    have hseq : Tendsto (fun n : ℕ => -a n) atTop (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ha0.neg
      · exact Filter.Eventually.of_forall fun n => neg_lt_zero.mpr (ha n)
    have hcomp := (Complex.continuous_ofReal.tendsto (Real.log y)).comp
        (hd.tendsto_slope_zero_left.comp hseq)
    simpa only [Function.comp_def, zero_add, zero_mul, Real.exp_zero, smul_eq_mul] using hcomp
  have hL := hint_lim.const_mul (1 / (2 * Real.pi) : ℂ)
  simp_rw [hFn_val] at hL
  exact tendsto_nhds_unique hL hrhs_lim

lemma integrable_perron_inv_sq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2 := by
  let m := min c 1
  have hm0 : 0 < m := lt_min hc one_pos
  have h : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
    simpa using integrable_rpow_shift 0 2 one_lt_two
  refine ((h.const_mul ((2 / m) ^ 2)).const_mul (y ^ c)).mono' ?_
    (Filter.Eventually.of_forall fun t => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_pow, div_eq_mul_inv, ← inv_pow]
    rw [show ((c : ℂ) + t * I).re = c by simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hle := inv_sq_le ((c : ℂ) + t * I) hm0 (min_le_right _ _)
      (by simp [m])
    simpa using hle

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.perron_inv_sq

#print axioms GRHLeastPrimeAP.integrable_perron_inv_sq
