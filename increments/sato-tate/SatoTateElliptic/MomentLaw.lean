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

public import SatoTateElliptic.Rotation
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Determination of a probability law by its coordinate recurrence -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.Rotation

open MeasureTheory Filter Topology Polynomial

private theorem compact_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hs.mono hC)

theorem eq_of_compact_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) :
    μ = ν := by
  have poly (p : ℝ[X]) : (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
    induction p using Polynomial.induction_on' with
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul, hm]
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (compact_integrable hu p.continuous) (compact_integrable hu q.continuous),
        integral_add (compact_integrable hv p.continuous) (compact_integrable hv q.continuous),
        hp, hq]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let δ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| / 3
  have hd : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
    f.continuous.continuousOn δ hd
  have bound (m0 : Measure ℝ) [IsProbabilityMeasure m0]
      (hs : ∀ᵐ x ∂m0, x ∈ Set.Icc (-1 : ℝ) 1) :
      |(∫ x, p.eval x ∂m0) - ∫ x, f x ∂m0| ≤ δ := by
    rw [← integral_sub (compact_integrable hs p.continuous) (compact_integrable hs f.continuous),
      ← Real.norm_eq_abs]
    have h : ∀ᵐ x ∂m0, ‖p.eval x - f x‖ ≤ δ :=
      hs.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hp x hx).le
    simpa using norm_integral_le_of_norm_le_const h
  have hμ := abs_le.mp (bound μ hu)
  have hν := abs_le.mp (bound ν hv)
  have hb : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * δ :=
    abs_le.mpr ⟨by linarith [poly p], by linarith [poly p]⟩
  unfold δ at hd hb
  linarith

theorem law_of_plane_rotations {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [T2Space K]
    {μ : Measure K} [IsProbabilityMeasure μ]
    {X Y Z W : K → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) (hW : Continuous W)
    (hs : ∀ z, X z ^ 2 + Y z ^ 2 + Z z ^ 2 + W z ^ 2 = 1)
    (h1 : Plane μ X Y) (h2 : Plane μ X Z) (h3 : Plane μ X W)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1)
    (hz : (∫ x, x ∂ν) = 0)
    (hr : ∀ n : ℕ, ((n : ℝ) + 4) * (∫ x, x ^ (n + 2) ∂ν) =
                     ((n : ℝ) + 1) * (∫ x, x ^ n ∂ν)) :
    μ.map X = ν := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.measurable.aemeasurable).mpr inferInstance
  have hu : ∀ᵐ x ∂(μ.map X), x ∈ Set.Icc (-1 : ℝ) 1 := by
    apply (ae_map_iff (μ := μ) hX.measurable.aemeasurable
      (p := fun x : ℝ => x ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc).mpr
    filter_upwards with z
    have hbound : X z ^ 2 ≤ 1 := by
      nlinarith only [hs z, sq_nonneg (Y z), sq_nonneg (Z z), sq_nonneg (W z)]
    constructor <;> nlinarith
  obtain ⟨hzero, hstep⟩ := moments μ hX hY hZ hW hs h1 h2 h3
  have he := moments_unique (fun n => ∫ z, X z ^ n ∂μ) (fun n => ∫ x, x ^ n ∂ν)
    (by simp) (by simpa only [pow_one] using hzero.trans hz.symm) hstep hr
  refine eq_of_compact_moments hu hv fun n => ?_
  have hpow : Continuous (fun x : ℝ => x ^ n) := by fun_prop
  rw [integral_map (μ := μ) hX.measurable.aemeasurable hpow.aestronglyMeasurable]
  exact congrFun he n

end SatoTateElliptic.Rotation
