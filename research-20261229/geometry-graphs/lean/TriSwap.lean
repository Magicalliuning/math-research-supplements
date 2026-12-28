import CentralInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! Ordinary interval integrals only. The diagonal may be discarded once,
on the inner integral, because the reference measure has no atoms. -/
noncomputable section
open MeasureTheory Set
namespace SquareFan

theorem swap_lower {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    (∫ x in 0..r, ∫ y in 0..x, f x y) =
      ∫ y in 0..r, ∫ x in y..r, f x y := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 r)
  let D := {p : ℝ × ℝ | p.2 ≤ p.1}
  let g := fun x y => if y ≤ x then f x y else 0
  have hD : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have h₀ : Integrable (fun p : ℝ × ℝ => f p.1 p.2) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (hf.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := 0) (b := r)).prod (isCompact_Icc (a := 0) (b := r))))
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    have heq : Function.uncurry g = D.indicator (fun p : ℝ × ℝ => f p.1 p.2) := by
      funext p
      simp [Function.uncurry,g,D,Set.indicator]
    rw [heq]
    exact h₀.indicator hD
  have h := integral_integral_swap hi
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := r))]
      with x hx
    have hs : Ioc 0 x ⊆ Ioc 0 r := Ioc_subset_Ioc le_rfl hx.2
    rw [intervalIntegral.integral_of_le hx.1.le,
      ← Measure.restrict_restrict_of_subset hs,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := r))]
      with y hy
    simp [g,Set.indicator,Set.mem_Ioc,hy.1]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := r))]
      with y hy
    have hs : Icc y r ⊆ Ioc 0 r := fun _ hx => ⟨hy.1.trans_le hx.1,hx.2⟩
    conv_rhs => rw [intervalIntegral.integral_of_le hy.2,← integral_Icc_eq_integral_Ioc]
    rw [← Measure.restrict_restrict_of_subset hs,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := r))]
      with x hx
    simp [g,Set.indicator,Set.mem_Icc,hx.2]

lemma scale_interval (f : ℝ → ℝ) (k t h : ℝ) :
    k * (∫ u in 0..t, f (h+k*u)) = ∫ v in h..h+k*t, f v := by
  by_cases hk : k = 0
  · simp [hk]
  have e := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := t)
    (fun v => f (h+v)) hk
  rw [intervalIntegral.integral_comp_add_left,smul_eq_mul,mul_zero,add_zero] at e
  rw [e,← mul_assoc,mul_inv_cancel₀ hk,one_mul]

lemma continuous_segment {X : Type} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ → ℝ) (hf : Continuous (fun z : X × ℝ => f z.1 z.2))
    (t : X → ℝ) (ht : Continuous t) :
    Continuous (fun x => ∫ y in 0..t x, f x y) := by
  have hh (x : X) :
      (∫ y in 0..t x, f x y) = t x * (∫ z in (0:ℝ)..1, f x (t x*z)) := by
    simpa using (scale_interval (f x) (t x) 1 0).symm
  simp_rw [hh]
  apply ht.mul
  have hw : Continuous (fun p : X × ℝ => f p.1 (t p.1*p.2)) :=
    hf.comp (show Continuous (fun p : X × ℝ => (p.1,t p.1*p.2)) by fun_prop)
  rw [continuous_iff_continuousAt]
  intro a
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  obtain ⟨C,hC⟩ := ((isCompact_closedBall a 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hw.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun x =>
      (hw.comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds a (show (0:ℝ) < 1 by norm_num)] with x hx
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    exact hC (x,u) ⟨hx,Ioc_subset_Icc_self hu⟩
  · exact Filter.Eventually.of_forall fun u =>
      (hw.comp (show Continuous (fun x : X => (x,u)) by fun_prop)).continuousAt

#print axioms swap_lower
#print axioms continuous_segment
end SquareFan
