import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

namespace YangMillsSpatialCharge
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- After rescaling spatial momentum y = R p, the spatial weight in the
integration measure absorbs |y|^3 |hat chi(y)|^2 / 2. Here r = |y|. -/
def ratio (R r s : ℝ) := r / Real.sqrt (r^2+s*R^2)

theorem ratio_cap (R r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    0 ≤ ratio R r s ∧ ratio R r s ≤ 1 := by
  have lower : r ≤ Real.sqrt (r^2+s*R^2) := by
    calc
      r = Real.sqrt (r^2) := (Real.sqrt_sq hr.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hs (sq_nonneg R)))
  exact ⟨div_nonneg hr.le (Real.sqrt_nonneg _),(div_le_one (hr.trans_le lower)).mpr lower⟩

theorem massive_ratio (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => ratio R r s) atTop (𝓝 0) := by
  have powlim : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
  have grows : Tendsto (fun R : ℝ => r^2+s*R^2) atTop atTop :=
    tendsto_atTop_mono (fun R => le_add_of_nonneg_left (sq_nonneg r)) (powlim.const_mul_atTop hs)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp grows)

/-- The fixed-shape local charge reads only the null mass atom. The
dominating function W permits a tempered mass tail and must be integrable
against the actual weighted momentum/mass measure. -/
theorem charge_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r s : X → ℝ) (mr : Measurable r) (ms : Measurable s)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hs : ∀ᵐ x ∂μ, 0 ≤ s x)
    (h : ℝ → ℝ) (mh : Continuous h) (W : X → ℝ) (iW : Integrable W μ)
    (bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂μ, ‖h (Real.sqrt (s x+(r x/R)^2))‖ ≤ W x) :
    Tendsto (fun R : ℝ => ∫ x, ratio R (r x) (s x)*h (Real.sqrt (s x+(r x/R)^2)) ∂μ)
      atTop (𝓝 (∫ _x in {x | s x=0}, h 0 ∂μ)) := by
  let F (R : ℝ) (x : X) := ratio R (r x) (s x)*h (Real.sqrt (s x+(r x/R)^2))
  let A := {x | s x=0}.indicator (fun _ : X => h 0)
  have me (R : ℝ) : AEStronglyMeasurable (F R) μ := by
    apply Measurable.aestronglyMeasurable
    dsimp [F,ratio]
    fun_prop
  have dom : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂μ, ‖F R x‖ ≤ W x := by
    filter_upwards [bound] with R hb
    filter_upwards [hr,hs,hb] with x hx hy hh
    have cap := ratio_cap R (r x) (s x) hx hy
    simp only [F,norm_mul,Real.norm_eq_abs,abs_of_nonneg cap.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) cap.2).trans hh
  have pt : ∀ᵐ x ∂μ, Tendsto (fun R => F R x) atTop (𝓝 (A x)) := by
    filter_upwards [hr,hs] with x hx hy
    have rt : Tendsto (fun R : ℝ => r x/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have en : Tendsto (fun R : ℝ => h (Real.sqrt (s x+(r x/R)^2))) atTop (𝓝 (h (Real.sqrt (s x)))) := by
      apply (mh.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto)).comp
      simpa using (rt.pow 2).const_add (s x)
    by_cases hz : s x=0
    · simpa only [F,A,ratio,hz,zero_mul,add_zero,Real.sqrt_sq hx.le,div_self hx.ne',one_mul,
        indicator_of_mem (show x ∈ {y | s y=0} from hz),Real.sqrt_zero] using en
    · have lim := (massive_ratio (r x) (lt_of_le_of_ne hy (Ne.symm hz))).mul en
      simpa only [F,A,indicator_of_notMem (show x ∉ {y | s y=0} from hz),zero_mul] using lim
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := A)
    W (Filter.Eventually.of_forall me) dom iW pt
  simpa only [F,A,integral_indicator (measurableSet_eq_fun ms measurable_const)] using lim
end
end YangMillsSpatialCharge
