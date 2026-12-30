import YangMillsBoostDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Roots

namespace YangMillsBoostContinuity
open MeasureTheory Set Filter YangMillsBoostDensity Polynomial
open scoped Topology
noncomputable section

def edge (E q y : ℝ) := {u : ℝ | u ∈ Ioo 1 2 ∧ |y-E*u| = q*Real.sqrt (u^2-1)}

theorem finite_edge (E q : ℝ) {y : ℝ} (hy : 0 < y) : (edge E q y).Finite := by
  let p : Polynomial ℝ := C (E^2-q^2)*X^2-C (2*E*y)*X+C (y^2+q^2)
  have nz : p ≠ 0 := by
    intro h
    have eval := congrArg (Polynomial.eval 0) h
    simp [p] at eval
    nlinarith [sq_pos_of_pos hy,sq_nonneg q]
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro u hu
  obtain ⟨⟨u1,_⟩,eqn⟩ := hu
  have sqr : 0 ≤ u^2-1 := by nlinarith [mul_pos (sub_pos.mpr u1) (by linarith : 0 < u+1)]
  have same := congrArg (fun x : ℝ => x^2) eqn
  simp only [sq_abs,mul_pow,Real.sq_sqrt sqr] at same
  change p.eval u=0
  simp [p]
  nlinarith [same]

theorem continuous_density (E q : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (density E q) y := by
  let f (v u : ℝ) := (cell E q v).indicator (fun t => 2-t) u
  let B := (Ioo (1:ℝ) 2).indicator (fun _ => (1:ℝ))
  have me (v : ℝ) : AEStronglyMeasurable (f v) volume :=
    ((measurable_const.sub measurable_id).indicator (open_cell E q v).measurableSet).aestronglyMeasurable
  have bound (v u : ℝ) : ‖f v u‖ ≤ B u := by
    by_cases hu : u ∈ cell E q v
    · simp only [f,indicator_of_mem hu,B,indicator_of_mem hu.1,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hu.1.2],by linarith [hu.1.1]⟩
    · rw [show f v u=0 from indicator_of_notMem hu _,norm_zero]
      by_cases h : u ∈ Ioo (1:ℝ) 2 <;> simp [B,h]
  have ib : Integrable B := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioo]))
  have aez : ∀ᵐ u ∂volume, u ∉ edge E q y := by
    apply ae_iff.mpr
    simpa using (finite_edge E q hy).measure_zero (μ := volume)
  have pt : ∀ᵐ u ∂volume, Tendsto (fun v => f v u) (𝓝 y) (𝓝 (f y u)) := by
    filter_upwards [aez] with u hz
    apply tendsto_const_nhds.congr'
    by_cases hi : u ∈ Ioo (1:ℝ) 2
    · have ne : |y-E*u| ≠ q*Real.sqrt (u^2-1) := fun e => hz ⟨hi,e⟩
      have hcont : Continuous (fun v : ℝ => |v-E*u|) := by fun_prop
      rcases lt_or_gt_of_ne ne with lo|up
      · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const lo] with v hv
        simp only [f,indicator_of_mem (show u ∈ cell E q y from ⟨hi,lo⟩),
          indicator_of_mem (show u ∈ cell E q v from ⟨hi,hv⟩)]
      · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt up] with v hv
        simp only [f,indicator_of_notMem (show u ∉ cell E q y from fun h => up.not_gt h.2),
          indicator_of_notMem (show u ∉ cell E q v from fun h => hv.not_gt h.2)]
    · exact Eventually.of_forall fun v => by
        simp only [f,indicator_of_notMem (show u ∉ cell E q y from fun h => hi h.1),
          indicator_of_notMem (show u ∉ cell E q v from fun h => hi h.1)]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := f) (f := f y)
    B (Eventually.of_forall me) (Eventually.of_forall (fun v => ae_of_all _ (bound v))) ib pt
  change Tendsto (fun v => density E q v) (𝓝 y) (𝓝 (density E q y))
  simpa only [density,f,integral_indicator (open_cell E q _).measurableSet] using lim.div_const (2*q)

end
end YangMillsBoostContinuity
