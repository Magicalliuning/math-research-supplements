import YangMillsBoostDensity
open scoped Topology
namespace YangMillsJointObserver
open MeasureTheory Filter Set Polynomial
noncomputable section
abbrev Params := ℝ × ℝ × ℝ

def test (p : Params) (z : ℝ) :=
  if p.1*Real.sqrt (1+z^2) < p.2.2+p.2.1*z then
    max 0 (2-(p.2.2+p.2.1*z)/p.1) else 0

def observe (p : Params) := (∫ z in Icc (-2:ℝ) 2, test p z)/(2*p.1)

theorem bound (p : Params) (Epos : 0 < p.1) (z : ℝ) : test p z ∈ Icc (0:ℝ) 1 := by
  have sq : 1 ≤ Real.sqrt (1+z^2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  unfold test
  split_ifs with h
  · constructor
    · exact le_max_left _ _
    · apply max_le (by norm_num)
      have lt : 1 < (p.2.2+p.2.1*z)/p.1 :=
        (one_lt_div Epos).mpr (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left sq Epos.le) h)
      linarith
  · exact ⟨le_rfl,zero_le_one⟩

theorem finite_boundary (E q y : ℝ) (hE : 0 < E) (hy : 0 < y) :
    {z : ℝ | E*Real.sqrt (1+z^2)=y+q*z}.Finite := by
  let p : Polynomial ℝ := C (E^2-q^2)*X^2-C (2*y*q)*X+C (E^2-y^2)
  have nz : p ≠ 0 := by
    intro h
    have a := congrArg (Polynomial.eval (1:ℝ)) h
    have b := congrArg (Polynomial.eval (-1:ℝ)) h
    have c := congrArg (Polynomial.eval (0:ℝ)) h
    simp [p] at a b c
    have yz : y*q=0 := by nlinarith [a,b]
    have qz : q=0 := (mul_eq_zero.mp yz).resolve_left hy.ne'
    subst q
    nlinarith [sq_pos_of_pos hE]
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro z hz
  have h := congrArg (fun t : ℝ => t^2) (show E*Real.sqrt (1+z^2)=y+q*z from hz)
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h
  change p.eval z = 0
  simp [p]
  nlinarith [h]

/-- Joint continuity at positive energy, including zero spatial momentum
and the null boundary. No shell density continuity is assumed. -/
theorem continuous_observe (p : Params) (hE : 0 < p.1) (hy : 0 < p.2.2) :
    ContinuousAt observe p := by
  let U := Icc (-2:ℝ) 2
  let μ := volume.restrict U
  have meas (a : Params) : AEStronglyMeasurable (test a) μ := by
    unfold test
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have nearE : ∀ᶠ a : Params in 𝓝 p, 0 < a.1 := continuous_fst.continuousAt.eventually (Ioi_mem_nhds hE)
  have dom : ∀ᶠ a in 𝓝 p, ∀ᵐ z ∂μ, ‖test a z‖ ≤ 1 := by
    filter_upwards [nearE] with a ha
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (bound a ha z).1]
    exact (bound a ha z).2
  have integ : Integrable (fun _ : ℝ => (1:ℝ)) μ := by
    exact integrableOn_const (by simp [U,Real.volume_Icc])
  have ae : ∀ᵐ z ∂volume, p.1*Real.sqrt (1+z^2) ≠ p.2.2+p.2.1*z := by
    apply ae_iff.mpr
    simpa using (finite_boundary _ _ _ hE hy).measure_zero (μ := volume)
  have pt : ∀ᵐ z ∂μ, Tendsto (fun a => test a z) (𝓝 p) (𝓝 (test p z)) := by
    filter_upwards [ae_restrict_of_ae ae] with z hz
    have l : Continuous (fun a : Params => a.1*Real.sqrt (1+z^2)) := by fun_prop
    have r : Continuous (fun a : Params => a.2.2+a.2.1*z) := by fun_prop
    rcases lt_or_gt_of_ne hz with lo|up
    · have ct : ContinuousAt (fun a : Params => max 0 (2-(a.2.2+a.2.1*z)/a.1)) p := by fun_prop (disch := exact hE.ne')
      rw [test,if_pos lo]
      apply ct.tendsto.congr'
      filter_upwards [l.continuousAt.eventually_lt r.continuousAt lo] with a ha
      exact (if_pos ha).symm
    · rw [test,if_neg up.not_gt]
      apply tendsto_const_nhds.congr'
      filter_upwards [r.continuousAt.eventually_lt l.continuousAt up] with a ha
      exact (if_neg ha.not_gt).symm
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := test) (f := test p)
    (fun _ => (1:ℝ)) (Eventually.of_forall meas) dom integ pt
  exact lim.div (tendsto_const_nhds.mul continuous_fst.continuousAt.tendsto) (by positivity)
end
end YangMillsJointObserver
