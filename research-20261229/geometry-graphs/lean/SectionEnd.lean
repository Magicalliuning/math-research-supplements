import SectionSign

/-! Quantitative control close to a supporting line from the last part of
a chord integral. Convexity is used twice, without differentiability. -/
noncomputable section
open Set MeasureTheory
namespace FourSection
variable {δ : ℝ → ℝ} {u z t : ℝ}

lemma Defect.head (hd : Defect δ) (hz : 14/15 ≤ z) (hz' : z ≤ 1) :
    0 ≤ cost δ z := by
  apply hd.sign (by norm_num) (by norm_num) (by linarith) hz'
  have h : 2 ≤ 3*z^2 := by nlinarith
  nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]

lemma Defect.tail (hd : Defect δ) (hz : 14/15 ≤ z) (hz' : z ≤ 1) :
    (1-z)*δ ((1+z)/2) ≤ 2*cost δ 1 := by
  have hc := hd.cont
  have hv : (∫ _t in z..1, 2*δ ((1+z)/2)) ≤
      ∫ t in z..1, δ t + δ (1+z-t) := by
    apply intervalIntegral.integral_mono_on hz' (intervalIntegrable_const)
      ((show Continuous (fun t => δ t + δ (1+z-t)) by fun_prop).intervalIntegrable _ _)
    intro x hx
    have hm := hd.cv.2 (show x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
      (show 1+z-x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, show 1/2*x + 1/2*(1+z-x)=(1+z)/2 by ring] at hm
    linarith
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add
    (hc.intervalIntegrable _ _)
    ((show Continuous (fun t => δ (1+z-t)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,add_sub_cancel_right,
    show 1+z-1=z by ring] at hv
  have hk : Continuous (fun t => kernel 0 t*δ t) := by unfold kernel; fun_prop
  have hineq : (∫ t in z..1, δ t) ≤ ∫ t in z..1, 2*(kernel 0 t*δ t) := by
    refine intervalIntegral.integral_mono_on hz' (hc.intervalIntegrable _ _)
      ((show Continuous (fun t => 2*(kernel 0 t*δ t)) by unfold kernel; fun_prop).intervalIntegrable _ _) ?_
    intro x hx
    have h₀ : 1 ≤ 2*kernel 0 x := by
      unfold kernel
      nlinarith [hx.1]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h₀ (hd.nn x ⟨by linarith [hx.1],hx.2⟩)
  rw [intervalIntegral.integral_const_mul] at hineq
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hk.intervalIntegrable (μ := volume) 0 z) (hk.intervalIntegrable z 1)
  have hh := hd.head hz hz'
  unfold cost at *
  linarith

theorem Defect.end_bound (hd : Defect δ) (hu : 0 < u) (hu' : u ≤ 1/75)
    (hl : cost δ 1 ≤ u/3) (ht : 0 ≤ t) (ht' : t ≤ 1-2*u) : δ t ≤ 1/6 := by
  have hx := hd.tail (z := 1-4*u) (by linarith) (by linarith)
  rw [show (1+(1-4*u))/2=1-2*u by ring] at hx
  have hm : δ (1-2*u) ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ hu
    linarith
  rcases ht.eq_or_lt with h|h
  · rw [← h,hd.zero]; norm_num
  have hpos : 0 < 1-2*u := by linarith
  have hsec := hd.cv.secant_mono (left_mem_Icc.mpr zero_le_one)
    (show t ∈ Icc (0:ℝ) 1 from ⟨ht,by linarith⟩)
    (show 1-2*u ∈ Icc (0:ℝ) 1 from ⟨hpos.le,by linarith⟩) h.ne' hpos.ne' ht'
  simp only [hd.zero,sub_zero,div_le_div_iff₀ h hpos] at hsec
  apply le_of_mul_le_mul_right _ hpos
  exact hsec.trans (mul_le_mul hm ht' ht (by norm_num))

#print axioms Defect.tail
#print axioms Defect.end_bound
end FourSection
