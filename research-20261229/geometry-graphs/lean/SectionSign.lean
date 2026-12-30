import RadialPolar

/-! An integral inequality for a convex defect of a chord length.
Use convex slopes at the sign change of a quadratic. -/
noncomputable section
open Set MeasureTheory
namespace FourSection

def kernel (q t : ℝ) : ℝ := t^2-q*t-1/3
def cost (δ : ℝ → ℝ) (z : ℝ) := ∫ t in (0:ℝ)..z, kernel 0 t * δ t

structure Defect (δ : ℝ → ℝ) : Prop where
  cont : Continuous δ
  cv : ConvexOn ℝ (Icc 0 1) δ
  zero : δ 0 = 0
  nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ δ t

variable {δ : ℝ → ℝ} {z q : ℝ}

lemma kernel_moment (z q : ℝ) :
    (∫ t in (0:ℝ)..z, kernel q t * t) = z^4/4 - q*z^3/3 - z^2/6 := by
  let F := fun t : ℝ => t^4/4-q*t^3/3-t^2/6
  have hd (x : ℝ) : HasDerivAt F (kernel q x*x) x := by
    have d := hasDerivAt_id' x
    convert (((d.pow 4).div_const 4).sub (((d.pow 3).const_mul q).div_const 3)).sub
      ((d.pow 2).div_const 6) using 1
    all_goals first | rfl | (unfold kernel; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous fun t => kernel q t * t by unfold kernel; fun_prop).intervalIntegrable _ _)]
  dsimp [F]
  ring

theorem Defect.sign (hd : Defect δ) (hq : 0 ≤ q) (hq' : q ≤ 1/4)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ z^4/4 - q*z^3/3 - z^2/6) :
    0 ≤ ∫ t in (0:ℝ)..z, kernel q t * δ t := by
  have hc : Continuous (kernel q) := by unfold kernel; fun_prop
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/2 ≤ 1)
    hc.continuousOn (show 0 ∈ Icc (kernel q (1/2)) (kernel q 1) by
      unfold kernel; constructor <;> linarith)
  have hr₀ : 0 < r := by linarith [hr.1]
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr₀.le,hr.2⟩
  let c := δ r/r
  have hc' : 0 ≤ c := div_nonneg (hd.nn r hr') hr₀.le
  have hm : (∫ t in (0:ℝ)..z, c*(kernel q t*t)) ≤ ∫ t in (0:ℝ)..z, kernel q t*δ t := by
    refine intervalIntegral.integral_mono_on hz
      ((show Continuous (fun t => c*(kernel q t*t)) by fun_prop).intervalIntegrable _ _)
      ((hc.mul hd.cont).intervalIntegrable _ _) ?_
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hz'⟩
    have he : kernel q t = (t-r)*(t+r-q) := by unfold kernel at *; linarith
    have ha : 0 ≤ t+r-q := by linarith [ht.1,hr.1]
    rw [show c*(kernel q t*t) = kernel q t*(c*t) by ring]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h,hd.zero,mul_zero]
    rcases le_total t r with htr|htr
    · apply mul_le_mul_of_nonpos_left _ (he ▸ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr htr) ha : kernel q t ≤ 0)
      have htq := hd.cv.secant_mono (left_mem_Icc.mpr zero_le_one) ht' hr' h.ne' hr₀.ne' htr
      rw [hd.zero,sub_zero,sub_zero,sub_zero,sub_zero] at htq
      exact (div_le_iff₀ h).mp htq
    apply mul_le_mul_of_nonneg_left _ (by rw [he]; exact mul_nonneg (sub_nonneg.mpr htr) ha)
    have hrt := hd.cv.secant_mono (left_mem_Icc.mpr zero_le_one) hr' ht' hr₀.ne' h.ne' htr
    rw [hd.zero,sub_zero,sub_zero,sub_zero,sub_zero] at hrt
    exact (le_div_iff₀ h).mp hrt
  rw [intervalIntegral.integral_const_mul,kernel_moment] at hm
  exact (mul_nonneg hc' hb).trans hm

theorem Defect.weight (hd : Defect δ) :
    (∫ t in (0:ℝ)..1, t*δ t) ≤ 4*cost δ 1 := by
  have hc := hd.cont
  have hi := hd.sign (q := 1/4) (by norm_num) le_rfl (z := 1) zero_le_one le_rfl (by norm_num)
  have he : (fun t => kernel (1/4) t * δ t) =
      (fun t => kernel 0 t * δ t - (1/4)*(t*δ t)) := by
    funext t; unfold kernel; ring
  rw [he,intervalIntegral.integral_sub
    ((show Continuous (fun t => kernel 0 t * δ t) by unfold kernel; fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => 1/4*(t*δ t)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  unfold cost
  linarith

#print axioms Defect.sign
#print axioms Defect.weight
end FourSection
