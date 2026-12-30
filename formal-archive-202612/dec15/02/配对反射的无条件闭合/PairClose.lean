import Mathlib
namespace PairClose
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem retain (g m : E) :
    ‖m‖^2 = (2/5:ℝ)*‖g‖^2 - (2/3:ℝ)*‖g-m‖^2 +
    (5/3:ℝ)*‖m-(2/5:ℝ) • g‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right, real_inner_comm m g]
  norm_num
  ring

theorem charge (g m : E) (c C : ℝ) (hc : 15379/100000 ≤ c)
    (hC : 47652/100000 ≤ C) :
    (32/100:ℝ)*‖g‖^2 ≤ (5*c/3)*‖m-(2/5:ℝ) • g‖^2 + C*‖g+m‖^2 := by
  have h₁ : 256/1000 ≤ 5*c/3 := by linarith
  have h₂ : 47/100 ≤ C := by linarith
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖m-(2/5:ℝ) • g‖))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖g+m‖)))
  have h := sq_nonneg ‖(1815:ℝ) • m + (919:ℝ) • g‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      real_inner_smul_right,real_inner_comm m g]
  norm_num at h ⊢
  nlinarith [sq_nonneg ‖m‖, sq_nonneg ‖g‖]

theorem cubic (s : ℝ) (hs : 5 < s) (he : s^3-2*s^2-17*s+2=0) :
    519704/100000 < s ∧ s < 519705/100000 ∧ s=1+2*(8/(s-1))+2/s := by
  have h₁ : 0 < s-1 := by linarith
  have h₀ : 0 < s := by linarith
  have cut (x : ℝ) (hx : 5 < x) : 0 < s^2+s*x+x^2-2*(s+x)-17 := by
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hx)]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have t := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (cut (519704/100000) (by norm_num)).le
    linarith
  · by_contra! h
    have t := mul_nonneg (sub_nonneg.mpr h) (cut (519705/100000) (by norm_num)).le
    linarith
  · field_simp
    linarith

theorem coeff (s : ℝ) (hl : 519704/100000 < s) (hu : s < 519705/100000) :
    15379/100000 ≤ (1-2/s)/4 ∧ (1-2/s)/4 ≤ 153793/1000000 ∧
    47652/100000 ≤ 2/(s-1) ∧ 38483/100000 ≤ 2/s ∧
    23/100 + 26123/100000 ≤ (2/s + s/2 - 2)/2 := by
  have hs : 0 < s := by linarith
  have h₁ : 0 < s-1 := by linarith
  have low : (38483:ℝ)/100000 ≤ 2/s := by rw [le_div_iff₀ hs]; linarith
  have high : 2/s ≤ (38484:ℝ)/100000 := by rw [div_le_iff₀ hs]; linarith
  refine ⟨by linarith,by linarith,?_,low,by linarith⟩
  rw [le_div_iff₀ h₁]
  linarith

theorem terminal (x y g : ℝ) (h : (x-y)^2 ≤ 2*g) :
    (23826/100000)*(x-y)^2 - (32/100)*g ≤ (7826/100000)*(x-y)^2 := by linarith
#print axioms retain
#print axioms charge
#print axioms cubic
#print axioms coeff
#print axioms terminal
end PairClose
