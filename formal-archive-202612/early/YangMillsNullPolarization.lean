import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace YangMillsNullPolarization
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The kk component under a null translation is a quadratic polynomial
in its parameter. Positivity rules out all nonconstant coefficients. Four
finite shear parameters suffice; no limit of distributions is involved. -/
theorem shear_rigidity (A B C : V)
    (h : ∀ t : ℝ, ‖A+t^2 • C+t • B‖=‖A‖) : B=0 ∧ C=0 := by
  have sym (t : ℝ) :
      t^2*(‖B‖^2+2*inner ℝ A C)+t^4*‖C‖^2=0 := by
    have p := congrArg (fun x : ℝ => x^2) (h t)
    have m := congrArg (fun x : ℝ => x^2) (h (-t))
    simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at p m
    nlinarith [p,m]
  have s := sym 1
  have t := sym 2
  norm_num at s t
  have z : ‖C‖^2=0 := by linarith
  have cz : C=0 := norm_eq_zero.mp (by nlinarith)
  have bz : B=0 := by
    rw [cz] at s
    simp at s
    exact s
  exact ⟨bz,cz⟩

/-- In the transverse symmetric tensor on a null shell, shears along the
two coordinate axes and their diagonal leave only the kk polarization. -/
theorem only_null_square (A B₁ B₂ C₁ C₂ C₁₂ : V)
    (h₁ : ∀ t : ℝ, ‖A+t^2 • C₁+t • B₁‖=‖A‖)
    (h₂ : ∀ t : ℝ, ‖A+t^2 • C₂+t • B₂‖=‖A‖)
    (h₃ : ∀ t : ℝ, ‖A+t^2 • (C₁+2 • C₁₂+C₂)+t • (B₁+B₂)‖=‖A‖) :
    B₁=0 ∧ B₂=0 ∧ C₁=0 ∧ C₂=0 ∧ C₁₂=0 := by
  obtain ⟨b₁,c₁⟩ := shear_rigidity _ _ _ h₁
  obtain ⟨b₂,c₂⟩ := shear_rigidity _ _ _ h₂
  have mix := (shear_rigidity _ _ _ h₃).2
  rw [c₁,c₂,zero_add,add_zero,two_nsmul] at mix
  have normz := congrArg norm mix
  rw [← two_smul ℝ C₁₂,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),norm_zero] at normz
  exact ⟨b₁,b₂,c₁,c₂,norm_eq_zero.mp (by linarith)⟩
end
end YangMillsNullPolarization
