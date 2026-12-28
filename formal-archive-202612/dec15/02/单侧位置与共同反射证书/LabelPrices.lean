import Mathlib

open Matrix

namespace LabelPrices

theorem sum_budget {R : Type} [AddCommGroup R] [Module ℝ R] (v a b c d : R)
    (h : a + b + c + d = v) :
    ((1336300/10^6 : ℝ) • v + (921710/10^6 : ℝ) • a) +
    ((658500/10^6 : ℝ) • v + (921710/10^6 : ℝ) • b +
     (-49669/10^6 : ℝ) • ((3:ℝ) • b + a - v)) +
    ((658500/10^6 : ℝ) • v + (921710/10^6 : ℝ) • c +
     (-49669/10^6 : ℝ) • ((3:ℝ) • c + a - v)) +
    ((658500/10^6 : ℝ) • v + (921710/10^6 : ℝ) • d +
     (-49669/10^6 : ℝ) • ((3:ℝ) • d + a - v)) = (4233510/10^6 : ℝ) • v := by
  subst v
  module

theorem gram_zero {n : Type} [Fintype n] [DecidableEq n]
    (R W : Matrix n n ℝ) (hs : Rᵀ = R) (hu : R*R = 1) :
    (R*W)ᵀ*(R*W) = Wᵀ*W ∧ Wᵀ*(R*W) = (R*W)ᵀ*W := by
  rw [transpose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc R R, hu, one_mul, Matrix.mul_assoc]
  exact ⟨rfl, rfl⟩

theorem general_budget (v a b c d : ℝ) :
    1336300*v + 921710*a +
    (658500+49669)*3*v + (921710-3*49669)*(b+c+d) - 3*49669*a =
    (1336300+3*(658500+49669))*v + 772703*(a+b+c+d) := by ring

theorem symmetric_charge {n : Type} [Fintype n]
    (L T U : Matrix n n ℝ) (hs : Tᵀ = T)
    (h : Uᵀ = U) (inv : T*U*Lᵀ=Lᵀ) (σ : ℝ) (sgn : σ^2 = 1) :
    (T - σ • (L+Lᵀ) + L*U*Lᵀ) =
    (σ • T - L)*U*(σ • T - L)ᵀ + (T-T*U*T) := by
  have inv' := congrArg Matrix.transpose inv
  simp only [transpose_mul,transpose_transpose,hs,h,Matrix.mul_assoc] at inv'
  have hl : L*U*T = L := by simpa only [Matrix.mul_assoc] using inv'
  have hj : σ • σ • (T*U*T) = T*U*T := by
    rw [smul_smul, ← sq, sgn, one_smul]
  simp only [transpose_sub,transpose_smul,hs,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul,hl,inv,hj,smul_add,smul_sub]
  abel

#print axioms sum_budget
#print axioms gram_zero
#print axioms general_budget
#print axioms symmetric_charge
end LabelPrices
