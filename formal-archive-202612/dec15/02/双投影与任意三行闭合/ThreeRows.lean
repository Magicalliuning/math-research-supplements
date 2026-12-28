import Mathlib

open Matrix
namespace ThreeRows

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq n]

theorem contact (Y : Matrix n n ℝ) (T G K N : Matrix m n ℝ)
    (R J L : Matrix k n ℝ) (hY : Yᵀ = Y)
    (i : Gᵀ * G + Jᵀ * J + Lᵀ * L = 1)
    (j : Rᵀ * R + Kᵀ * K + Nᵀ * N = 1) :
    (T*Y*Gᵀ)*(L*Y*Gᵀ)ᵀ + (T*Y*Jᵀ)*(L*Y*Jᵀ)ᵀ + (T*Y*Lᵀ)*(L*Y*Lᵀ)ᵀ =
      (T*Y*Rᵀ)*(L*Y*Rᵀ)ᵀ + (T*Y*Kᵀ)*(L*Y*Kᵀ)ᵀ + (T*Y*Nᵀ)*(L*Y*Nᵀ)ᵀ := by
  have h := congrArg (fun Z : Matrix n n ℝ => T*Y*Z*Y*Lᵀ) (i.trans j.symm)
  simpa only [transpose_mul, transpose_transpose, hY, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc] using h

theorem residual (Y : Matrix n n ℝ) (G K : Matrix m n ℝ) (R J L : Matrix k n ℝ)
    (hY : Yᵀ = Y) (i : Gᵀ * G + Jᵀ * J + Lᵀ * L = 1) :
    (-(G*Y*Gᵀ-(K*Y*Gᵀ)ᵀ)ᵀ)*(G*Rᵀ)+(K*Y*Jᵀ)*(J*Rᵀ)+(K*Y*Lᵀ)*(L*Rᵀ)
       = (R*Y*Kᵀ)ᵀ-(G*Y*Gᵀ)*(G*Rᵀ) := by
  have h := congrArg (fun Z : Matrix n n ℝ => K*Y*Z*Rᵀ) i
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul] at h
  simp only [transpose_sub, transpose_transpose, transpose_mul,hY, Matrix.neg_mul,
    Matrix.sub_mul, Matrix.mul_assoc]
  rw [← h]
  abel

theorem same_compression (Y : Matrix n n ℝ) (G K N : Matrix m n ℝ) (R : Matrix k n ℝ)
    (hY : Yᵀ = Y) (j : Rᵀ * R + Kᵀ * K + Nᵀ * N = 1) :
    (G*Y*Gᵀ-(K*Y*Gᵀ)ᵀ) - (G*Rᵀ)*(R*Y*Gᵀ-R*Y*Kᵀ) =
       (G*Kᵀ)*(G*Y*Kᵀ-K*Y*Kᵀ)ᵀ+(G*Nᵀ)*(G*Y*Nᵀ-K*Y*Nᵀ)ᵀ := by
  have h := congrArg (fun Z : Matrix n n ℝ => G*Z*Y*(Gᵀ-Kᵀ)) j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul,
    Matrix.mul_sub] at h
  simp only [transpose_sub, transpose_transpose, transpose_mul, hY, Matrix.mul_sub,
    Matrix.mul_assoc]
  rw [← h]
  abel

theorem young (e k m : ℝ) : -(5/2)*(m*e)^2-(2/5)*k^2 ≤ 2*m*e*k := by
  nlinarith [sq_nonneg (5*(m*e)+2*k)]

theorem bernstein (r a b c : ℝ) :
    a*r^2+b*r+c=(1-r)^2*c+r*(1-r)*(4*(a/4+b/2+c)-c-(a+b+c))+r^2*(a+b+c) := by
  ring

#print axioms contact
#print axioms residual
#print axioms same_compression
#print axioms young
#print axioms bernstein
end ThreeRows
