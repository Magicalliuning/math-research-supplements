import Mathlib

open Matrix
namespace WeightedExchange
variable {n k m : Type} [Fintype n] [Fintype k]

theorem subtract_right [DecidableEq n] (W : Matrix k n ℝ) (J D F : Matrix k k ℝ) (X : Matrix n n ℝ)
    (iso : Wᵀ*W = 1) (orth : Wᵀ*J*W = 0) :
    Wᵀ*J*D*W*X = Wᵀ*J*(D*(W*X*Wᵀ) - W*X*Wᵀ*F)*W := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have h : Wᵀ*(J*W) = 0 := by rw [← Matrix.mul_assoc, orth]
  have h' (R : Matrix n n ℝ) : Wᵀ*(J*(W*R)) = 0 := by
    rw [← Matrix.mul_assoc J W R, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  simp only [Matrix.mul_assoc, iso, Matrix.mul_one, h', sub_zero]

variable [Fintype m]
theorem last_column (M N : Matrix m n ℝ) (Z : Matrix m m ℝ) (A X : Matrix n n ℝ)
    (orth : A + Mᵀ*Z*N = 0) :
    Mᵀ*Z*(N*X*Nᵀ) = -(A*X*Nᵀ) := by
  have h := congrArg (fun B : Matrix n n ℝ => B*X*Nᵀ) orth
  simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa only [Matrix.mul_assoc] using h

theorem upper_pair (u v t b : ℝ) (ht : t*b=1) :
    (u-b*v)^2+(v-t*u)^2=(1+b^2)*(v-t*u)^2 := by
  linear_combination (2*u*b*v-u^2*(t*b+1))*ht

theorem split_error (a b : ℝ) : (a/2+b)^2 ≤ (5/4)*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b/2)]

theorem pay (l q v z f e t b d : ℝ)
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hf : 0 ≤ f) (he : 0 ≤ e) (ht : 384/1000 ≤ t) (hb : 259/100 ≤ b)
    (hd : 1904/1000 ≤ d) :
    (16/100)*(l+q+v+z+f+e) ≤
    (d/4-(1-t)/2)*l+(t-62/100)*q+
      ((1+b)/2-100/62)*v+((t+b-2)/2-(1-t)/2)*z+b*f/2+e/4+(40/100)*q := by
  linarith only [hl,hq,hv,hz,hf,he,
    mul_le_mul_of_nonneg_right ht hl, mul_le_mul_of_nonneg_right hd hl,
    mul_le_mul_of_nonneg_right ht hq, mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_right hb hz, mul_le_mul_of_nonneg_right ht hz,
    mul_le_mul_of_nonneg_right hb hf]

theorem margins :
    (1+(26/10:ℝ)^2)*(1+(385/1000)^2)+4 < 13 ∧
    (1+(26/10:ℝ))^2+(1+385/1000)^2 < 15 ∧
    1+2*(26/10:ℝ)^2 < 15 ∧
    15 < (31/8:ℝ)^2 ∧
    (15/2:ℝ)+(96/100)*(15+31/8)+(31/100)*(15/2) < 28 := by
  norm_num

#print axioms subtract_right
#print axioms last_column
#print axioms upper_pair
#print axioms split_error
#print axioms pay
#print axioms margins
end WeightedExchange
