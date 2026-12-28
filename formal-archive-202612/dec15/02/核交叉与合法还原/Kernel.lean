import Mathlib

namespace KernelLift
open Matrix
open scoped RealInnerProductSpace

/-- The forced cross contribution can be evaluated on the occupied column span alone. -/
theorem projected_gradient {O S R : Type*} [Fintype O] [Fintype S]
    (D : Matrix O S ℝ) (G : Matrix O R ℝ) (C E : Matrix S R ℝ)
    (h : Dᵀ * G = (Dᵀ * D) * C) :
    (D * E)ᵀ * G = (D * E)ᵀ * (D * C) := by
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h]

/-- No cancellation across all four Walsh completions. -/
theorem phase_average {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z w : E) :
    ‖(x+y)+(z+w)‖^2 + ‖(x+y)-(z+w)‖^2 +
    ‖(x-y)+(z-w)‖^2 + ‖(x-y)-(z-w)‖^2 =
      4*(‖x‖^2+‖y‖^2+‖z‖^2+‖w‖^2) := by
  have h (a b : E) : ‖a+b‖^2 + ‖a-b‖^2 = 2*(‖a‖^2+‖b‖^2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  linarith only [h (x+y) (z+w), h (x-y) (z-w), h x y, h z w]

theorem clipped_cross (b c z r : ℝ) (hc : 0 < c)
    (hr : 0 ≤ r) (hrb : r ≤ b/c) (hrz : r^2 ≤ z) :
    0 ≤ 2*b*r-c*r^2 ∧ c*r^2 ≤ 2*b*r-c*r^2 ∧ r^2 ≤ z := by
  have h := (le_div_iff₀ hc).mp hrb
  have h' : c*r^2 ≤ 2*b*r-c*r^2 := by nlinarith [mul_le_mul_of_nonneg_right h hr]
  exact ⟨(mul_nonneg hc.le (sq_nonneg _)).trans h', h', hrz⟩

/-- Complete the square in the positive defect metric. -/
theorem defect_cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b g : E) : -(‖g‖^2)/4 ≤ ⟪b,b+g⟫ := by
  have h := sq_nonneg ‖b + b + g‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq] at h
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  linarith only [h]

/-- Signed first repair, normalized with c=s+1. -/
theorem first_gain (v a b c z t eps g : ℝ)
    (hc : 0 < c) (hz : 0 < z) (hv : 0 < v)
    (ht : t = v/(4*z)) (hb : b ≤ z) (ha : v = b-a/c)
    (he : eps ≤ c*v^2/(32*z))
    (hg : -eps+t*((1-t)*c*b-a)-(3/2)*c*t^2*z ≤ g) :
    c*v^2/(16*z) ≤ g := by
  have ea : a = c*(b-v) := by
    have h : a/c = b-v := by linarith
    rw [div_eq_iff hc.ne'] at h
    linarith
  have h1 : t*(c*b-a)-(5/2)*c*t^2*z = 3*(c*v^2/(32*z)) := by
    rw [ht, ea]
    field_simp
    ring
  have h2 := mul_le_mul_of_nonneg_left hb (mul_nonneg hc.le (sq_nonneg t))
  have h3 : c*v^2/(16*z) = 2*(c*v^2/(32*z)) := by field_simp; ring
  linarith only [h1,h2,h3,he,hg]

theorem mass_bound (v c z m n : ℝ)
    (hv : 0 < v) (hz : 0 < z) (hc : 6 ≤ c) (hc' : c ≤ 7)
    (hx : v ≤ 2*z) (hm : m ≤ v/2)
    (hn : n ≤ 3 + 240/(c*v^2/(16*z))*45*m) :
    n * c * v ≤ 86442*z := by
  have h0 : 0 < c := by linarith
  have up := mul_le_mul_of_nonneg_right hn (show 0 ≤ c*v by positivity)
  have e : (3+240/(c*v^2/(16*z))*45*m)*(c*v) = 3*c*v+172800*z*m/v := by
    field_simp
    ring
  rw [e] at up
  have f : 172800*z*m/v ≤ 86400*z := by
    rw [div_le_iff₀ hv]
    nlinarith only [mul_le_mul_of_nonneg_left hm hz.le]
  linarith only [up,f,mul_le_mul_of_nonneg_right hc' hv.le,hx]

theorem score (v c z n : ℝ)
    (hv : 0 < v) (hz : 0 < z) (hc : 6 ≤ c) (hn : 0 < n)
    (hm : n*c*v ≤ 86442*z) :
    v^3/(2^22*z^2) ≤ (c*v^2/(16*z))/(64*n) := by
  field_simp
  have h : n*v ≤ 14407*z := by nlinarith only [hm,mul_le_mul_of_nonneg_right hc (show 0 ≤ n*v by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hc hz.le,hz]

/-- On the support the external correction has a setting-independent cross Gram. -/
theorem ordinary_column {O S R : Type*} [Fintype O] [Fintype S] [DecidableEq S]
    (J : Matrix O S ℝ) (G : Matrix O R ℝ) (L : Matrix S R ℝ) (D : Matrix S S ℝ)
    (hj : Jᵀ * J = 1) :
    (J*D)ᵀ * (G - J * (Jᵀ * G - L)) = Dᵀ * L := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, hj,
    Matrix.one_mul, sub_sub_cancel]

theorem ordinary_gain (s e eps : ℝ) (hs : 0 < s+1) :
    -eps + 2*e/(s+1) - e/(s+1)^2 - s*e/(s+1)^2 = e/(s+1)-eps := by
  field_simp
  ring

#print axioms ordinary_column
#print axioms ordinary_gain
#print axioms projected_gradient
#print axioms phase_average
#print axioms clipped_cross
#print axioms defect_cross
#print axioms first_gain
#print axioms mass_bound
#print axioms score
end KernelLift
