import Mathlib

namespace E86Residual

theorem diagonal (a u b : ℝ) (ha : 0 < a) :
    (u+(a-1)*b)/a + (a-1)/a*(u-b)=u := by
  field_simp
  ring

theorem off_diagonal (a u b : ℝ) (ha : 1 < a) :
    (u+(a-1)*b)/a - ((a-1)/a*(u-b))/(a-1)=b := by
  have ha' : 0 < a := by linarith
  have hc : 0 < a-1 := by linarith
  field_simp
  ring

theorem parts_nonneg (a u b : ℝ) (ha : 1 ≤ a) (hb : b ≤ u)
    (h : 0 ≤ u+(a-1)*b) : 0 ≤ (u+(a-1)*b)/a ∧ 0 ≤ (a-1)/a*(u-b) := by
  have hp : 0 < a := by linarith
  exact ⟨div_nonneg h hp.le, mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hp.le)
           (sub_nonneg.mpr hb)⟩

theorem rare_sign (a n B H : ℝ) (ha : 1 < a)
    (hB : B ≤ (a-1)/(n-1)) (hh : 0 ≤ H) :
    B*(H/(a-1)) ≤ H/(n-1) := by
  have hp : 0 < a-1 := by linarith
  have h := mul_le_mul_of_nonneg_right hB (div_nonneg hh hp.le)
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

theorem transverse_test (d b : ℝ) : (d+b) + (d+b) - 2*b = 2*d := by ring

theorem two_shifts (z : ℝ) : 4 * 2 * (2*z*(1-z)^2) / 16 = z*(1-z)^2 := by ring

theorem orientation (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (h : a+b < 4) :
    ((a : ℤ) - b ≤ 0 → a ≤ 1) ∧ (0 ≤ (a : ℤ) - b → b ≤ 1) := by omega

theorem pattern (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (j m : ℕ) :
    (z*(1-z)^2)^(j+m) ≤ z^j*(1-z)^m := by
  have hp := sub_nonneg.mpr hz'
  have ht : (1-z)^2 ≤ 1-z := by nlinarith
  have hz₁ : z*(1-z)^2 ≤ z := by nlinarith [mul_le_mul_of_nonneg_left ht hz]
  have hz₂ : z*(1-z)^2 ≤ 1-z := by
    nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg (1-z))]
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hz₁ j)
    (pow_le_pow_left₀ (by positivity) hz₂ m) (by positivity) (by positivity)

theorem vertex_cancel (a b c d f g h k : ℝ) :
    ((a-(f+g)/2)+(b-(h+k)/2))-((c-(f+h)/2)+(d-(g+k)/2))=a+b-(c+d) := by
  ring

theorem square_split (x y b : ℝ) :
    (x-b)^2 = (x-y)^2 + 2*(x-y)*(y-b) + (y-b)^2 := by ring

theorem local_cost (a b v : ℝ) (ha : 1 ≤ a) (hb : b ≤ -1) :
    2 ≤ (a-v)^2 + (b-v)^2 := by
  nlinarith [sq_nonneg (a+b-2*v), sq_nonneg (a-b-2)]

theorem variance_charge (a b g : ℝ) (hg : 0 ≤ g) (ha : g ≤ a) (hb : g ≤ b) :
    4*g^2 ≤ (a*b*4+b*a*4)/2 := by
  nlinarith [mul_le_mul ha hb hg (hg.trans ha)]

theorem endpoint_reassign (j m : ℕ) (u : ℝ) :
    (1:ℝ)^j*(1-1:ℝ)^m*u = if m = 0 then u else 0 := by
  cases m <;> simp

theorem one_row_countercheck (j : ℕ) :
    ((1:ℝ)-1)/1*(1-0) = 0 ∧
    (1:ℝ)^j*(1-1:ℝ)^0*1 = 1 ∧
    (1:ℝ)*(1-1:ℝ)^2 = 0 := by simp

theorem residual_atom (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b=0) : a=0 ∧ b=0 := by constructor <;> linarith

end E86Residual

#print axioms E86Residual.diagonal
#print axioms E86Residual.off_diagonal
#print axioms E86Residual.parts_nonneg
#print axioms E86Residual.rare_sign
#print axioms E86Residual.transverse_test
#print axioms E86Residual.two_shifts
#print axioms E86Residual.orientation
#print axioms E86Residual.pattern
#print axioms E86Residual.vertex_cancel
#print axioms E86Residual.square_split
#print axioms E86Residual.local_cost
#print axioms E86Residual.variance_charge
#print axioms E86Residual.endpoint_reassign
#print axioms E86Residual.one_row_countercheck
#print axioms E86Residual.residual_atom
