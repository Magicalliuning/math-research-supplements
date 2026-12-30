import Mathlib
namespace DualReadout

theorem short (n r s t e : ℝ) (hr : r ≤ 2*e)
    (ht : t ≤ (n-1)*r) (hn : 1 ≤ n)
    (hs : s ≤ 2*t+2*e-r) :
    r+s ≤ (4*n-2)*e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr)]

theorem missing (n r s t v e : ℝ) (hr : r ≤ 2*e-v)
    (hv : 0 ≤ v)
    (ht : t ≤ (2*n-1)*e) (hs : s ≤ 2*t+2*e-r-v) :
    r+s ≤ 4*n*e ∧ r ≤ 2*e := by constructor <;> linarith

theorem incomplete (n a b : ℝ) (hn : 1 ≤ n) :
    (a+b)^2 ≤ (2*n-1)*(a^2/(2*(n-1))+b^2) ∨ n=1 := by
  rcases eq_or_lt_of_le hn with h|h
  · exact Or.inr h.symm
  left
  have h1 : 0 < 2*(n-1) := by linarith
  field_simp
  nlinarith [sq_nonneg (a-2*(n-1)*b)]

theorem skew (b c t : ℝ) :
    (b+c)^2+(b-c)^2+2*t=2*(b^2+c^2+t) := by ring

theorem pair (n p q r t h e k : ℝ) (hn : 0 ≤ n)
    (h0 : p + q ≥ k+n*(2*h-r-t)) (ht : r+t ≤ (4*n^2-2)*e) :
    p + q ≥ k+n*(2*h-(4*n^2-2)*e) := by
  nlinarith [mul_nonneg hn (sub_nonneg.mpr ht)]

#print axioms short
#print axioms missing
#print axioms incomplete
#print axioms skew
#print axioms pair
end DualReadout
