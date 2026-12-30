import Mathlib
namespace PrivateAudit
def massIndex (d l n r : ℚ) : ℚ :=
  let e := d / 10^23
  let j := (r + e) / (1 + e) * ((l - n) / (l + n))
  (e + r * j) / (1 + r)

theorem endpoint : ¬ (∀ d l n r : ℚ, 0 < d → 0 < n → n < l → 0 ≤ r → r ≤ 1 →
    0 < massIndex d l n r ∧ massIndex d l n r < 1) := by
  intro h
  have a := (h (10^23) 165 7 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2
  norm_num [massIndex] at a

theorem mixed : (0 : ℚ) > 2 * (1 * (-1) * (1/4)) := by norm_num
theorem square (x : ℝ) :
    ((1+x)/2)^2 - (1+x^2)/2 = -(1-x)^2 / 4 := by ring
end PrivateAudit
#print axioms PrivateAudit.endpoint
#print axioms PrivateAudit.mixed
#print axioms PrivateAudit.square
