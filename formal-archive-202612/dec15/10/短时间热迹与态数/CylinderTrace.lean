import Mathlib

/- Local algebraic checks. The determinants, conditioning, and limits
are proved in the mathematical note, not by these finite identities. -/
namespace CylinderTrace
open Finset

theorem oscillator (b c : ℝ) (hb : 0 < b) :
    (b + b⁻¹ - 2) + (2 - 2*c) = b * (1 - 2*c*b⁻¹ + (b⁻¹)^2) := by
  field_simp
  ring

theorem twist_floor (r c : ℝ) (hr : 0 ≤ r) (hc : c ≤ 1) :
    (1-r)^2 ≤ 1-2*c*r+r^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hc hr]

theorem tree_cancel (a b j : ℝ) (hj : 0 < j) :
    (a / j) * (j * b) = a*b := by
  field_simp

theorem root_cost (s z p q e : ℝ)
    (hs : 4 ≤ s) (he : 0 ≤ e)
    (hz : s * (p-e) ≤ z) (hZ : z ≤ s * (p+e))
    (hlo : z ≤ (s-2)*q) (hhi : s*q ≤ z) :
    p - 2*e - 4*|p|/s ≤ q ∧ q ≤ p + e := by
  have h : 0 < s := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < s-2 by linarith)
    calc
      _ ≤ s * (p-e) := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs p) h.le,
          mul_le_mul_of_nonneg_right hs (abs_nonneg p),
          mul_nonneg (show 0 ≤ s-4 by linarith) (mul_nonneg h.le he)]
      _ ≤ _ := hz.trans hlo
  · exact le_of_mul_le_mul_left (hhi.trans hZ) h

theorem energy_count {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, c ≤ w i) :
    (s.card:ℝ) * c ≤ ∑ i ∈ s, w i := by
  simpa using (sum_le_sum h)

theorem optimum (c t x : ℝ) (hc : 0 ≤ c) (hx : 0 < x) (ht : 0 < t) :
    4*c/t^3 ≤ c/x^3 + x*(3*c/t^4) := by
  field_simp
  have h := mul_nonneg hc (mul_nonneg (sq_nonneg (t-x))
    (show 0 ≤ t^2 + 2*t*x + 3*x^2 by positivity))
  nlinarith

end CylinderTrace
#print axioms CylinderTrace.oscillator
#print axioms CylinderTrace.twist_floor
#print axioms CylinderTrace.tree_cancel
#print axioms CylinderTrace.root_cost
#print axioms CylinderTrace.energy_count
#print axioms CylinderTrace.optimum
