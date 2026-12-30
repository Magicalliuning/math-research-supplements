import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Cubic04
set_option maxHeartbeats 650000

def gap (p D : ℝ) :=
  (6*p^2-9)*p^2*(p-1)^3+(p^2-2)*p^4*D-4*(p^2+1)*(p-1)^3*(2*p-1)^2

theorem two_end (p : ℝ) (hp : 5 ≤ p) : 0 < gap p (2*p^2-2*p-2) := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hp
  unfold gap
  ring_nf
  positivity

theorem four_end (p : ℝ) (hp : 5 ≤ p) : 0 < gap p (14*p-4) := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hp
  unfold gap
  ring_nf
  positivity

theorem span_bound (p S M C : ℝ) (hp : 5 ≤ p)
    (hS : 2*p-1+4*(M-2) ≤ S)
    (hC : 2*C ≤ M*(p^2+1)) :
    4*p^2-18*p+M*(8*p-p^2-1) ≤ 2*p*S-2*C := by
  nlinarith

theorem interpolation (p M D : ℝ) (hM : 2 ≤ M) (hu : M ≤ 4)
    (hd : 4*p^2-18*p+M*(8*p-p^2-1) ≤ D) :
    min (2*p^2-2*p-2) (14*p-4) ≤ D := by
  by_cases h : 0 ≤ 8*p-p^2-1
  · exact le_trans (min_le_left _ _) (by nlinarith [mul_nonneg (sub_nonneg.mpr hM) h])
  · exact le_trans (min_le_right _ _)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr (le_of_not_ge h))])

theorem opposed (p U W J : ℝ) (hp : 5 ≤ p)
    (hW : W*(2*p-1)^2=p^2*(p-1)^3)
    (hU : min (2*p^2-2*p-2) (14*p-4) ≤ U)
    (hJ : p^4*U ≤ 4*(2*p-1)^2*J) :
    4*(p^2+1)*(p-1)^3+3*W+4*J < (p^2-1)*(6*W+4*J) := by
  have h: 0 < gap p U := by
    rcases le_total (2*p^2-2*p-2) (14*p-4) with h|h
    · rw [min_eq_left h] at hU
      have hx := two_end p hp
      unfold gap at *
      linarith [mul_le_mul_of_nonneg_left hU
        (show 0 ≤ (p^2-2)*p^4 from mul_nonneg (by nlinarith) (by positivity))]
    · rw [min_eq_right h] at hU
      have hx := four_end p hp
      unfold gap at *
      linarith [mul_le_mul_of_nonneg_left hU
        (show 0 ≤ (p^2-2)*p^4 from mul_nonneg (by nlinarith) (by positivity))]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (2*p-1))
  unfold gap at h
  linarith [congrArg (fun u : ℝ => (6*p^2-9)*u) hW,
    mul_le_mul_of_nonneg_left hJ (show 0 ≤ p^2-2 by nlinarith)]

theorem no_repair (q A C k : ℝ) (hq : 1 < q) (hc : 0 ≤ C)
    (h : C < (q-1)*A) (hup : k*(q-1) ≤ 1) (hlo : A ≤ k*C) : False := by
  linarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hq.le),
    mul_le_mul_of_nonneg_right hup hc]

end Cubic04
#print axioms Cubic04.two_end
#print axioms Cubic04.four_end
#print axioms Cubic04.span_bound
#print axioms Cubic04.interpolation
#print axioms Cubic04.opposed
#print axioms Cubic04.no_repair
