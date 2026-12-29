import TopPencil

/-! A polynomial upper bound on a third moment for a nine-entry
spectrum. The top entry is kept separate. The eight other terms use a
quadratic majorant tight at b and at the double root −c. -/
noncomputable section
namespace Qutrit.Cubic
open Finset

def residual : Finset (Fin 9) := univ.erase 8

theorem sum_rest (f : Spec) : ∑ i ∈ residual, f i = (∑ i, f i) - f 8 := by
  rw [residual,eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (mem_univ _)]

def envelope (P u b c : ℝ) : ℝ :=
  u^3 + (b-2*c)*(P-u^2) + (2*b*c-c^2)*(1-u) + 8*b*c^2

theorem upper_cube {z : Spec} (ho : Monotone z) :
    cubeSum z ≤ z 8 * squareSum z := by
  rw [cubeSum,squareSum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [show z i ^ 3 = z i * z i ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (ho (Fin.le_last i)) (sq_nonneg _)

theorem moment_envelope {z : Spec} (ht : total z = 1) {b c : ℝ}
    (hb : 0 ≤ b) (hr : squareSum z - z 8 ^ 2 ≤ b^2) :
    cubeSum z ≤ envelope (squareSum z) (z 8) b c := by
  have h (i : Fin 9) (hi : i ∈ residual) :
      z i ^ 3 ≤ (b-2*c)*z i^2 + (2*b*c-c^2)*z i + b*c^2 := by
    have hs := single_le_sum (f:=fun j => z j ^ 2) (fun _ _ => sq_nonneg _) hi
    rw [sum_rest] at hs
    have hi' : z i ≤ b := by
      have hq : z i^2 ≤ b^2 := hs.trans hr
      nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr hi') (sq_nonneg (z i + c))]
  have hc : residual.card = 8 := by decide
  have hh := sum_le_sum h
  rw [sum_rest,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_rest,sum_rest,sum_const,hc,nsmul_eq_mul] at hh
  change (∑ i, z i) = 1 at ht
  rw [ht] at hh
  unfold cubeSum envelope squareSum
  push_cast at hh
  linarith only [hh]

theorem envelope_le (P : ℝ) {t u b c : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hb : 0 ≤ b) (hu : 2*b ≤ u) (hc : 0 ≤ c) :
    envelope P t b c ≤ envelope P u b c := by
  have hp : 0 ≤ u^2+u*t+t^2-(b-2*c)*(u+t)-(2*b*c-c^2) := by
    have h : 0 ≤ u := ht.trans htu
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) h,mul_nonneg (sub_nonneg.mpr hu) ht,
      mul_nonneg (sub_nonneg.mpr hu) hc,mul_nonneg hb hc,mul_nonneg ht hc,
      mul_nonneg hb h,mul_nonneg hb ht]
  unfold envelope
  linarith only [mul_nonneg (sub_nonneg.mpr htu) hp]

theorem cover {z : Spec} (ht : total z = 1) {P l u b c : ℝ} (hp : squareSum z = P)
    (hl : 0 ≤ l) (hlt : l ≤ z 8) (htu : z 8 ≤ u)
    (hb : 0 ≤ b) (hu : 2*b ≤ u) (hc : 0 ≤ c) (hs : P - l^2 ≤ b^2) :
    cubeSum z ≤ envelope P u b c := by
  have hr : squareSum z - z 8 ^ 2 ≤ b^2 := by
    rw [hp]; exact (sub_le_sub_left (pow_le_pow_left₀ hl hlt 2) _).trans hs
  have h := moment_envelope (c:=c) ht hb hr
  rw [hp] at h
  exact h.trans (envelope_le P (hl.trans hlt) htu hb hu hc)

#print axioms moment_envelope
#print axioms cover
end Qutrit.Cubic
