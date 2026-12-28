import Mathlib

namespace YangMillsSlabCurvature
open Finset
noncomputable section
variable {A : Type*} [NormedRing A]

/-- The bounds needed when multiplying three or four moving matrix
factors in a genuine plaquette; products need not commute. -/
structure Step (ap a am : A) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  center : ‖a‖ ≤ 1
  plus : ‖ap‖ ≤ 1
  minus : ‖am‖ ≤ 1
  up : ‖ap-a‖ ≤ d
  down : ‖am-a‖ ≤ d
  second : ‖(ap-a)+(am-a)‖ ≤ d^2

private theorem first {p q a b : A} {d e : ℝ}
    (ha : ‖a‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hp : ‖p-a‖ ≤ d) (hb : ‖q-b‖ ≤ e) :
    ‖p*q-a*b‖ ≤ d+e := by
  rw [show p*q-a*b = (p-a)*q + a*(q-b) by noncomm_ring]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hp))
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)))

theorem multiply {p a m q b n : A} {d e : ℝ} (u : Step p a m d) (v : Step q b n e) :
    Step (p*q) (a*b) (m*n) (d+e) := by
  have norm1 (s t : A) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖s*t‖ ≤ 1 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans hs)
  refine ⟨add_nonneg u.nonneg v.nonneg,norm1 _ _ u.center v.center,
    norm1 _ _ u.plus v.plus,norm1 _ _ u.minus v.minus,
    first u.center v.plus u.up v.up,first u.center v.minus u.down v.down,?_⟩
  rw [show (p*q-a*b)+(m*n-a*b) =
      (((p-a)+(m-a))*b+a*((q-b)+(n-b)))+((p-a)*(q-b)+(m-a)*(n-b)) by noncomm_ring]
  have h₁ := (norm_mul_le ((p-a)+(m-a)) b).trans
    ((mul_le_of_le_one_right (norm_nonneg _) v.center).trans u.second)
  have h₂ := (norm_mul_le a ((q-b)+(n-b))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) u.center).trans v.second)
  have h₃ := (norm_mul_le (p-a) (q-b)).trans (mul_le_mul u.up v.up (norm_nonneg _) u.nonneg)
  have h₄ := (norm_mul_le (m-a) (n-b)).trans (mul_le_mul u.down v.down (norm_nonneg _) u.nonneg)
  exact (norm_add_le ..).trans <| (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂))
    ((norm_add_le ..).trans (add_le_add h₃ h₄))).trans_eq (by ring)

theorem four_square (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

/-- A moving spatial edge occurs in four spatial plaquettes and two
temporal ones. In a temporal plaquette only one spatial slice moves. -/
theorem slice_constant {q space past future : ℝ} (hs : space ≤ 4*(4*q))
    (hp : past ≤ q) (hf : future ≤ q) : space+past+future ≤ 18*q := by linarith
end
end YangMillsSlabCurvature
