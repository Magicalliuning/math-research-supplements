import Mathlib

namespace Plane04
open Finset

theorem origin_row (t u b c : ℝ) :
    ((2*5*(t+u)+2*((t+u)*(t-u)+b*c)+(t-u)^2-c^2) -
      (2*5*(t-u)+2*((t+u)*(t-u)-b*c)+(t+u)^2-b^2))/2 =
      10*u - 2*t*u + 2*b*c + (b^2-c^2)/2 := by ring

theorem cross_terms (t u v w : ℝ) :
    2*((t+u)*(v+w) - (t-u)*(v-w)) = 4*(t*w+u*v) := by ring

theorem corrected (k m t u s b c B : ℝ)
    (hm : m = 5+10*t-125/2*s)
    (he : 2*(k-(m-6*t)*u+B) = 4*(10*u-2*t*u+2*b*c+(b^2-c^2)/2)) :
    k-25*u = b^2-c^2+4*b*c-125/2*s*u-B := by
  rw [hm] at he
  linarith

theorem conditional_zero (m h t : ℝ)
    (he : m-2*t*(5+10*t)+6*t^2+h=(5+4*t)^2) :
    m+h=25+50*t+30*t^2 := by linarith

theorem diagonal_energy (m t : Fin 6 → ℝ) (hm : ∀ i, m i = ∑ j, t j) :
    ∑ i, (m i - t i)^2 = 4*(∑ j, t j)^2 + ∑ i, t i^2 := by
  simp only [hm, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

noncomputable def testF (m T U C cost D2 D3 D4 : ℝ) : ℝ :=
  let D0 := 6*m^2-25-25/3*m-5*T+5*U
  let D1 := m^3-(25*m+50*T+30*C-25*U)/6
  cost - 47/200 + 56/25*(m-15/13) + 69/100*(T+U-75/13)
    - 467/2500*D0 + 449/5000*D1 - 417/500*D2 + 181/500*D3 - 237/1250*D4

theorem negative_test :
    testF 0 4 2 0 0 (2*(0-(5-10)/6)) (2*(0-(25-50+30)/6)) (2*(6-(25+10)/6)) < -2/5 := by
  norm_num [testF]

#print axioms origin_row
#print axioms cross_terms
#print axioms corrected
#print axioms conditional_zero
#print axioms diagonal_energy
#print axioms negative_test
end Plane04
