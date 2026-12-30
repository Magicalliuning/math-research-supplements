import Mathlib

namespace ReadoutRemainder

theorem square (s d t a y : ℝ) (hs : d < s) :
    (s-d)/2*y^2 - (2*t+d*a)*y =
    (s-d)/2*(y - (2*t+d*a)/(s-d))^2 - 2/(s-d)*(t+d*a/2)^2 := by
  have h := sub_pos.mpr hs
  field_simp
  ring

theorem paired (x z w : ℝ) :
    (x-z)^2+(x-w)^2 = 2*(x-(z+w)/2)^2 + (z-w)^2/2 := by ring

theorem weight (s d : ℝ) (hs : 519704/100000 ≤ s)
    (hd : 0 < d) (hD : d ≤ 19062/10000) :
    72/1000 < (s-d)/2-3/(2*s)-(1+d)^2/(2*(s-d)) ∧
    2213/1000 < s/2-2/s ∧ 2*d/(s*(s-d)) < 224/1000 ∧
    3*((2*d/(s-d))+(2*d/(s*(s-d))))^2 < 4*(120/100)^2 := by
  have hp : 0 < s := by linarith
  have hq : 329084/100000 ≤ s-d := by linarith
  have hq' : 0 < s-d := by linarith
  have hprod := mul_le_mul hs hq (by norm_num) hp.le
  have hsq : (1+d)^2 ≤ (1+(19062:ℝ)/10000)^2 := by gcongr
  have h1 : 3/(2*s)<289/1000 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h2 : (1+d)^2/(2*(s-d))<1284/1000 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h3 : 2/s <385/1000 := by rw [div_lt_iff₀ hp]; linarith
  have h4 : 2*d/(s-d)<116/100 := by rw [div_lt_iff₀ hq']; linarith
  have h5 : 2*d/(s*(s-d)) <224/1000 := by rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨by linarith, by linarith, h5, ?_⟩
  have h6 : 0 < 2*d/(s-d)+2*d/(s*(s-d)) := by positivity
  have h7 : 2*d/(s-d)+2*d/(s*(s-d)) < 1384/1000 := by linarith
  nlinarith [mul_pos (sub_pos.mpr h7) h6]

theorem window (a b : ℝ)
    (h : a^2 ≥ 249*b^2 ∨ 39*b^2 ≥ 11*a^2) :
    3/1000*(a^2+b^2) ≤ 72/1000*a^2+204/100*b^2-120/100*a*b := by
  rcases h with h|h
  · nlinarith [sq_nonneg (19*a-300*b)]
  · nlinarith [sq_nonneg (8*a-15*b)]

#print axioms square
#print axioms paired
#print axioms weight
#print axioms window
end ReadoutRemainder
