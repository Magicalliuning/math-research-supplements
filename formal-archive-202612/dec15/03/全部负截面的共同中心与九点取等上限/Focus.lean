import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Focus
def F (a z : ℝ) : ℝ := (3*z-a)*(z+a)^3
variable (t z b u q a c d : ℝ)

theorem moment :
    t^2*(6*z^2+8*z^3+3*z^4-1+t^2*u^2) -
      u^2*(6*t^2*z^2+8*t*z^3+3*z^4) = t^2*F 1 z-u^2*F t z := by
  unfold F
  ring

theorem peak :
    (1+z)*(t+z)-(3*z-1)*(3*z-t) = 4*z*(1+t-2*z) := by ring

theorem cutoff :
    (3*z-1)*(1+z)-(3*z-t)*(t+z) = (1-t)*(2*z-1-t) := by ring

theorem projected (ht : 0 < t) (ht' : t < 1) (hz : 0 < z) :
    t*(1+z)/(t+z) < 1 := by
  apply (div_lt_iff₀ (by linarith : 0 < t+z)).mpr
  nlinarith

theorem clamp (ht : 0 < t) :
    t*(1+(1+t)/2)/(t+(1+t)/2) = t*(3+t)/(1+3*t) := by
  have h1 : 0 < t+(1+t)/2 := by linarith
  have h2 : 0 < 1+3*t := by linarith
  field_simp
  ring

theorem critical :
    (3*b^2+4*b)^2 - 3*F 1 b = 3-2*b^2 := by unfold F; ring

theorem origin (hb : 0 < b) (h : b ≤ 1/2) :
    3*F 1 b < (3*b^2+4*b)^2 := by
  nlinarith [critical b]

theorem radial (ht : 0 < q) (hq : q < 1) (hc : 0 ≤ c)
    (ha : a*(1-q)=1) (hm : a-c*u ≤ 1) (hM : 0 ≤ a-c) :
    q ≤ u := by
  have ha' : 0 < a := pos_of_mul_pos_left (show 0 < a*(1-q) by linarith)
    (by linarith)
  have hu : 0 < u := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc he]
  apply le_of_mul_le_mul_left _ ha'
  nlinarith [mul_nonneg hM hu.le]

theorem short (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) :
    1-u^2 < 1-t^2*u^2 := by
  have h : t^2 < 1 := by nlinarith
  linarith [mul_lt_mul_of_pos_right h (pow_pos hu 2)]

theorem price (hd : 0 < d) (hq' : q < 1)
    (h : a*(1-q) ≤ d*q) :
    1+a/d ≤ 1/(1-q) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith

theorem passage (hq : 0 < q) (h : a*(1-q)=d*q) :
    ((1-q)*a+q*c < 0 ↔ d+c < 0) := by
  rw [mul_comm (1-q), h, mul_comm d q, ← mul_add]
  constructor
  · intro hneg
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg hq.le hh)) hneg
  · exact fun hh => mul_neg_of_pos_of_neg hq hh

theorem tight (hq : 0 < q) (hu : q ≤ u) (hz : 0 < F t z)
    (h : t^2*F 1 z ≤ q^2*F t z) (hh : 0 ≤ t^2*F 1 z-u^2*F t z) :
    u=q ∧ t^2*F 1 z=q^2*F t z := by
  have he : u=q := by
    by_contra hne
    have he' : q < u := lt_of_le_of_ne hu (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right (show q^2 < u^2 by nlinarith) hz]
  subst u
  exact ⟨rfl, by linarith⟩

theorem nonflat (ht : 0 < t) (hb : 0 < b)
    (h : q < t*(1+b)/(t+b)) :
    q*(t+b)/(t*(1+b)) < 1 := by
  apply (div_lt_iff₀ (mul_pos ht (show 0 < 1+b by linarith))).mpr
  linarith [(lt_div_iff₀ (show 0 < t+b by linarith)).mp h]

theorem opposite (hv : 1-u+u*c ≤ 1-q) (hw : 1-u-u*c ≤ 1-q) : q ≤ u := by
  linarith

theorem clippedPeak :
    min (4/5:ℝ) ((1+1/2)/2) = 3/4 ∧ (3/4:ℝ) < 4/5 ∧
    F 1 (4/5) * F (1/2) (3/4) < F 1 (3/4) * F (1/2) (4/5) := by
  norm_num [F, min_def]

#print axioms clippedPeak
#print axioms moment
#print axioms peak
#print axioms cutoff
#print axioms projected
#print axioms clamp
#print axioms critical
#print axioms origin
#print axioms radial
#print axioms short
#print axioms price
#print axioms passage
#print axioms tight
#print axioms nonflat
#print axioms opposite
end Focus
