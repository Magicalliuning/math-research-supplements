import CapBalls
import ShortCheck

/-! Rational supporting balls for four steps from a marked position.
The denominator tests are part of the integer certificate. -/
open V13.Shell V13.ShortFan V13.FanCover
namespace V13.Arc

theorem fourBall {t : ℝ} (h : 2 < 4*t) (a : 0 < 16*t^2-12*t+1) :
    encloses 4 (t^2/(16*t^2-12*t+1)) (t^5*(8*t-4)^2/(16*t^2-12*t+1)^2) := by
  have v : 0 < 8*t-4 := by linarith
  have q : 0 < t := by linarith
  have p : 0 < 4*t-1 := by linarith
  intro K g X Y path
  refine iterateBall (t:=2*t^3*(4*t-1)/(8*t-4)) (threeBall h) (by positivity) ?_ ?_ ?_ path
  · rw [div_pow,div_lt_div_iff₀ (pow_pos v 2) v]
    linarith only [mul_pos (mul_pos (mul_pos (pow_pos q 2) p) v) a]
  · rw [← mul_div_assoc,div_eq_iff a.ne']
    field_simp
    ring
  rw [div_pow,div_pow,← sub_div,← mul_div_assoc,div_eq_iff (pow_ne_zero _ a.ne')]
  field_simp
  ring

theorem capFour {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (lt : 2*q^2 < 4*p^2) (a : 0 < 16*p^4-12*p^2*q^2+q^4) :
    Cap 4 (p^4*q^3) (p^5*(8*p^2-4*q^2)) ((16*p^4-12*p^2*q^2+q^4)*q^3) := by
  have h : 2 < 4*(p^2/q^2) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)];exact lt
  have v : 0 < 8*p^2-4*q^2 := by linarith only [lt]
  have w : 16*(p^2/q^2)^2-12*(p^2/q^2)+1=(16*p^4-12*p^2*q^2+q^4)/q^4 := by
    field_simp
  have den : 0 < 16*(p^2/q^2)^2-12*(p^2/q^2)+1 := by rw [w];positivity
  refine scaleBall (fourBall h den) (by positivity) (by positivity) ?_ ?_
  · rw [← mul_div_assoc,div_eq_iff den.ne',w]
    field_simp
  rw [← mul_div_assoc,div_eq_iff (pow_ne_zero _ den.ne'),w]
  field_simp

def test4 (l : Plane) (x y : ℤ) (r : RatPair) :=
  let p := r.1
  let q := r.2
  decide (0 < p ∧ 0 < q ∧ 2*q^2 < 4*p^2 ∧ 0 < 16*p^4-12*p^2*q^2+q^4) &&
    band l x y (p^4*q^3) (p^5*(8*p^2-4*q^2)) ((16*p^4-12*p^2*q^2+q^4)*q^3)

def terminalTest (l : Plane) (x y : ℤ) (r : RatPair) (k : ℕ) :=
  if k=3 then testM l x y r else decide (k=4) && test4 l x y r

theorem terminalValid (F : Axes) {l : Plane} {i j : ℤ} {t : RatPair} {k : ℕ}
    (h : terminalTest l i j t k = true) : safe F k l i j := by
  by_cases e : k = 3
  · subst k
    exact ofMark (t:=t) F h
  rw [terminalTest,if_neg e,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨rfl,h⟩ := h
  rcases t with ⟨p,q⟩
  simp only [test4,Bool.and_eq_true,decide_eq_true_eq] at h
  have cap := capFour (p:=(p:ℝ)) (q:=(q:ℝ)) (by exact_mod_cast h.1.1)
    (by exact_mod_cast h.1.2.1) (by exact_mod_cast h.1.2.2.1) (by exact_mod_cast h.1.2.2.2)
  exact ofBand F (n:=4) (u:=p^4*q^3) (v:=p^5*(8*p^2-4*q^2))
    (w:=(16*p^4-12*p^2*q^2+q^4)*q^3) (by push_cast;exact cap) h.2

end V13.Arc
#print axioms V13.Arc.fourBall
#print axioms V13.Arc.capFour
#print axioms V13.Arc.terminalValid
