import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Bound04
set_option maxHeartbeats 400000

theorem gram_rank (q c r : ℝ) (hq : 0 < q) (hc : c*(q+1)=1)
    (h : (q^2)^2 ≤ r * (4*q^3*c)) : q*(q+1) ≤ 4*r := by
  have hq1 : 0 < q+1 := by linarith
  have hh := mul_le_mul_of_nonneg_right h hq1.le
  have eq : r*(4*q^3*c)*(q+1) = 4*r*q^3 := by
    calc
      _ = 4*r*q^3*(c*(q+1)) := by ring
      _ = _ := by rw [hc,mul_one]
  rw [eq] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  linarith

theorem rank_squeeze (q u v : ℝ) (hu : q*(q+1) ≤ 4*u)
    (hv : q*(q+1) ≤ 4*v) (hs : u+v ≤ q*(q+1)/2) :
    4*u=q*(q+1) ∧ 4*v=q*(q+1) := by
  constructor <;> linarith

theorem no_even_cyclic (q h n : ℕ) (hp : 0 < h)
    (hq : q=2*h) (hd : h ∣ n) (hc : 4*n=q*(q+1)) : False := by
  obtain ⟨k,hk⟩ := hd
  have h : h*(4*k)=h*(2*(2*h+1)) := by
    calc
      _ = 4*n := by rw [hk]; ring
      _ = _ := by rw [hc,hq]; ring
  have := Nat.eq_of_mul_eq_mul_left hp h
  omega

theorem cover_no_primary (p e m b t : ℕ) (hp : 1<p) (he : 0<e)
    (hb : 2*b=p^e*m) (ht : b=(p^e)^2*t) (hm : ¬p ∣ m) : False := by
  have heq : p^e*m=p^e*(p^e*(2*t)) := by rw [←hb, ht]; ring
  have hz : 0<p^e := pow_pos (by omega) e
  have hh := Nat.eq_of_mul_eq_mul_left hz heq
  apply hm
  rw [hh]
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e≠0)) _

theorem odd_nonzero (q a k : ℤ) (h : q=2*k+1) :
    q*(q-2*a) ≠ 0 := mul_ne_zero (by omega) (by omega)

theorem imaginary_square {α : Type*} (neg : α → α) (g : α → α)
    (v : α) (hc : g (neg v)=neg (g v)) (hn : neg (neg v)=v)
    (hm : g v=v ∨ g v=neg v) (hs : g (g v)=neg v) : v=neg v := by
  rcases hm with h|h
  · rw [h, h] at hs
    exact hs
  · rw [h, hc, h, hn] at hs
    exact hs
end Bound04

#print axioms Bound04.gram_rank
#print axioms Bound04.rank_squeeze
#print axioms Bound04.no_even_cyclic
#print axioms Bound04.cover_no_primary
#print axioms Bound04.odd_nonzero
#print axioms Bound04.imaginary_square
