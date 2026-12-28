import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CAPower

theorem localMinimum (a b : ℚ) : min a b = a+b-max a b := by
  rcases le_total a b with e | e
  · rw [min_eq_left e,max_eq_right e]; ring
  · rw [min_eq_right e,max_eq_left e]; ring

theorem cut (N h a b H : ℚ) (p : 0 ≤ H + N*(a+b-h)) :
    N*(h-a-b) ≤ H := by linarith

theorem fraction (N s L h gap C : ℚ) (hn : 0 ≤ N) (hl : 0≤L)
    (hc : N*gap ≤ (s-1)*h+C) (hg : h≤L*gap) :
    (N-L*(s-1))*h ≤ L*C := by
  linarith [mul_le_mul_of_nonneg_left hg hn,mul_le_mul_of_nonneg_left hc hl]

theorem exponentGap (a b c d h : ℚ) :
    (d-a)*h-(b-a)*h-(d-c)*h = (c-b)*h := by ring

theorem separate (a b : ℚ) (h : a+b=0) (ha : a=0) : b=0 := by linarith

theorem heightStep (N n s L h C : ℚ) (hh : 0≤h) (hn : N=n-s)
    (hb : 2*(s+L*(s-1))≤n) (hc : (N-L*(s-1))*h ≤ L*C) :
    n*h ≤ 2*L*C := by
  rw [hn] at hc
  linarith [mul_le_mul_of_nonneg_right hb hh]

theorem residual (N k b h H u : ℚ) (hb : 1≤b) (hh : 0≤H)
    (h1 : N*h<N*u) (h2 : N*u≤(k-b)*H) :
    N*h<(k-1)*H := by
  linarith [mul_le_mul_of_nonneg_right hb hh]

theorem allFour (t : ℤ) (ht : 0<t) (a b c d : ℤ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (h : -a-b*t+c*(1+t)=0) (g : -a-2*b*t+d*(1+2*t)=0) :
    a=b ∧ b=c ∧ c=d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> simp_all <;> omega

#print axioms localMinimum
#print axioms cut
#print axioms fraction
#print axioms exponentGap
#print axioms separate
#print axioms heightStep
#print axioms residual
#print axioms allFour
end CAPower
