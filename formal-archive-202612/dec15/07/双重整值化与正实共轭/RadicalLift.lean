import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace RadicalLift

theorem separation (x y t r : ℝ) :
    (x-r)^2+y^2-(t-r)^2=x^2+y^2-t^2+2*r*(t-x) := by ring

theorem increasing (x y t l r : ℝ) (hx : x<t) (hl : l<r)
    (h : (t-l)^2 ≤ (x-l)^2+y^2) : (t-r)^2 < (x-r)^2+y^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hl)]

theorem lattice (x y : ℤ) (h : |x-y| < 1) : x=y := by
  rw [abs_lt] at h
  omega

theorem nontrivial (a b p : ℕ) (ha : a<p) (hb : b<p)
    (u : a≠0 ∨ b≠0) (k : p ∣ (a+b)) : a+b=p := by
  obtain ⟨t,ht⟩ := k
  rcases lt_trichotomy t 1 with hl|he|hg
  · have : t = 0 := by omega
    rw [this,mul_zero] at ht
    omega
  · rw [ht,he,mul_one]
  · have hx := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
    omega

theorem largestRoot (D E G H M : ℝ) (he : 0 < E)
    (ht : G*M < H*D) : E*G*M < D*E*H := by
  nlinarith [mul_lt_mul_of_pos_left ht he]

theorem twoScales (f h n K : ℝ) (hn : 0<n)
    (hl : f*(4*n/5) ≤ K*(h-f)*n) : 4*h ≤ (4+5*K)*(h-f) := by
  apply le_of_mul_le_mul_right _ hn
  linarith

variable {K : Type*} [Field K]

theorem first (u D E G H : K) (hd : D ≠ 0) (he : E ≠ 0) :
    (D*E*u-D*E*G)/(D*E*u-D*E*H)=(u-G)/(u-H) := by
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ (mul_ne_zero hd he)]

theorem second (u v D E G M : K) (he : E ≠ 0) (hg : G ≠ 0)
    (h : u*D=v*G) :
    (D*E*u-E*G)/(D*E*u-E*G*M)=(v-1)/(v-M) := by
  rw [show D*E*u=E*G*v by linear_combination E*h, ← mul_sub,
      show E*G*v-E*G=E*G*(v-1) by ring, mul_div_mul_left _ _ (mul_ne_zero he hg)]

theorem third (u w D E H : K) (hd : D ≠ 0) (hh : H ≠ 0)
    (h : u*E=w*H) :
    (D*E*u)/(D*E*u-D*H)=w/(w-1) := by
  rw [show D*E*u=D*H*w by linear_combination D*h,
      show D*H*w-D*H=D*H*(w-1) by ring, mul_div_mul_left _ _ (mul_ne_zero hd hh)]

theorem quotient (X H D : K) :
    ((X-D)/(X-D*H))/(X/(X-H))=(X-D)*(X-H)/(X*(X-D*H)) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem denominator (A B : K) (p : ℕ) (hp : 1 ≤ p) :
    A*B^(p-1)*B=A*B^p := by
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hp]

theorem mixed (R S : K) (a b d p l r : ℕ) (Q : K)
    (u : R^a*S^b=Q^p) (e : a*d=1+p*l) (v : b*d=r) :
    R*S^r*(R^l)^p=(Q^d)^p := by
  rw [←pow_mul Q, Nat.mul_comm d p, pow_mul, ← u, mul_pow, ←pow_mul R a d, ←pow_mul S b d, e, v,
      pow_add,pow_one,←pow_mul R,Nat.mul_comm l p]
  ring

end RadicalLift
#print axioms RadicalLift.separation
#print axioms RadicalLift.increasing
#print axioms RadicalLift.lattice
#print axioms RadicalLift.nontrivial
#print axioms RadicalLift.largestRoot
#print axioms RadicalLift.twoScales
#print axioms RadicalLift.first
#print axioms RadicalLift.second
#print axioms RadicalLift.third
#print axioms RadicalLift.quotient
#print axioms RadicalLift.denominator
#print axioms RadicalLift.mixed
