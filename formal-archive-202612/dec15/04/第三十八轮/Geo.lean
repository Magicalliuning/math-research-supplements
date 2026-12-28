import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
namespace Geo38

theorem alternating_pull {k : Type} [CommRing k] (ab hb ak hk f : k) :
    (ab+hb+ak+hk)*f-(ab+ak)*f-(ab+hb)*f+ab*f=hk*f := by ring

theorem loss (s r q : ℕ) (hr : r ≤ q) (h : 2*s*r ≤ 2*(q-r)) :
    (s+1)*r ≤ q := by
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_assoc] at h
  omega

theorem isotropic (s r : ℕ) (hr : 15 ≤ r) (h : (s+1)*r ≤ 25) : s=0 := by
  by_contra! hs
  have : 2*15 ≤ 25 := le_trans (Nat.mul_le_mul (by omega : 2 ≤ s+1) hr) h
  omega

theorem counts (v b n₀ n₁ n₂ : ℤ) (hb : 0≤b) (hb' : b≤31)
    (hn : n₁≥0) (h : n₀+n₁+n₂=31) (ht : n₁+2*n₂=5*v)
    (hl : 5*(31-b)+10*b=6*(5*v))
    (hs : 5*(n₁+4*n₂)+(5*v)^2=25*(31-b)+100*b) :
    (v=6 ∧ b=5 ∧ n₀=11 ∧ n₁=10 ∧ n₂=10) ∨
    (v=10 ∧ b=29 ∧ n₀=1 ∧ n₁=10 ∧ n₂=20) := by
  have lo : 6≤v := by omega
  have hi : v≤10 := by omega
  interval_cases v <;> norm_num at hs <;> omega

theorem through (v m j : ℤ) (h : 5*(6-j)+10*j=5*v+5*m) : j=v+m-6 := by omega

theorem same_sign (a b c d e : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) (he : e=1 ∨ e= -1)
    (h : (a+b+c+d+e)%5=0) : a=b ∧ b=c ∧ c=d ∧ d=e := by omega

theorem tangent (a b : ℤ) (ha : a=1 ∨ a= -1)
    (h : (a*(0^4+1^4+2^4+3^4+4^4)+4*b*(0^2+1^2+2^2+3^2+4^2))%5=0) :
    False := by norm_num at h; omega

theorem row_profile (a b c d e : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0≤d) (he : 0≤e) (h : a+b+c+d+e ≤ 10)
    (m0 : a%5=0) (m1 : b%5=1) (m2 : c%5=2) (m3 : d%5=3) (m4 : e%5=4) :
    a=0 ∧ b=1 ∧ c=2 ∧ d=3 ∧ e=4 := by omega

theorem pairs {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (a b c d : k) (hx : a+b=c+d) (hxy : 2*(a+b)=3*(c+d))
    (hxx : a^2+b^2=c^2+d^2) : b= -a ∧ d= -c ∧ (a=c ∨ a= -c) := by
  have hc : c+d=0 := by linear_combination 2*hx - hxy
  have ha : a+b=0 := hx.trans hc
  have hb : b= -a := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ha)
  have hd : d= -c := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hc)
  rw [hb,hd] at hxx
  have heq : 2*((a-c)*(a+c))=0 := by linear_combination hxx
  have hp := (mul_eq_zero.mp heq).resolve_left h2
  exact ⟨hb, hd, (mul_eq_zero.mp hp).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left⟩

#print axioms alternating_pull
#print axioms loss
#print axioms isotropic
#print axioms counts
#print axioms through
#print axioms same_sign
#print axioms tangent
#print axioms row_profile
#print axioms pairs
end Geo38
