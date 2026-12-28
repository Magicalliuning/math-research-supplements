import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Balance04

theorem uncertainty (a b c d : ℕ) (ha : 6 ≤ a+c) (hb : 6 ≤ b+d)
    (hab : a+b≤5) (hcd : c+d≤5) : False := by omega

theorem min_pair (a b u v : ℤ)
    (hu : a≤u) (hv : b≤v) (ht : u+v=0) (h : 0≤a+b) :
    a=u ∧ b=v := by omega

theorem same_cost (a b u v x y : ℤ)
    (h0 : a+b=0) (h1 : a≤u-v) (h2 : b≤v-u)
    (h3 : a≤x-y) (h4 : b≤y-x) : u-v=x-y := by omega

theorem fewer_three (k : ℕ) (h : k≤2) (hc : 4≤k*(k-1)) : False := by
  have : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases this with rfl | rfl | rfl <;> revert hc <;> decide

theorem stable_count (k1 k2 k3 : ℕ)
    (a : 5≤k1) (b : 13≤k2) (c : 13≤k3)
    (d : k1-1+(k2-1)+(k3-1) ≤24) : False := by omega

theorem three_two (a b c : ZMod 2) (ha : a^2=1) (hb : b^2=1)
    (hs : a+b+c=0) (hc : c≠0) : False := by
  have h : ∀ i : ZMod 2, i^2=1 → i=1 := by decide
  rw [h a ha,h b hb, show (1:ZMod 2)+1=0 by decide,zero_add] at hs
  exact hc hs

theorem three_thirteen : ∀ a b c : ZMod 13, a^2=1 → b^2=1 → a+b+c=0 →
    (5*a*b ≠ -1 ∧ 5*b*c ≠ -1 ∧ 5*a*c ≠ -1) := by
  have h : ∀ i : ZMod 13, i^2=1 → i=1 ∨ i= -1 := by decide
  intro a b c ha hb hs
  have hc : c= -(a+b) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hs)
  subst c
  rcases h a ha with rfl|rfl <;> rcases h b hb with rfl|rfl <;> decide

theorem step_four (s t : ℤ) (h1 : s=t) (h2 : -s-2*t=2*t) :
    s=0 ∧ t=0 := by omega

theorem step_five (s r t : ℤ) (hs : s=r)
    (hsum : 3*t+s+r=0) (he : 2*t=t+s) : s=0 ∧ r=0 ∧ t=0 := by omega

theorem two_double {K : Type*} [Field K] (a b : K) (hu : a*b=1)
    (ht : 3*a+4*b=0) (hs : 3*a^2+4*b^2=1) (h8 : (8:K) ≠ 0) : False := by
  apply h8
  calc
    (8:K) = (3*a+4*b)*(a+b)-(3*a^2+4*b^2-1)-7*(a*b-1) := by ring
    _ = 0 := by rw [ht,hs,hu]; ring

theorem two_double_char_two {K : Type*} [Field K] (a b : K) (hu : a*b=1)
    (ht : 3*a+4*b=0) (h2 : (2:K)=0) : False := by
  have h3 : (3:K)=1 := by calc
    (3:K)=2+1 := by ring
    _ = 1 := by rw [h2,zero_add]
  have h4 : (4:K)=0 := by calc
    (4:K)=2+2 := by ring
    _ = 0 := by rw [h2,zero_add]
  rw [h3,h4,one_mul,zero_mul,add_zero] at ht
  rw [ht,zero_mul] at hu
  exact zero_ne_one hu

end Balance04
#print axioms Balance04.uncertainty
#print axioms Balance04.min_pair
#print axioms Balance04.same_cost
#print axioms Balance04.fewer_three
#print axioms Balance04.stable_count
#print axioms Balance04.three_two
#print axioms Balance04.three_thirteen
#print axioms Balance04.step_four
#print axioms Balance04.step_five
#print axioms Balance04.two_double
#print axioms Balance04.two_double_char_two
