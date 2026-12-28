import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Variance34

theorem short_even (n k : ℕ) (hn : n≤12) (_hk : k≤n) (hp : k%2 = n%2)
    (hc : k=0 ∨ k=7 ∨ k=11) (he : n%2=0) : k=0 ∧ n/2≤6 := by omega

theorem remove_cycle (n r t : ℕ) (hn : n≤11) (_hr : r=7 ∨ r=11)
    (ht : 2*t>r) : (n + r - 2*t)/2≤5 := by omega

theorem small_orders :
    5^3-1=4*31 ∧ 5^4-1=16*3*13 ∧ 5^5-1=4*11*71 ∧
    5^2%13=12 ∧ 5^3%7=6 := by decide

theorem five_step_composite :
    5^5%781=1 ∧ 5^1%781≠1 ∧ 5^2%781≠1 ∧ 5^3%781≠1 ∧ 5^4%781≠1 ∧
    781=11*71 ∧ (5^5-1)/4=781 := by decide

theorem layer_count (copies : ℕ) (h : 11*copies=5*(5-1)) : False := by omega

theorem four_classes (a b c d n s : ℕ)
    (hac : 12≤a+c) (had : 12≤a+d) (hbc : 12≤b+c) (hbd : 12≤b+d)
    (ht : a+b+c+d+n+s=25) (hs : s≠1) :
    s=0 ∧ (n=0 ∨ (n=1 ∧ a=b ∧ c=d ∧ a+c=12)) := by omega

theorem one_extra (a b c d : ℕ) (ha : 6≤a) (hb : 6≤b) (hc : 6≤c)
    (hd : 6≤d) (ht : a+b+c+d=25) :
    (a=7 ∧ b=6 ∧ c=6 ∧ d=6) ∨ (a=6 ∧ b=7 ∧ c=6 ∧ d=6) ∨
    (a=6 ∧ b=6 ∧ c=7 ∧ d=6) ∨ (a=6 ∧ b=6 ∧ c=6 ∧ d=7) := by omega

theorem shifted_center (x j : ZMod 5) :
    (j+x)^2-j^2=2*x*j+x^2 := by ring

theorem affine_center {F : Type} [Field F] (x j s : F) (h2 : (2:F)≠0) (hx : x≠0)
    (hs : s=(j+x)^2-j^2) : (s-x^2)/(2*x)=j := by
  apply (div_eq_iff (mul_ne_zero h2 hx)).mpr
  rw [hs]
  ring

theorem support (p k l : ℕ) (hp : 5*p=25*4) (hk : k=p) (hl : l=p)
    (z : ℕ) (h : 25+z≥k+l) : p=20 ∧ 5<z := by omega

theorem rows (a : ℕ) (ha : a≤2) :
    (2-a)*5+(5-(2-a))*a≤10 := by
  have ht : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases ht with e|e|e <;> subst a <;> decide

theorem total_variance :
    25^2+25*24*5-25*125=500 ∧ 24*24>500 ∧ 15*25+70^2/10=865 := by decide

theorem count_obstruction (m u : ℕ) (hm : 24≤m)
    (hu : 24*m≤u) (ht : u≤500) : False := by omega

theorem no_affine_holes (s l : ℕ)
    (hs : 120≤s) (hl : (s-50)^2 ≤ 10*l) (ht : 15*25+l≤500) : False := by
  have h := Nat.mul_le_mul (show 70≤s-50 by omega) (show 70≤s-50 by omega)
  rw [← pow_two, ← pow_two] at h
  omega

#print axioms short_even
#print axioms remove_cycle
#print axioms small_orders
#print axioms five_step_composite
#print axioms layer_count
#print axioms four_classes
#print axioms one_extra
#print axioms shifted_center
#print axioms affine_center
#print axioms support
#print axioms rows
#print axioms total_variance
#print axioms count_obstruction
#print axioms no_affine_holes
end Variance34
