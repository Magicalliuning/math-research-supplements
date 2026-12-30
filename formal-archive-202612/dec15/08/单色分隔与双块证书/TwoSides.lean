import Std

namespace TwoSides

/-- p,q,r are indicators. x,y are costs of each private side including its
    spoke u or v. These hypotheses are local lower bounds in the certificate. -/
theorem cover (a b p q r u v x y : Nat)
    (face : 1 ≤ p+q+r) (cross : 1 ≤ p+u+v)
    (left : 2*a ≤ x) (right : 2*b ≤ y)
    (leftQ : q = 0 → 2*a+1 ≤ x)
    (leftR : r = 0 → 2*a+1 ≤ x)
    (rightQR : q = 0 → r = 0 → 2*b+1 ≤ y)
    (buyU : p = 0 → u = 1 → 2*a+1 ≤ x)
    (buyUQ : p = 0 → u = 1 → q = 0 → 2*a+2 ≤ x)
    (buyUR : p = 0 → u = 1 → r = 0 → 2*a+2 ≤ x)
    (buyV : p = 0 → v = 1 → 2*b+1 ≤ y)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    2*a+2*b+3 ≤ x+y+p+q+r := by
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0 <;> omega

/-- The two boundary faces share p and cannot both occur. In their absence
    one side gets q and r together or it does not. -/
theorem pack (a b x y f : Nat) (both : Prop)
    (face : f ≤ 1) (rem : f = 1 → x ≤ a ∧ y ≤ b)
    (large : both → x ≤ a ∧ y ≤ b+1)
    (small : ¬ both → x ≤ a+1 ∧ y ≤ b) :
    x+y+f ≤ a+b+1 := by
  by_cases hf : f = 1
  · obtain ⟨_,_⟩ := rem hf
    omega
  · by_cases h : both
    · obtain ⟨_,_⟩ := large h
      omega
    · obtain ⟨_,_⟩ := small h
      omega

theorem exact_roles (a b x y tA tB : Nat)
    (ga : x ≤ a+1) (gb : y ≤ b+1)
    (left : tA ≤ 2*a+1) (right : tB ≤ 2*b+1)
    (ha : tA ≤ 2*x) (hb : tB ≤ 2*y)
    (pay : 2*(a+b+1) ≤ tA+tB) :
    x=a+1 ∧ y=b+1 ∧ tA=2*a+1 ∧ tB=2*b+1 := by omega

/-- In the first piece, the terminal triangle remains. Paying any one of
    its bases leaves an active cross pair. -/
theorem first_piece (a t n : Nat) (lower : 1+(2*a+1) ≤ t)
    (proper : t ≤ 2*n) (cap : n ≤ a+1) :
    t=2*(a+1) ∧ n=a+1 := by omega

#print axioms cover
#print axioms pack
#print axioms exact_roles
#print axioms first_piece
end TwoSides
