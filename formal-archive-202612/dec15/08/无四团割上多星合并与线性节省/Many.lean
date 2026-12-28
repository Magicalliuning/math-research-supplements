import Std
set_option autoImplicit false
namespace Many

/-- Two distinct withdrawn bases containing x and belonging to one
    oriented group force the group's center to be x. -/
theorem center {V : Type} (x y z c : V) (hy : c=x ∨ c=y)
    (hz : c=x ∨ c=z) (diff : y ≠ z) : c=x := by
  rcases hy with h|h
  · exact h
  · exact hz.resolve_right (fun g => diff (h.symm.trans g))

theorem noCore {V : Type} (x y : V) (label : V)
    (left : label=x) (right : label=y) (ne : x ≠ y) : False :=
  ne (left.symm.trans right)

/-- The two auxiliary unselected red edges are distinct. -/
theorem disjointLabels {V : Type} (u v x y : V) (d : u ≠ x) (e : v ≠ x) :
    ¬ ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) := by
  rintro (⟨h,_⟩|⟨_,h⟩)
  · exact d h
  · exact e h

/-- A paid endpoint with at least three contacts cannot be forced to buy
    the other port.  This isolates the double-charge argument. -/
theorem isolated (left right forceL forceR : Prop)
    (L : forceL → ¬ right) (R : forceR → ¬ left)
    (fl : forceL) (fr : forceR) : ¬left ∧ ¬right := ⟨R fr, L fl⟩

/-- Different reverse anchors with the same label provide two
    disjoint accounted endpoints per allocated deficit. -/
theorem reverseMultiple (u n : Nat)
    (one : u = 1 → 3 ≤ n) (many : 2 ≤ u → 2*u ≤ n)
    (pos : 0 < u) : 2+u ≤ n := by omega

theorem pathCycle (l a : Nat)
    (length : 4 ≤ l) (alt : l/2 ≤ a) : 2*l ≤ 5*a := by omega

theorem highComponent (l a : Nat)
    (small : l ≤ 2*a) (neighbors : 3 ≤ a) : 2*(l+1) ≤ 5*a := by omega

theorem combine (s a mA mB gA gB iA iB l S rA rB : Nat)
    (count : s=mA+mB+iA+iB+l)
    (low : 2*(l+gA+gB)+5*(iA+iB) ≤ 5*a)
    (base : a ≤ S)
    (left : mA ≤ S+gA+iA+rA)
    (right : mB ≤ S+gB+iB+rB) :
    2*s+iA+iB ≤ 9*S+2*(rA+rB) := by omega

theorem ceilSaving (p b h s S cost : Nat)
    (saved : 2*s ≤ 9*S)
    (bound : cost+h+S ≤ 2*p+b) :
    cost+h+(2*s+8)/9 ≤ 2*p+b := by omega

theorem fullyActive (p h s S cost : Nat)
    (part : p=h+s) (saved : 2*s ≤ 9*S)
    (bound : cost+h+S ≤ 2*p) :
    9*cost ≤ 16*p := by omega

#print axioms center
#print axioms noCore
#print axioms disjointLabels
#print axioms isolated
#print axioms reverseMultiple
#print axioms pathCycle
#print axioms highComponent
#print axioms combine
#print axioms ceilSaving
#print axioms fullyActive
end Many
