import Std
set_option autoImplicit false
namespace Pairs

/-- Matching in one gadget. Internal edges cost two internal vertices.
    Every edge uses at least one table vertex. -/
theorem capacity (tables inside outside : Nat)
    (many : 2 ≤ tables)
    (total : 2 * inside + outside ≤ 2*tables-2)
    (each : inside+outside ≤ tables) :
    inside + outside ≤ tables-1 + (if 2 ≤ outside then 1 else 0) := by
  split <;> omega

/-- A nonempty surviving group with no resource neighbour is isolated.
    A retained table cannot see a resource, so charging requires two deletions. -/
theorem noResource (tables cut odd billed : Nat)
    (one : odd ≤ 1) (bill : billed ≤ 1)
    (parity : cut = 0 → odd = (2*tables-2)%2)
    (need : 0 < billed → 2 ≤ cut) :
    odd + billed ≤ cut := by omega

theorem onlyFillers (tables cut odd billed : Nat)
    (allGone : tables ≤ cut) (two : 2 ≤ tables)
    (isolated : odd ≤ tables-2) (bill : billed ≤ 1) :
    odd + billed ≤ cut := by omega

theorem count (d b zD zB zMulti q h odd billed p : Nat)
    (berge : 2*p+q = d+b+zD+zB+zMulti)
    (comp : q+zB ≤ h+b+odd)
    (localBound : odd+billed ≤ zMulti)
    (hasRes : h ≤ d) :
    (d-h)+2*zB+billed+zD ≤ 2*p := by omega

theorem paste (cost k packed p penalty : Nat)
    (packing : k+p ≤ packed)
    (fees : penalty ≤ 2*p) (bound : cost ≤ 2*k+penalty) :
    cost ≤ 2*packed := by omega

/-- If two nonempty lists cannot be assigned different items,
    they have the same unique representative. -/
theorem onlyOne {V : Type} (L R : V → Prop) (x y : V)
    (lx : L x) (ry : R y)
    (block : ∀ a b, L a → R b → a = b) :
    x = y ∧ ∀ a, L a ∨ R a → a = x := by
  have eq := block x y lx ry
  refine ⟨eq, ?_⟩
  intro a h
  rcases h with hl|hr
  · exact (block a y hl ry).trans eq.symm
  · exact (block x a lx hr).symm

#print axioms capacity
#print axioms noResource
#print axioms onlyFillers
#print axioms count
#print axioms paste
#print axioms onlyOne
end Pairs
