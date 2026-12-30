import Plane
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Halin.Whole
open Branch

def splitBranch (V W : Type) : Branch V W ≃ Unit ⊕ V ⊕ W where
  toFun
    | apex => .inl ()
    | lhs x => .inr (.inl x)
    | rhs y => .inr (.inr y)
  invFun
    | .inl _ => apex
    | .inr (.inl x) => lhs x
    | .inr (.inr y) => rhs y
  left_inv := by rintro (_|x|y) <;> rfl
  right_inv := by rintro (⟨⟩|(x|y)) <;> rfl

@[instance_reducible] def fanFintype (t : Tree) : Fintype (fan t).V :=
  match t with
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r =>
    letI := fanFintype l
    letI := fanFintype r
    Fintype.ofEquiv _ (splitBranch (fan l).V (fan r).V).symm

attribute [instance] fanFintype

theorem fan_order (t : Tree) : Fintype.card (fan t).V + 1 = 2 * t.size := by
  induction t with
  | leaf => rfl
  | node l r il ir =>
    let eq : (fan (l.node r)).V ≃ Unit ⊕ (fan l).V ⊕ (fan r).V :=
      splitBranch _ _
    rw [Fintype.card_congr eq,Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,Tree.size]
    omega

theorem order (t : Tree) :
    Fintype.card ((fan t).V ⊕ Unit) = 2 * t.size := by
  rw [Fintype.card_sum,Fintype.card_unit,fan_order]

def halinGraph (t : Tree) : SimpleGraph ((fan t).V ⊕ Unit) where
  Adj := Graph t
  symm := ⟨fun _ _ h => graph_symm t h⟩
  loopless := ⟨graph_ir t⟩

/-- Range over all graphs isomorphic to a nontrivial plane presentation.
There is no condition on labels or colourability in this definition. -/
def CubicHalin {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ t : Tree, t ≠ .leaf ∧ ∃ e : V ≃ ((fan t).V ⊕ Unit),
    ∀ x y, G.Adj x y ↔ Graph t (e x) (e y)

theorem presents {t : Tree} (h : t ≠ .leaf) : CubicHalin (halinGraph t) :=
  ⟨t,h,Equiv.refl _,fun _ _ => Iff.rfl⟩

end Halin.Whole
#print axioms Halin.Whole.order
