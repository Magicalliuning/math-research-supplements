import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace Erdos564PackedEdges

/-- A bipartite graph with fewer edges than disjoint block pairs leaves
one pair of blocks completely nonadjacent. The block membership maps are
partial to allow unused vertices. -/
theorem empty_block_pair {A B I J E : Type*}
    [Fintype I] [Fintype J] [Fintype E]
    (left : E → A) (right : E → B)
    (groupA : A → Option I) (groupB : B → Option J)
    (sparse : Fintype.card E < Fintype.card I * Fintype.card J) :
    ∃ i j, ∀ e, ¬ (groupA (left e) = some i ∧ groupB (right e) = some j) := by
  classical
  by_contra! hits
  have witness (p : I × J) : ∃ e, groupA (left e) = some p.1 ∧
      groupB (right e) = some p.2 := hits p.1 p.2
  let pick (p : I × J) : E := (witness p).choose
  have hp (p : I × J) := (witness p).choose_spec
  have inj : Function.Injective pick := by
    intro p q heq
    change pick p = pick q at heq
    have pleft : groupA (left (pick p)) = some p.1 := (hp p).1
    have pright : groupB (right (pick p)) = some p.2 := (hp p).2
    rw [heq] at pleft pright
    exact Prod.ext (Option.some.inj (pleft.symm.trans (hp q).1))
      (Option.some.inj (pright.symm.trans (hp q).2))
  have lb := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_prod] at lb
  exact (Nat.not_le.mpr sparse) lb

#print axioms empty_block_pair
end Erdos564PackedEdges
