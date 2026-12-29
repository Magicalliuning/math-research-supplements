import Transfer
import Coverage
import Witness
import Mathlib.Order.Bounds.Defs

namespace Words6

theorem seven {L R : Type} [Fintype L] [Fintype R] (hL : Fintype.card L = 6)
    (hR : Fintype.card R < 8) (E : L → R → Prop) : Rep E 3 :=
  arbitrary_below cover7 hL hR E

def needsFour (n : ℕ) : Prop := ∃ E : Fin 6 → Fin n → Prop, Number E 4

theorem minimum : IsLeast {n : ℕ | needsFour n} 8 := by
  refine ⟨⟨edge,eight⟩,?_⟩
  rintro n ⟨E,_,_,minimal⟩
  by_contra! h
  exact minimal 3 (by decide) (by decide) (below cover7 h E)

#print axioms seven
#print axioms minimum
end Words6
