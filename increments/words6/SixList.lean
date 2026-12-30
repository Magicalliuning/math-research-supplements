import Main
import Ordinary

namespace Words6.ListWord

theorem six_minimum : IsLeast
    {n : ℕ | ∃ G : SimpleGraph (Fin 6 ⊕ Fin n), Parts G ∧ representationNumber G = 4} 8 := by
  refine ⟨⟨graph edge,witness.1,?_⟩,?_⟩
  · exact exact_number witness.2
  rintro n ⟨G,parts,eq⟩
  by_contra! lt
  have le := le_of_packed (by decide : 0 < 3)
    (all_small (Fintype.card_fin 6) (by simpa using lt) G parts)
  rw [eq] at le
  exact (by decide : ¬ (4 : ℕ∞) ≤ (3 : ℕ)) le

#print axioms six_minimum
end Words6.ListWord
