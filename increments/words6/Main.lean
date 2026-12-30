import Minimum
import GraphModel

namespace Words6

variable {L R : Type}

theorem all_small [Fintype L] [Fintype R] (hL : Fintype.card L = 6)
    (hR : Fintype.card R < 8) (G : SimpleGraph (L ⊕ R)) (parts : Parts G) :
    Packed G.Adj 3 := by
  let E := fun (i : L) (r : R) => G.Adj (.inl i) (.inr r)
  have e : graph E = G := standardize G parts
  rw [← e]
  exact (gap_free E 3).mp (seven hL hR E)

theorem witness : Parts (graph edge) ∧ graphNumber (graph edge) 4 :=
  ⟨⟨fun _ _ h => h,fun _ _ h => h⟩,(graph_number edge 4).mpr eight⟩

theorem main : IsLeast
    {n : ℕ | ∃ G : SimpleGraph (Fin 6 ⊕ Fin n), Parts G ∧ graphNumber G 4} 8 := by
  refine ⟨⟨graph edge,witness⟩,?_⟩
  rintro n ⟨G,parts,_,_,minimal⟩
  by_contra! lt
  exact minimal 3 (by decide) (by decide)
    (all_small (Fintype.card_fin 6) (by simpa using lt) G parts)

#print axioms all_small
#print axioms witness
#print axioms main
end Words6
