import JoinLists

/-! A degree refinement usable even if the unrefined degree lists agree. -/
open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs.RootDP

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

noncomputable def incident (G : SimpleGraph (Fin n)) (v : Fin n) (d : ℕ) : ℕ :=
  {j : Fin n | G.Adj v j ∧ valency G j = d}.ncard

def incidentList (L : Finset (Fin n × Fin n)) (v : Fin n) (d : ℕ) :=
  (univ.filter fun j : Fin n =>
    (v ≠ j ∧ ((v,j) ∈ L ∨ (j,v) ∈ L)) ∧ degreeList L j = d).card

lemma incident_listed (L : Finset (Fin n × Fin n)) (v : Fin n) (d : ℕ) :
    incident (listed L) v d = incidentList L v d := by
  unfold incident incidentList
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext j
  simp only [Set.mem_ofPred_eq,mem_coe, mem_filter, mem_univ, true_and,valency_listed]
  rfl

lemma incident_map (e : G ≃g H) (v : Fin n) (d : ℕ) :
    incident H (e v) d = incident G v d := by
  symm
  apply Set.ncard_congr (fun x _ => e x)
  · exact fun x h => ⟨e.map_rel_iff'.mpr h.1,(valency_map e x).trans h.2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,⟨e.map_rel_iff'.mp hy.1, (valency_map e x).symm.trans hy.2⟩,rfl⟩

theorem distinguish (v : Fin n) (d : ℕ)
    (h : ∀ j : Fin n, valency H j = valency G v → incident H j d ≠ incident G v d) :
    IsEmpty (G ≃g H) :=
  ⟨fun e => h (e v) (valency_map e v) (incident_map e v d)⟩

#print axioms incident_map
#print axioms distinguish

end OMA.S_half_connected_spanning_subgraphs.RootDP
