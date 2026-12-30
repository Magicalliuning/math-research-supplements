import LedgerPairs

/-! Coverage by two regions characterises a pair. At most one old region can persist out of three. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W X : Edges n} {S T : Set (Fin n)}

lemma union_pair (hS : S ∈ regions W) (hT : T ∈ regions W) (hne : S ≠ T) :
    pair W ↔ ∀ v : Fin n, v ∈ S ∨ v ∈ T := by
  have h : ({S,T} : Finset _) ⊆ regions W := by
    intro U h
    rcases mem_insert.mp h with rfl|ht
    · exact hS
    rwa [mem_singleton.mp ht]
  have hc : ({S,T} : Finset _).card = 2 := by simp [hne]
  constructor
  · intro hp v
    have he := eq_of_subset_of_card_le h (show (regions W).card ≤ ({S,T} : Finset _).card by rw [hc]; exact hp.le)
    have hv := here W v
    rw [← he,mem_insert,mem_singleton] at hv
    exact hv.imp (fun h => (region_mem hS).mpr h.symm) (fun h => (region_mem hT).mpr h.symm)
  intro ha
  have ht : regions W ⊆ {S,T} := by
    intro U hu
    obtain ⟨v,rfl⟩ := from_region hu
    rw [mem_insert,mem_singleton]
    exact (ha v).imp (fun h => ((region_mem hS).mp h).symm) (fun h => ((region_mem hT).mp h).symm)
  unfold pair
  rwa [Subset.antisymm ht h]

lemma lone_flank (h : 2 < (regions W).card) (hS : S ∈ regions W)
    (hT : T ∈ regions W) (ha : flank S X) (hb : flank T X) : S=T := by
  by_contra hn
  have hp := (union_pair hS hT hn).mpr ((union_pair ha.2 hb.2 hn).mp ha.1)
  exact (ne_of_gt h) hp

lemma proper (h : 1 < (regions W).card) (hS : S ∈ regions W) : Sᶜ.Nonempty := by
  by_contra hn
  apply h.not_ge
  rw [card_le_one_iff]
  have ha (T) (ht : T ∈ regions W) : S=T := by
    obtain ⟨v,rfl⟩ := from_region ht
    exact (region_mem hS).mp (by by_contra hi; exact hn ⟨v,hi⟩)
  exact fun T U ht hu => (ha T ht).symm.trans (ha U hu)

#print axioms lone_flank

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
