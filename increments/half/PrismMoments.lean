import PrismView

/-! Two aggregated isolation statistics on all vertices also agree,
even though one graph is half-connected and the other is not. -/
namespace OMA.S_half_connected_spanning_subgraphs.Prism
open SimpleGraph Finset RootDP Join
variable {n : ℕ}

def sizes (L : Finset (Fin n × Fin n)) (i : Fin n) :=
  (univ.filter fun j : Fin n => i ≠ j ∧ ((i,j) ∈ L ∨ (j,i) ∈ L)).card

open scoped Classical in
lemma degree_sizes (L : Finset (Fin n × Fin n)) (i : Fin n) :
    (listed L).degree i = sizes L i := by
  have e : (listed L).neighborFinset i =
      univ.filter fun j : Fin n => i ≠ j ∧ ((i,j) ∈ L ∨ (j,i) ∈ L) := by
    ext j
    rw [mem_neighborFinset,mem_filter];exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [← card_neighborFinset_eq_degree,e]
  rfl

open scoped Classical in
theorem pointwise : ∀ i, (listed left).degree i = (listed right).degree i := by
  simp only [degree_sizes]
  decide +kernel

noncomputable def isolated (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ways G (fun F => ∀ v ∈ S, ∀ w, ¬ F.Adj v w)

theorem isolated_count (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    isolated G S = 2^(inside G (univ \ S)).edgeSet.ncard := by
  rw [← all_count]
  apply congrArg Set.ncard
  ext F
  constructor
  · rintro ⟨h,hv⟩ i j e
    exact ⟨h e,mem_sdiff.mpr ⟨mem_univ _,fun hi => hv i hi j e⟩,
      mem_sdiff.mpr ⟨mem_univ _,fun hj => hv j hj i e.symm⟩⟩
  intro h
  change F ≤ inside G (univ \ S) at h
  exact ⟨inside_le h,fun _ hv _ he => (mem_sdiff.mp (h he).2.1).2 hv⟩

noncomputable def moment (G : SimpleGraph (Fin n)) (r : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, isolated G S

def computeMoment (L : Finset (Fin n × Fin n)) (r : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, 2^(edgeList L (univ \ S)).card

theorem correct (L : Finset (Fin n × Fin n)) (r : ℕ) :
    moment (listed L) r = computeMoment L r := by
  simp only [moment,isolated_count,computeMoment,edgeList_correct]

set_option maxHeartbeats 800000 in
theorem pair_agreement :
    moment (listed left) 1 = moment (listed right) 1 ∧
    moment (listed left) 2 = moment (listed right) 2 ∧
    moment (listed left) 3 ≠ moment (listed right) 3 := by
  simp only [correct]
  decide +kernel

#print axioms pointwise
#print axioms isolated_count
#print axioms pair_agreement
end OMA.S_half_connected_spanning_subgraphs.Prism
