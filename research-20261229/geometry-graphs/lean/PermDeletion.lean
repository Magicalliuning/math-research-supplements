import PermCuts

/-! Deleting arbitrary distinct edges has a multiplicative effect on
each cut-family term, even when other parts of the graph are unrestricted. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
variable {n : ℕ} {ι : Type} [Fintype ι]

def remove (G : Graph n) (v : ι → Sym2 (Fin n)) : Graph n :=
  fromEdgeSet (G.edgeSet \ Set.range v)

omit [Fintype ι] in
lemma remove_set (G : Graph n) (v : ι → Sym2 (Fin n)) :
    (remove G v).edgeSet = G.edgeSet \ Set.range v := by
  rw [remove,edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun h => ⟨h,G.not_isDiag_of_mem_edgeSet h.1⟩⟩

theorem removed_card (G : Graph n) (v : ι → Sym2 (Fin n))
    (hi : Function.Injective v) (he : ∀ i, v i ∈ G.edgeSet) (P : Part n) :
    (G ⊓ cap P).edgeSet.ncard =
      (remove G v ⊓ cap P).edgeSet.ncard + (univ.filter (fun i => v i ∈ (cap P).edgeSet)).card := by
  let s := univ.filter (fun i => v i ∈ (cap P).edgeSet)
  let t := v '' (s : Set ι)
  let u := (remove G v ⊓ cap P).edgeSet
  have hu : u = (G.edgeSet \ Set.range v) ∩ (cap P).edgeSet := by
    rw [show u = (remove G v ⊓ cap P).edgeSet by rfl,edgeSet_inf,remove_set]
  have ht : t = Set.range v ∩ (cap P).edgeSet := by
    ext x
    constructor
    · rintro ⟨i,hi',rfl⟩
      exact ⟨⟨i,rfl⟩,(mem_filter.mp hi').2⟩
    · rintro ⟨⟨i,rfl⟩,hm⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩
  have hdis : Disjoint u t := by
    rw [hu,ht,Set.disjoint_left]
    exact fun _ hm hp => hm.1.2 hp.1
  have hun : (G ⊓ cap P).edgeSet = u ∪ t := by
    rw [edgeSet_inf,hu,ht]
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      by_cases hz : x ∈ Set.range v
      · exact Or.inr ⟨hz,hy⟩
      exact Or.inl ⟨⟨hx,hz⟩,hy⟩
    · rintro (⟨⟨hx,_⟩,hy⟩ | ⟨⟨i,rfl⟩,hy⟩)
      · exact ⟨hx,hy⟩
      · exact ⟨he i,hy⟩
  have hc : t.ncard = s.card := by
    rw [show t = v '' (s : Set ι) by rfl,Set.ncard_image_of_injective _ hi,Set.ncard_coe_finset]
  rw [hun,Set.ncard_union_eq hdis,hc]

theorem remove_factor (G : Graph n) (v : ι → Sym2 (Fin n))
    (hi : Function.Injective v) (he : ∀ i, v i ∈ G.edgeSet) (P : Part n) :
    (2:ℤ)^Fintype.card ι * term (remove G v) P =
      term G P * ∏ i, if v i ∈ (cap P).edgeSet then (1:ℤ) else 2 := by
  let q := fun i => v i ∈ (cap P).edgeSet
  have hx : Fintype.card ι = (univ.filter q).card + (univ.filter (fun i => ¬ q i)).card :=
    card_univ.symm.trans (card_filter_add_card_filter_not q univ).symm
  have hp : (∏ i, if v i ∈ (cap P).edgeSet then (1:ℤ) else 2) =
      (2:ℤ)^(univ.filter (fun i => ¬q i)).card := by
    rw [←prod_const,prod_filter]
    apply prod_congr rfl
    intro i _
    simp [q]
  rw [hp,hx,term,term,removed_card G v hi he,pow_add,pow_add]
  unfold q
  ring

#print axioms removed_card
#print axioms remove_factor
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
