import TableCertificate

/-! Edge-list realizations of images and joins, with an isomorphism
invariant computable from a list. -/
open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs.RootDP

variable {n k : ℕ} {G H : SimpleGraph (Fin n)}

def liftList (f : Fin k ↪ Fin n) (L : Finset (Fin k × Fin k)) : Finset (Fin n × Fin n) :=
  L.image fun p => (f p.1, f p.2)

lemma lifted (f : Fin k ↪ Fin n) (L : Finset (Fin k × Fin k)) :
    (listed L).map f = listed (liftList f L) := by
  ext i j
  rw [SimpleGraph.map_adj f]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    refine ⟨f.injective.ne h.1,?_⟩
    rcases h.2 with h|h
    · exact Or.inl (mem_image.mpr ⟨(x,y),h,rfl⟩)
    · exact Or.inr (mem_image.mpr ⟨(y,x),h,rfl⟩)
  · intro h
    have hn : i ≠ j := h.ne
    have hm : (i,j) ∈ liftList f L ∨ (j,i) ∈ liftList f L := h.2
    rcases hm with h|h
    · obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
      change (f x,f y) = (i,j) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨x,y,⟨fun e => hn (congrArg f e),Or.inl hx⟩,rfl,rfl⟩
    · obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
      change (f x,f y) = (j,i) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨y,x,⟨fun e => hn (congrArg f e),Or.inr hx⟩,rfl,rfl⟩

lemma listed_union (L R : Finset (Fin n × Fin n)) :
    listed L ⊔ listed R = listed (L ∪ R) := by
  ext i j
  simp only [listed, fromRel_adj, sup_adj, mem_union]
  tauto

noncomputable def valency (G : SimpleGraph (Fin n)) (i : Fin n) :=
  (G.neighborSet i).ncard

def degreeList (L : Finset (Fin n × Fin n)) (i : Fin n) :=
  (univ.filter fun j : Fin n => i ≠ j ∧ ((i,j) ∈ L ∨ (j,i) ∈ L)).card

lemma valency_listed (L : Finset (Fin n × Fin n)) (i : Fin n) :
    valency (listed L) i = degreeList L i := by
  unfold valency degreeList
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext j
  simp only [mem_coe, mem_filter, mem_univ, true_and]
  rfl

lemma valency_map (e : G ≃g H) (i : Fin n) : valency H (e i) = valency G i := by
  symm
  apply Set.ncard_congr (fun x _ => e x)
  · exact fun _ h => e.map_rel_iff'.mpr h
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,e.map_rel_iff'.mp hy,rfl⟩

#print axioms lifted
#print axioms valency_map

end OMA.S_half_connected_spanning_subgraphs.RootDP
