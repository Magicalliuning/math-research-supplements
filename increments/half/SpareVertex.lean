import CellPacking

/-! In a large complete cell preserve one witness per attachment to
the independent set. Delete a spare vertex from every such cell at once. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {A U : Finset (Fin n)}
variable {i y : Fin n}

def Ready (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (r : ℕ) (i : Fin n) :=
  Complete G A i ∧ (sources G A i).card < 2*(r+1) ∧ 4*(r+1) < G.degree i

structure Spare (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i y : Fin n) : Prop where
  inside : y ∈ cell G A i
  other : ∃ w ∈ cell G A i, w≠y
  witness : ∀ x ∈ A, G.Adj x y → ∃ v ∈ cell G A i, v≠y ∧ G.Adj x v

lemma degree_cap (G : SimpleGraph (Fin n)) (hi : i∉A) :
    G.degree i ≤ (cell G A i).card + (sources G A i).card := by
  have hh : G.neighborFinset i ⊆ cell G A i ∪ sources G A i := by
    intro v hv
    have he := (mem_neighborFinset _ _ _).mp hv
    by_cases h : v∈A
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,i,hi,Reachable.refl i,he.symm⟩))
    exact mem_union.mpr (.inl (neighboring (center G hi) h he))
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card hh).trans (card_union_le _ _)

theorem exists_spare (hi : i∉A) (h : Ready G A r i) : ∃ y, Spare G A i y := by
  let T := sources G A i
  have hw : ∀ x ∈ T, ∃ w ∈ cell G A i, G.Adj x w := by
    intro x hx
    obtain ⟨v,hn,hr,he⟩ := (mem_filter.mp hx).2
    exact ⟨v,cell_iff.mpr ⟨hn,hr⟩,he⟩
  let f := fun x => if hx : x∈T then (hw x hx).choose else i
  have hf (x) (hx : x∈T) : f x ∈ cell G A i ∧ G.Adj x (f x) := by
    unfold f;rw [dif_pos hx]
    exact (hw x hx).choose_spec
  have hcard : (insert i (T.image f)).card < (cell G A i).card := by
    have h1 := degree_cap G hi
    have h2 := card_insert_le i (T.image f)
    have h3 : (T.image f).card ≤ (sources G A i).card := card_image_le
    have h4 := h.2.1
    have h5 := h.2.2
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp (mt card_le_card (not_le_of_gt hcard))
  refine ⟨y,⟨hy,⟨i,center G hi,fun e => hn (mem_insert.mpr (.inl e.symm))⟩,?_⟩⟩
  intro x hx e
  have hh := cell_iff.mp hy
  have ht : x ∈ T := mem_filter.mpr ⟨hx,y,hh.1,hh.2,e⟩
  exact ⟨f x,(hf x ht).1,fun eq => hn (mem_insert_of_mem (mem_image.mpr ⟨x,ht,eq⟩)),(hf x ht).2⟩

lemma safe_cell (hr : Complete G A i) (hy : Spare G A i y)
    (hA : ∀ z∈A, z∉U) (hu : ∀ z ∈ cell G A i, z≠y → z∉U) :
    ∀ x z, G.Adj y x → G.Adj y z → (rest G U).Reachable x z := by
  obtain ⟨w,hw,hw'⟩ := hy.other
  have path (v : Fin n) (hv : v ∈ cell G A i) (hv' : v≠y) : (rest G U).Reachable v w := by
    by_cases he : v=w
    · rw [he]
    exact Adj.reachable (show (rest G U).Adj v w from
      ⟨hr _ hv _ hw he,hu _ hv hv',hu _ hw hw'⟩)
  have link (v : Fin n) (e : G.Adj y v) : (rest G U).Reachable v w := by
    by_cases h : v∈A
    · obtain ⟨u,hc,hne,he⟩ := hy.witness v h e.symm
      exact (Adj.reachable (show (rest G U).Adj v u from ⟨he,hA _ h,hu _ hc hne⟩)).trans
        (path _ hc hne)
    exact path v (neighboring hy.inside h e) e.ne.symm
  exact fun x z hx hz => (link x hx).trans (link z hz).symm

theorem ready_cap (hg : G.Connected) (hc : Cap G r) (hu : Spread G A A U)
    (hr : ∀ i ∈ U, Ready G A r i) : U.card ≤ r := by
  let f := fun i => if hi : i∈U then (exists_spare (hu.1 i hi) (hr i hi)).choose else i
  have hf (i) (hi : i∈U) : Spare G A i (f i) := by
    unfold f;rw [dif_pos hi]
    exact (exists_spare (hu.1 i hi) (hr i hi)).choose_spec
  let R := U.image f
  have he : R.card=U.card :=
    card_image_of_injOn (fun i hi j hj eq => cell_key hu hi hj
      (hf i hi).inside (eq.symm ▸ (hf j hj).inside))
  have hs : Stable G R := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact e.ne (congrArg f (far hu hi hj (hf _ hi).inside (hf _ hj).inside e))
  have ha (z) (hz : z ∈ A) : z∉R := by
    intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (cell_iff.mp (hf _ hi).inside).1 hz
  rw [← he]
  apply hc R hs
  apply recover hg
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  apply safe_cell (hr _ hi).1 (hf _ hi) ha
  intro v hv hne hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  exact hne (congrArg f (cell_key hu hj hi (hf _ hj).inside hv))

#print axioms exists_spare
#print axioms safe_cell
#print axioms ready_cap
end OMA.S_half_connected_spanning_subgraphs.Retain
