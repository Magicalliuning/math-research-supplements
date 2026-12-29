import ContactCap

/-! A family of separated representatives supports independent
selections within each cell. A noncomplete cell yields two choices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Retain
open SimpleGraph Finset Cuts
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A U : Finset (Fin n)}
variable {i j x y : Fin n}

noncomputable def cell (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i : Fin n) :=
  univ.filter (fun x => x ∉ A ∧ (rest G A).Reachable i x)

lemma cell_iff : x ∈ cell G A i ↔ x ∉ A ∧ (rest G A).Reachable i x := by
  simp only [cell,mem_filter,mem_univ,true_and]

lemma center (G : SimpleGraph (Fin n)) (hi : i∉A) : i∈cell G A i :=
  cell_iff.mpr ⟨hi,Reachable.refl i⟩

lemma neighboring (hx : x ∈ cell G A i) (hy : y ∉ A) (e : G.Adj x y) : y ∈ cell G A i :=
  cell_iff.mpr ⟨hy,(cell_iff.mp hx).2.trans (Adj.reachable
    (show (rest G A).Adj x y from ⟨e,(cell_iff.mp hx).1,hy⟩))⟩

lemma cell_key (hu : Spread G A A U) (hi : i∈U) (hj : j∈U)
    (hx : x ∈ cell G A i) (hy : x ∈ cell G A j) : i=j :=
  hu.2 _ hi _ hj ((cell_iff.mp hx).2.trans (cell_iff.mp hy).2.symm)

lemma far (hu : Spread G A A U) (hi : i∈U) (hj : j∈U)
    (hx : x ∈ cell G A i) (hy : y ∈ cell G A j) (e : G.Adj x y) : i=j :=
  cell_key hu hi hj (neighboring hx (cell_iff.mp hy).1 e) hy

theorem pack (hu : Spread G A A U) (F : Fin n → Finset (Fin n))
    (hs : ∀ i ∈ U, F i ⊆ cell G A i) (ha : ∀ i ∈ U, Stable G (F i)) :
    Stable G (U.biUnion F) ∧ (U.biUnion F).card = ∑ i ∈ U, (F i).card := by
  constructor
  · intro x hx y hy e
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    have he := far hu hi hj (hs _ hi hx) (hs _ hj hy) e
    subst j
    exact ha _ hi _ hx _ hy e
  apply card_biUnion
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ hx hy => ne (cell_key hu hi hj (hs _ hi hx) (hs _ hj hy))

def Complete (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ x ∈ cell G A i, ∀ y ∈ cell G A i, x ≠ y → G.Adj x y

lemma local_size (G : SimpleGraph (Fin n)) (hi : i ∉ A) :
    ∃ X ⊆ cell G A i, Stable G X ∧ X.card = 1 + (if ¬Complete G A i then 1 else 0) := by
  by_cases h : Complete G A i
  · refine ⟨{i},singleton_subset_iff.mpr (center G hi),?_,by simp [h]⟩
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  rw [if_pos h]
  unfold Complete at h
  push Not at h
  obtain ⟨x,hx,y,hy,hne,he⟩ := h
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,by simp [hne]⟩
  apply insert_stable
  · intro i hi j hj e
    exact e.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
  intro j hj e
  rw [mem_singleton.mp hj] at e
  exact he e.symm

theorem few_incomplete (hm : Limit G A.card) (hu : Spread G A A U) :
    U.card + (U.filter (fun i => ¬Complete G A i)).card ≤ A.card := by
  let F : Fin n → Finset (Fin n) := fun i =>
    if h : i∈U then (local_size G (hu.1 i h)).choose else ∅
  have hall (i) (hi : i∈U) : F i ⊆ cell G A i ∧ Stable G (F i) ∧
      (F i).card = 1 + (if ¬Complete G A i then 1 else 0) := by
    unfold F;rw [dif_pos hi]
    exact (local_size G (hu.1 i hi)).choose_spec
  obtain ⟨hs,hc⟩ := pack hu F (fun i hi => (hall i hi).1) (fun i hi => (hall i hi).2.1)
  have h := hm _ hs
  rw [hc,sum_congr rfl (fun i hi => (hall i hi).2.2),sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,sum_boole,Nat.cast_id] at h
  exact h

#print axioms pack
#print axioms few_incomplete
end OMA.S_half_connected_spanning_subgraphs.Retain
