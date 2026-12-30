import ActivePattern

/-!
# Quantitative requirements in terms of the actual smaller-side difference
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I X A B D J : Finset α} {d n : ℕ} {x : α}

def largeNeighbors (F : Finset (Finset α)) (n : ℕ) (B : Finset α) :=
  ((upper n F).erase B).filter fun C => n ≤ (B ∩ C).card

def movesIn (F : Finset (Finset α)) (n : ℕ) (D : Finset α) :=
  D.filter fun i => ∃ C ∈ upper n F, D.erase i ⊆ C ∧ i ∉ C

theorem movesIn_iff : x ∈ movesIn F n D ↔ x ∈ D ∧ Removable n F D x := by
  simp only [movesIn,mem_filter,Removable,upper_iff]
  grind

theorem ActiveFace.directions (h : ActiveFace d F A B D I x) :
    I.card < (movesIn F A.card D).card := by
  have hs : insert x I ⊆ movesIn F A.card D := by
    intro i hi
    have hh := insert_subset_iff.mpr ⟨(mem_sdiff.mp h.direction).1,h.labels⟩
    exact movesIn_iff.mpr ⟨hh hi,h.moves i hi⟩
  have hc := card_le_card hs
  rw [card_insert_of_notMem (mem_sdiff.mp h.direction).2] at hc
  exact hc

theorem ActiveFace.neighbors (h : ActiveFace d F A B D I x) :
    (movesIn F A.card D).card ≤ (largeNeighbors F A.card B).card := by
  classical
  have hw (i : α) (hi : i ∈ movesIn F A.card D) := (movesIn_iff.mp hi).2
  unfold Removable at hw
  choose! f hf hl hs hn using hw
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hid := (movesIn_iff.mp hi).1
    have hne : f i ≠ B := fun hh => hn i hi (hh.symm.subset (h.inside hid))
    have hsub : D.erase i ⊆ B ∩ f i :=
      subset_inter ((erase_subset _ _).trans h.inside) (hs i hi)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,upper_iff.mpr ⟨hf _ hi,hl _ hi⟩⟩,?_⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hid,h.size] at hc
    omega
  intro i hi j hj he
  by_contra hne
  exact hn i hi (he.symm.subset (hs j hj (mem_erase.mpr ⟨hne,(movesIn_iff.mp hi).1⟩)))

theorem Modes.subcount (h : Modes F Q I X (n+1)) (hj : J ⊆ I) :
    2^J.card ≤ (Populated n F (X ∪ (I \ J))).card := by
  have hs : J.powerset ⊆ (Populated n F (X ∪ (I \ J))).image (fun A => J ∩ A) := by
    intro U hu
    have huj := mem_powerset.mp hu
    obtain ⟨A,ha,he,hi,hc⟩ := h (U ∪ (I \ J)) (union_subset (huj.trans hj) sdiff_subset)
    have hxa := he.symm.subset.trans inter_subset_right
    have hia := (subset_union_right.trans hi.symm.subset).trans inter_subset_right
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨upper_iff.mpr ⟨ha,hc⟩,union_subset hxa hia⟩,?_⟩
    refine Subset.antisymm ?_ (subset_inter huj
      ((subset_union_left.trans hi.symm.subset).trans inter_subset_right))
    intro i hh
    obtain ⟨hij,hia'⟩ := mem_inter.mp hh
    exact (mem_union.mp (hi.subset (mem_inter.mpr ⟨hj hij,hia'⟩))).resolve_right
      (fun h' => (mem_sdiff.mp h').2 hij)
  simpa only [card_powerset] using (card_le_card hs).trans card_image_le

theorem Pattern.local_count (h : Pattern d F Q I) (hx : x ∈ Q) :
    ∃ A ∈ F, ∃ B ∈ F, A.card < B.card ∧ (A \ B).card < d ∧
      ∃ S ⊆ B, S.card = (A ∩ B).card+1 ∧
        2^(A \ B).card ≤ (Populated A.card F S).card := by
  obtain ⟨X,hxn,⟨A,ha,hqa,hc⟩,_,hpos⟩ := h.jumps x hx
  obtain ⟨B,hb,hqb,hib,hbig⟩ := hpos I Subset.rfl
  have hs := hqa.symm.subset.trans inter_subset_right
  have hsb := (subset_insert x X).trans (hqb.symm.subset.trans inter_subset_right)
  have hle := card_le_card (subset_inter hs hsb)
  have hsum := card_sdiff_add_card_inter A B
  have hI := h.small
  obtain ⟨J,hj,hjc⟩ := exists_subset_card_eq (show (A \ B).card ≤ I.card by omega)
  have hd : Disjoint (insert x X) I :=
    disjoint_of_subset_left (insert_subset_iff.mpr ⟨hx,hqa.symm.subset.trans inter_subset_left⟩) h.apart
  let T := insert x X ∪ (I \ J)
  have hT : T ⊆ B := union_subset (hqb.symm.subset.trans inter_subset_right)
    (sdiff_subset.trans (inter_eq_left.mp hib))
  have ht : T.card = (A ∩ B).card + 1 := by
    unfold T
    rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset hd),
      card_insert_of_notMem hxn,card_sdiff_of_subset hj,hjc]
    omega
  have hcnt := hpos.subcount hj
  rw [hjc,← hc] at hcnt
  exact ⟨A,ha,B,hb,by omega,by omega,T,hT,ht,hcnt⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ActiveFace.neighbors
#print axioms VCShadow.FieldProof.Pattern.local_count
