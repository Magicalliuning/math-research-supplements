import ModeShadow

/-!
# A close pair and a common face with many one-point deletions

The larger witnesses are members of the original family. The upper
size may exceed the size of the common face. The chosen face can
be required to avoid an arbitrary specified ambient point.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d n : ℕ} {Q I X A B D : Finset α} {x : α}

def Populated (n : ℕ) (F : Finset (Finset α)) (D : Finset α) :=
  (upper n F).filter (fun B => D ⊆ B)

def Removable (n : ℕ) (F : Finset (Finset α)) (D : Finset α) (i : α) : Prop :=
  ∃ C ∈ F, n < C.card ∧ D.erase i ⊆ C ∧ i ∉ C

theorem Modes.count (h : Modes F Q I X (n+1)) :
    2^I.card ≤ (Populated n F X).card := by
  have hs : I.powerset ⊆ (Populated n F X).image (fun A => I ∩ A) := by
    intro J hj
    obtain ⟨A,ha,he,hi,hc⟩ := h J (mem_powerset.mp hj)
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨upper_iff.mpr ⟨ha,hc⟩,
      he.symm.subset.trans inter_subset_right⟩,hi⟩
  simpa only [card_powerset] using (card_le_card hs).trans card_image_le

structure ActiveFace (d : ℕ) (F : Finset (Finset α)) (A B D I : Finset α) (x : α) : Prop where
  low : A ∈ F
  high : B ∈ F
  size : D.card = A.card + 1
  inside : D ⊆ B
  positive : 0 < I.card
  small : I.card < d
  direction : x ∈ D \ I
  labels : I ⊆ D
  close : (A \ B).card ≤ I.card
  lost : x ∉ A
  retained : D \ insert x I ⊆ A
  moves : ∀ i ∈ insert x I, Removable A.card F D i
  count : 2^I.card ≤ (Populated A.card F (D \ I)).card

theorem Pattern.active (h : Pattern d F Q I) (hac : IsAC F) (hx : x ∈ Q) :
    ∃ A B D, D ⊆ Q ∪ I ∧ ActiveFace d F A B D I x := by
  obtain ⟨X,hxn,⟨A,ha,hqa,hc⟩,hneg,hpos⟩ := h.jumps _ hx
  have hxq : X ⊆ Q := hqa.symm.subset.trans inter_subset_left
  have hxa : X ⊆ A := hqa.symm.subset.trans inter_subset_right
  have hxA : x ∉ A := fun hi => hxn (hqa.subset (mem_inter.mpr ⟨hx,hi⟩))
  let D := insert x X ∪ I
  have hdq : insert x X ⊆ Q := insert_subset_iff.mpr ⟨hx,hxq⟩
  have hdis : Disjoint (insert x X) I := disjoint_of_subset_left hdq h.apart
  have hcD : D.card = A.card + 1 := by
    unfold D
    rw [card_union_of_disjoint hdis,card_insert_of_notMem hxn,hc]
    omega
  obtain ⟨B,hb,hqb,hib,_⟩ := hpos I Subset.rfl
  have hdb : D ⊆ B := union_subset (hqb.symm.subset.trans inter_subset_right)
    (inter_eq_left.mp hib)
  have hxd : x ∈ D := mem_union_left _ (mem_insert_self _ _)
  have hxi := disjoint_left.mp h.apart hx
  have hclose : (A \ B).card ≤ I.card := by
    have hl := card_le_card (subset_inter hxa
      (((subset_insert x X).trans subset_union_left).trans hdb))
    have := card_sdiff_add_card_inter A B
    omega
  refine ⟨A,B,D,union_subset_union hdq Subset.rfl,ha,hb,hcD,hdb,h.positive hac,h.small,
    mem_sdiff.mpr ⟨hxd,hxi⟩,subset_union_right,hclose,hxA,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hid,hn⟩ := mem_sdiff.mp hi
    have hh := (mem_union.mp hid).resolve_right (fun hi' => hn (mem_insert_of_mem hi'))
    exact hxa ((mem_insert.mp hh).resolve_left (fun he => hn (mem_insert.mpr (Or.inl he))))
  · intro i hi
    rcases mem_insert.mp hi with he | hi'
    · subst i
      obtain ⟨C,hC,hqC,hiC,_⟩ := hneg I Subset.rfl
      have hxC : x ∉ C := fun hh => hxn (hqC.subset (mem_inter.mpr ⟨hx,hh⟩))
      have hs : D.erase x ⊆ C := by
        intro z hz
        rcases mem_union.mp (mem_erase.mp hz).2 with hh | hh
        · exact (hqC.symm.subset.trans inter_subset_right)
            ((mem_insert.mp hh).resolve_left (mem_erase.mp hz).1)
        exact (inter_eq_left.mp hiC) hh
      have hle := card_le_card hs
      rw [card_erase_of_mem hxd,hcD] at hle
      refine ⟨C,hC,?_,hs,hxC⟩
      by_contra! hlt
      have heq := eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hxd,hcD];omega)
      have hCB := hac C hC B hb (heq.symm.subset.trans ((erase_subset _ _).trans hdb))
      exact hxC (hCB.symm.subset (hdb hxd))
    obtain ⟨C,hC,hqC,hiC,hl⟩ := hpos _ (erase_subset i I)
    have hiC' : i ∉ C := fun hh =>
      notMem_erase _ _ (hiC.subset (mem_inter.mpr ⟨hi',hh⟩))
    refine ⟨C,hC,by omega,?_,hiC'⟩
    intro z hz
    rcases mem_union.mp (mem_erase.mp hz).2 with hh | hh
    · exact (hqC.symm.subset.trans inter_subset_right) hh
    exact (hiC.symm.subset.trans inter_subset_right) (mem_erase.mpr ⟨(mem_erase.mp hz).1,hh⟩)
  · have he : D \ I = insert x X := by
      unfold D
      rw [union_sdiff_right,sdiff_eq_self_of_disjoint hdis]
    rw [he,hc]
    exact hpos.count

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.active
