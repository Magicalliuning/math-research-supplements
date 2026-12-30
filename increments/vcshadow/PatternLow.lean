import DistanceCost

/-!
# Distinct smaller witnesses at the last double level

With d-1 simultaneous bits, two distinct coordinates of a common
trace cannot have the same negative trace. Otherwise all four patterns
on these two coordinates occur along with all earlier bits.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I X Y A : Finset α} {d m n : ℕ} {i j : α}

def closeLower (d : ℕ) (F : Finset (Finset α)) :=
  F.filter fun A => ∃ B ∈ F, A.card < B.card ∧ (A \ B).card < d

theorem Modes.extend {S T : Finset α} (h : Modes F Q I X n)
    (hs : S ⊆ Q) (he : S ∩ X = S ∩ T) (ht : T ⊆ I ∪ S) :
    ∃ B ∈ F, (I ∪ S) ∩ B = T := by
  obtain ⟨B,hb,hq,hi,_⟩ := h (I ∩ T) inter_subset_left
  have hst : S ∩ B = S ∩ T := by
    rw [← he,← hq,← inter_assoc,inter_eq_left.mpr hs]
  exact ⟨B,hb,by rw [union_inter_distrib_right,hi,hst,← union_inter_distrib_right,
    inter_eq_right.mpr ht]⟩

theorem Modes.no_square {a b c : ℕ} (hv : F.vcDim ≤ d) (hd : I.card+1 = d)
    (hdis : Disjoint Q I) (hi : i ∈ X) (hj : j ∈ X) (hx : X ⊆ Q) (hne : i ≠ j)
    (hy : i ∉ Y) (hy' : j ∉ Y) (hfull : Modes F Q I X n)
    (h0 : Modes F Q I Y a) (h1 : Modes F Q I (insert i Y) b)
    (h2 : Modes F Q I (insert j Y) c) : False := by
  let S : Finset α := {i,j}
  have hs : S ⊆ Q := insert_subset_iff.mpr ⟨hx hi,singleton_subset_iff.mpr (hx hj)⟩
  have hsx : S ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have sh : F.Shatters (I ∪ S) := by
    intro T ht
    by_cases hit : i ∈ T
    · by_cases hjt : j ∈ T
      · have hst : S ⊆ T := insert_subset_iff.mpr ⟨hit,singleton_subset_iff.mpr hjt⟩
        exact hfull.extend hs ((inter_eq_left.mpr hsx).trans (inter_eq_left.mpr hst).symm) ht
      refine h1.extend hs ?_ ht
      ext z
      by_cases hiz : z = i
      · simp [S,hiz,hit]
      by_cases hjz : z = j
      · simp [S,hjz,hjt,hy',hne.symm]
      simp [S,hiz,hjz]
    by_cases hjt : j ∈ T
    · refine h2.extend hs ?_ ht
      ext z
      by_cases hiz : z = i
      · simp [S,hiz,hit,hy,hne]
      by_cases hjz : z = j
      · simp [S,hjz,hjt]
      simp [S,hiz,hjz]
    refine h0.extend hs ?_ ht
    ext z
    by_cases hiz : z = i
    · simp [S,hiz,hit,hy]
    by_cases hjz : z = j
    · simp [S,hjz,hjt,hy']
    simp [S,hiz,hjz]
  have hle := sh.card_le_vcDim.trans hv
  rw [card_union_of_disjoint (disjoint_of_subset_left hs hdis).symm,
    show S.card = 2 from card_pair hne] at hle
  omega

theorem Pattern.pick (h : Pattern d F Q I) (hi : i ∈ Q) :
    ∃ A ∈ closeLower d F, i ∉ Q ∩ A ∧ A.card = (Q ∩ A).card+I.card ∧
    Modes F Q I (Q ∩ A) A.card ∧ Modes F Q I (insert i (Q ∩ A)) (A.card+1) := by
  obtain ⟨T,hn,⟨U,hu,he,hc⟩,h0,h1⟩ := h.jumps _ hi
  obtain ⟨V,hv,hV,_,hvc⟩ := h1 I Subset.rfl
  have hcnt := card_sdiff_add_card_inter U V
  have hle := card_le_card (subset_inter (he.symm.subset.trans inter_subset_right)
    (((subset_insert i T).trans hV.symm.subset).trans inter_subset_right))
  have hh := h.small
  exact ⟨U,mem_filter.mpr ⟨hu,V,hv,by omega,by omega⟩,he.symm ▸ hn,by rw [he,hc],
    by rw [he,hc];exact h0,by rw [he,hc];exact h1⟩

theorem Pattern.many_lower (h : Pattern d F Q I) (hv : F.vcDim ≤ d)
    (hd : I.card+1 = d) (hl : ∀ A ∈ F, m ≤ A.card) :
    m+2 ≤ (closeLower d F).card + d := by
  classical
  obtain ⟨z,hz⟩ := h.live
  obtain ⟨B,hb,_,hc,hfull,_⟩ := h.pick hz
  let X := Q ∩ B
  have hx : X ⊆ Q := inter_subset_left
  have hp (x : α) (hi : x ∈ X) := h.pick (hx hi)
  choose! f hf hn he h0 h1 using hp
  have him : Set.InjOn f X := by
    intro i hi j hj hne
    by_contra hij
    have hi0 := hn i hi
    have hi1 := h0 i hi
    have hi2 := h1 i hi
    rw [hne] at hi0 hi1 hi2
    exact Modes.no_square hv hd h.apart hi hj hx hij hi0 (hn j hj) hfull
      hi1 hi2 (h1 j hj)
  have hsub : X.image f ⊆ (closeLower d F).erase B := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨fun hh => hn i hi (hh.symm ▸ hi),hf i hi⟩
  have heq := card_le_card hsub
  rw [card_image_of_injOn him,card_erase_of_mem hb] at heq
  have hpos := card_pos.mpr (show (closeLower d F).Nonempty from ⟨B,hb⟩)
  have hmin := hl B (mem_filter.mp hb).1
  change B.card = X.card+I.card at hc
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Modes.no_square
#print axioms VCShadow.FieldProof.Pattern.many_lower
