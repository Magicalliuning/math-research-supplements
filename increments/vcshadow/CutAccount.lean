import CutResidue

/-!
# An exact Hall cost identity with the shadow of the kept antichain

A cut deletes unselected positive tails and the negative neighbors of
selected tails. Its excess above the point budget has two parts, the
number of lost d-faces and the shadow surplus on the rows left over.
-/
namespace VCShadow.Descent
open Finset Sections Hall
variable {α : Type*} [DecidableEq α] {F S : Finset (Finset α)}
    {x : α} {d : ℕ}

noncomputable def kept (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :=
  S ∪ (F.nonMemberSubfamily x \ S.biUnion (extensions F x))

noncomputable def uncovered (d : ℕ) (F : Finset (Finset α)) (x : α)
    (S : Finset (Finset α)) :=
  shadow d (project x F) \ shadow d (kept F x S)

theorem kept_sub (hs : S ⊆ F.memberSubfamily x) : kept F x S ⊆ project x F := by
  refine union_subset ?_ (sdiff_subset.trans (omit_project F x))
  intro U hu
  obtain ⟨hf,hn⟩ := mem_memberSubfamily.mp (hs hu)
  exact mem_project.mpr ⟨hn,Or.inr hf⟩

theorem kept_ac (hac : IsAC F) (hs : S ⊆ F.memberSubfamily x) : IsAC (kept F x S) := by
  intro U hu V hv huv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact link_ac hac x _ (hs hu) _ (hs hv) huv
  · exact ((mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨U,hu,
      mem_filter.mpr ⟨(mem_sdiff.mp hv).1,huv⟩⟩)).elim
  · exact (no_reverse hac (hs hv) (mem_sdiff.mp hu).1 huv).elim
  exact hac _ (omit_sub _ _ (mem_sdiff.mp hu).1) _ (omit_sub _ _ (mem_sdiff.mp hv).1) huv

theorem kept_full (hac : IsAC F) (hs : S ⊆ F.memberSubfamily x)
    (hh : F.memberSubfamily x ⊆ kept F x S) : S = F.memberSubfamily x := by
  refine Subset.antisymm hs ?_
  intro U hu
  exact (mem_union.mp (hh hu)).resolve_right
    (fun he => no_reverse hac hu (mem_sdiff.mp he).1 Subset.rfl)

theorem kept_card (hac : IsAC F) (hs : S ⊆ F.memberSubfamily x) :
    (kept F x S).card + costAt F x S = F.card := by
  have hd : Disjoint S (F.nonMemberSubfamily x \ S.biUnion (extensions F x)) :=
    disjoint_left.mpr fun _ hu hv => no_reverse hac (hs hu) (mem_sdiff.mp hv).1 Subset.rfl
  have := card_sdiff_add_card_eq_card hs
  have := card_sdiff_add_card_eq_card (extensions_sub F x S)
  have := card_memberSubfamily_add_card_nonMemberSubfamily x F
  unfold costAt capacity kept
  rw [card_union_of_disjoint hd]
  omega

theorem cut_identity_faces (ht : Tight d F) (ha : IsAC F) (hs : S ⊆ F.memberSubfamily x) :
    costAt F x S + (kept F x S).card = budget d F x + (uncovered d F x S).card +
      (shadow d (kept F x S)).card := by
  have hh := card_sdiff_add_card_eq_card (shadow_mono (d := d) (kept_sub hs))
  change (uncovered d F x S).card + (shadow d (kept F x S)).card =
    (shadow d (project x F)).card at hh
  rw [add_assoc,hh,shadow_after_project,budget,
    card_memberSubfamily_add_card_nonMemberSubfamily,← ht.equal,add_comm]
  exact kept_card ha hs

end VCShadow.Descent
#print axioms VCShadow.Descent.cut_identity_faces
