import WidthSharp

/-!
# Strict Hall inequalities at each used point

Join a positive tail U at x to every negative row B containing U.
For any selection of positive tails, add all non-neighboring negative
rows. The resulting antichain is inside the one-coordinate projection.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P S : Finset (Finset α)}
    {x : α} {U V B : Finset α} {d : ℕ}

open Classical in
noncomputable def extensions (F : Finset (Finset α)) (x : α) (U : Finset α) :=
  (F.nonMemberSubfamily x).filter (U ⊆ ·)

theorem mem_extensions : B ∈ extensions F x U ↔ B ∈ F ∧ x ∉ B ∧ U ⊆ B := by
  classical
  rw [extensions,mem_filter,mem_nonMemberSubfamily,and_assoc]

theorem extensions_sub (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :
    S.biUnion (extensions F x) ⊆ F.nonMemberSubfamily x := by
  intro V hv
  obtain ⟨U,_,he⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp he).1

theorem no_reverse (hac : IsAC F) (hu : U ∈ F.memberSubfamily x)
    (hb : B ∈ F.nonMemberSubfamily x) (hs : B ⊆ U) : False := by
  obtain ⟨hf,hn⟩ := mem_nonMemberSubfamily.mp hb
  have he := hac B hf _ (mem_memberSubfamily.mp hu).1 (hs.trans (subset_insert x U))
  exact hn (he.symm ▸ mem_insert_self _ _)

theorem projection_antichain (hac : IsAC F) (hs : S ⊆ F.memberSubfamily x) :
    ∃ C ⊆ project x F, IsAC C ∧
      C.card + (S.biUnion (extensions F x)).card =
        S.card + (F.nonMemberSubfamily x).card := by
  let R := F.nonMemberSubfamily x \ S.biUnion (extensions F x)
  have hr : R ⊆ F.nonMemberSubfamily x := sdiff_subset
  have hh (U : Finset α) (hu : U ∈ S) (B : Finset α) (hb : B ∈ R)
      (hub : U ⊆ B) : False :=
    (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨hr hb,hub⟩⟩)
  have hd : Disjoint S R := disjoint_left.mpr fun U hu hr' => hh U hu U hr' Subset.rfl
  have hleft : S ⊆ project x F := by
    intro U hu
    obtain ⟨hU,hx⟩ := mem_memberSubfamily.mp (hs hu)
    exact mem_project.mpr ⟨hx,Or.inr hU⟩
  refine ⟨S ∪ R,union_subset hleft (hr.trans (omit_project F x)),?_,?_⟩
  · intro U hu V hv huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact link_ac hac x _ (hs hu) _ (hs hv) huv
    · exact (hh _ hu _ hv huv).elim
    · exact (no_reverse hac (hs hv) (hr hu) huv).elim
    exact hac _ (omit_sub _ _ (hr hu)) _ (omit_sub _ _ (hr hv)) huv
  rw [card_union_of_disjoint hd,add_assoc,card_sdiff_add_card_eq_card (extensions_sub F x S)]

def Demand (d : ℕ) (F : Finset (Finset α)) (x : α) : Prop :=
  ∀ S ⊆ F.memberSubfamily x,
    S.card + ((shadow d F).memberSubfamily x).card <
      (F.memberSubfamily x).card + (S.biUnion (extensions F x)).card

theorem Least.demand [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F) :
    Demand d F x := by
  intro T ht
  obtain ⟨C,hc,ha,he⟩ := projection_antichain h.ac ht
  have hh := h.width_strict hx hc ha
  rw [shadow_after_project] at hh
  have := card_memberSubfamily_add_card_nonMemberSubfamily x F
  have := card_memberSubfamily_add_card_nonMemberSubfamily x (shadow d F)
  have := h.tight.equal
  omega

end VCShadow.Descent
#print axioms VCShadow.Descent.projection_antichain
#print axioms VCShadow.Descent.Least.demand
