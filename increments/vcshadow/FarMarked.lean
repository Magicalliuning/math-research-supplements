import MissingSingleton

/-!
# A single unit of projection excess in dimension three

First eliminate points whose singleton has no shadow trace. On the
remaining coordinates the missing pairs are simultaneous face marks.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q X Y T : Finset α}

def missingPairs (F : Finset (Finset α)) (Q : Finset α) :=
  shadow 2 (traces Q F) \ traces Q (shadow 3 F)

theorem missing_pair_lift (h : T ∈ missingPairs F Q)
    (hx : X ∈ traces Q F) (htx : T ⊆ X) : X ∈ F := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp h
  have hc := (mem_shadow.mp ht).1
  obtain ⟨_,A,ha,he,_⟩ := trace_extends hx
  have hs : A ⊆ Q := by
    by_contra hh
    have hp := card_pos.mpr (sdiff_nonempty.mpr hh)
    exact hn (complete_trace (htx.trans he.symm.subset) (by omega) (by omega) ha)
  exact ((inter_eq_right.mpr hs).symm.trans he) ▸ ha

theorem missing_pair_marks (hac : IsAC F) (hl : Large 3 F) (Q : Finset α) :
    FaceMarks 3 (traces Q F) (missingPairs F Q) := by
  have hs : missingPairs F Q ⊆ shadow 2 (traces Q F) := sdiff_subset
  refine ⟨(shadow_ac _ _).subfamily hs,?_,fun _ ht => (mem_shadow.mp (hs ht)).2,?_,?_⟩
  · intro T ht
    rw [(mem_shadow.mp (hs ht)).1];decide
  · intro T ht A ha hta he
    have hc := (mem_shadow.mp (hs ht)).1
    have := hl _ (missing_pair_lift ht ha hta)
    rw [he] at hc
    omega
  · intro T ht A ha B hb hta hab
    exact hac _ (missing_pair_lift ht ha hta) _
      (missing_pair_lift ht hb (hta.trans hab)) hab

theorem singletons_paid_three (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 3 F)
    (hpaid : ∀ z ∈ usedPoints (traces Q F), ({z} : Finset α) ∈ traces Q (shadow 3 F)) :
    (traces Q F).card ≤ (traces Q (shadow 3 F)).card + 1 := by
  let P := traces Q F
  let H := traces Q (shadow 3 F)
  let M := missingPairs F Q
  have h1 : P.card + M.card ≤ (lowFaces 3 P).card :=
    face_marks_bound (traces_vc hv Q) (missing_pair_marks hac hl Q)
  have hs : lowFaces 3 P ⊆ insert ∅ (H ∪ M) := by
    intro U hu
    obtain ⟨hc,A,ha,hua⟩ := low_iff.mp hu
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    have := card_pos.mpr hne
    by_cases he : U.card = 1
    · obtain ⟨z,rfl⟩ := card_eq_one.mp he
      exact mem_union_left _ (hpaid z (in_used ha (singleton_subset_iff.mp hua)))
    by_cases ht : U.card = 3
    · exact mem_union_left _ (lift_triple (mem_shadow.mpr ⟨ht,A,ha,hua⟩))
    by_cases hh : U ∈ H
    · exact mem_union_left _ hh
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_shadow.mpr ⟨by omega,A,ha,hua⟩,hh⟩)
  have := (card_le_card hs).trans (card_insert_le _ _)
  have := card_union_le H M
  change P.card ≤ H.card + 1
  omega

theorem far_three_traces [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : CrossDistance 2 F) (Q : Finset α) :
    (traces Q F).card ≤ (traces Q (shadow 3 F)).card + 1 := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases hp : ∀ z ∈ usedPoints (traces Q F), ({z} : Finset α) ∈ traces Q (shadow 3 F)
    · exact singletons_paid_three hac hv hl hp
    push Not at hp
    obtain ⟨z,hz,hn⟩ := hp
    obtain ⟨U,hu,hzu⟩ := mem_used.mp hz
    have hzq := (trace_extends hu).1 hzu
    have h1 := ih _ (erase_ssubset hzq)
    have h2 := missing_singleton_cut hac hv hl hr hn
    have h3 := section_count z (traces Q F)
    have h4 := section_count z (traces Q (shadow 3 F))
    rw [project_traces] at h3 h4
    omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.far_three_traces
