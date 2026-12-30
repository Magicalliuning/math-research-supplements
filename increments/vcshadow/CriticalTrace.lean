import CriticalFaces

/-!
# Traces forced by the two disjoint sides of the matching

Every minimal excess on the positive tails shatters d points. At a
missing negative trace P all possible targets must gain a point of
the test. The actual matching supplies distinct targets even after
restricting to any prescribed positive pattern within the test.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F R : Finset (Finset α)}
    {k : ℕ} {U T P : Finset α} {x : α} {f : Finset α → Finset α}

theorem Paired.shattered (h : Paired k F x R f) (ha : IsAC F)
    (hl : Large (k+1) F) (hs : SolvesAt α k) :
    ∃ T : Finset α, x ∉ T ∧ T.card = k+1 ∧ R.Shatters T := by
  have hlo : Large k R := by
    intro A ha'
    obtain ⟨hf,hx⟩ := mem_memberSubfamily.mp (h.tails ha')
    have := hl _ hf
    rw [card_insert_of_notMem hx] at this
    omega
  have hn : ¬ R.vcDim ≤ k := fun hv =>
    h.excess.not_ge (hs R h.toCritical.nonempty ((link_ac ha x).subfamily h.tails) hv hlo).1
  rw [vc_iff] at hn
  push Not at hn
  obtain ⟨S,hS,hc⟩ := hn
  obtain ⟨B,hb,hsb⟩ := hS.exists_superset
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show k+1 ≤ S.card from hc)
  exact ⟨T,fun hh => (mem_memberSubfamily.mp (h.tails hb)).2 (hsb (ht hh)),he,
    hS.mono_right ht⟩

theorem Paired.forced (h : Paired k F x R f) (hv : F.vcDim ≤ k+1)
    (hn : x ∉ T) (hc : T.card = k+1) (ht : R.Shatters T) :
    ∃ P ⊂ T, Absent F x T P ∧ ∀ U ∈ R, T ∩ U = P →
       ∀ B ∈ extensions F x U, T ∩ U ⊂ T ∩ B := by
  obtain ⟨P,hp,ha⟩ := missing_side hv hn hc (ht.mono_left h.tails)
  have grow (A : Finset α) (he : T ∩ A = P) (B : Finset α)
      (hb : B ∈ extensions F x A) : T ∩ A ⊂ T ∩ B := by
    obtain ⟨hf,hx,hs⟩ := mem_extensions.mp hb
    exact ssubset_of_subset_of_ne (inter_subset_inter Subset.rfl hs)
      (fun h' => ha B hf hx (h'.symm.trans he))
  obtain ⟨U,hU,he⟩ := ht hp
  have hlt := grow U he _ (h.target _ hU)
  exact ⟨P,⟨hp,fun hh => hlt.2 (inter_subset_left.trans (hh.trans he.symm.subset))⟩,
    ha,fun V _ => grow V⟩

theorem Paired.target_count (h : Paired k F x R f) (ht : R.Shatters T) (hp : P ⊆ T)
    (ha : Absent F x T P) :
    2^(T.card-P.card) ≤ ((F.nonMemberSubfamily x).filter
      (fun B => P ⊂ T ∩ B)).card := by
  let G := R.filter (P ⊆ ·)
  have hc : (T \ P).powerset ⊆ G.image (fun A => (T ∩ A) \ P) := by
    intro S hs
    have hsp := mem_powerset.mp hs
    obtain ⟨U,hu,he⟩ := ht (union_subset hp (hsp.trans sdiff_subset))
    have hpu := subset_union_left.trans (he.symm.subset.trans inter_subset_right)
    exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,hpu⟩,by
      rw [he,union_sdiff_left,sdiff_eq_self_of_disjoint (subset_sdiff.mp hsp).2]⟩
  have hle := (card_le_card hc).trans card_image_le
  rw [card_powerset,card_sdiff_of_subset hp] at hle
  refine hle.trans (card_le_card_of_injOn f ?_ ?_)
  · intro A hA
    obtain ⟨hu,hpu⟩ := mem_filter.mp hA
    obtain ⟨hb,hx,hsub⟩ := mem_extensions.mp (h.target _ hu)
    exact mem_filter.mpr ⟨mem_nonMemberSubfamily.mpr ⟨hb,hx⟩,
      ssubset_of_subset_of_ne (subset_inter hp (hpu.trans hsub)) (ha _ hb hx).symm⟩
  intro A ha' B hb' he
  exact h.distinct (mem_filter.mp ha').1 (mem_filter.mp hb').1 he

end VCShadow.Descent
#print axioms VCShadow.Descent.Paired.shattered
#print axioms VCShadow.Descent.Paired.target_count
