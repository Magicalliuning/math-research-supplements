import CriticalCollision
import LocalMass

/-!
# Every link of the paired excess inherits a strict surplus

After fixing any s points of a paired tail, the residual family
is strictly larger than its actual (k-s)-shadow. Lower-dimensional
induction forces shattering at k+1-s, giving that many binary choices
inside the same matching.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F R : Finset (Finset α)}
    {k : ℕ} {U T P : Finset α} {x : α} {f : Finset α → Finset α}

theorem link_size (ha : IsAC R) (P : Finset α) :
    (Lubell.link R P).card = (R.filter (P ⊆ ·)).card := by
  refine card_image_of_injOn ?_
  intro A hA B hB he
  obtain ⟨ha',hpa⟩ := mem_filter.mp hA
  obtain ⟨hb',hpb⟩ := mem_filter.mp hB
  exact ha A ha' B hb' (Lubell.restore hpa (le_of_eq he) hpb)

theorem Critical.link_excess (h : Critical k R) (ha : IsAC R)
    (hp : ∃ A ∈ R, P ⊆ A) (hc : P.card ≤ k) :
    (shadow (k-P.card) (Lubell.link R P)).card < (Lubell.link R P).card := by
  rw [link_size ha]
  have hx := h.through hp
  have hedge (T : Finset α) (ht : T ∈ shadow (k-P.card) (Lubell.link R P)) :
      Disjoint P T ∧ P ∪ T ∈ shadow k R := by
    obtain ⟨htc,A,hA,hta⟩ := mem_shadow.mp ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
    obtain ⟨hf,hpB⟩ := mem_filter.mp hb
    have hd := disjoint_of_subset_right hta disjoint_sdiff
    exact ⟨hd,mem_shadow.mpr ⟨by rw [card_union_of_disjoint hd];omega,B,hf,
      union_subset hpB (hta.trans sdiff_subset)⟩⟩
  refine lt_of_le_of_lt (card_le_card_of_injOn (fun T => P ∪ T) ?_ ?_) hx
  · intro T ht
    exact mem_filter.mpr ⟨(hedge T ht).2,subset_union_left⟩
  intro A ha' B hb he
  have hh := congrArg (fun T => T \ P) he
  change (P ∪ A) \ P = (P ∪ B) \ P at hh
  rwa [union_sdiff_left,union_sdiff_left,sdiff_eq_self_of_disjoint (hedge A ha').1.symm,
    sdiff_eq_self_of_disjoint (hedge B hb).1.symm] at hh

theorem Critical.link_patterns (h : Critical k R) (ha : IsAC R) (hl : Large k R)
    (hs : Below α (k+1)) (hp : ∃ A ∈ R, P ⊆ A) (hc : P.card ≤ k) :
    ∃ T : Finset α, T.card = k-P.card+1 ∧ (Lubell.link R P).Shatters T := by
  have he := h.link_excess ha hp hc
  have hn := card_pos.mp ((Nat.zero_le _).trans_lt he)
  have hL : Large (k-P.card) (Lubell.link R P) := by
    intro U hu
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
    obtain ⟨ha',hpa⟩ := mem_filter.mp hA
    have := hl A ha'
    rw [card_sdiff_of_subset hpa]
    omega
  have hv : ¬ (Lubell.link R P).vcDim ≤ k-P.card := by
    intro hv
    apply he.not_ge
    by_cases h0 : k-P.card = 0
    · rw [h0] at hv ⊢
      exact High.zero_bound hv
    exact (hs _ (by omega) (by omega) _ hn (Lubell.link_ac ha _) hv hL).1
  rw [vc_iff] at hv
  push Not at hv
  obtain ⟨V,hV,hc'⟩ := hv
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show k - P.card+1 ≤ V.card from hc')
  exact ⟨T,htc,hV.mono_right ht⟩

theorem Paired.all_links (h : Paired k F x R f) (ha : IsAC F) (hl : Large (k+1) F)
    (hs : Below α (k+1)) (hp : ∃ A ∈ R, P ⊆ A) (hc : P.card ≤ k) :
    2^(k+1-P.card) ≤ ((F.nonMemberSubfamily x).filter (P ⊆ ·)).card := by
  have hr := (link_ac ha x).subfamily h.tails
  have hL : Large k R := by
    intro A hA
    obtain ⟨hF,hx⟩ := mem_memberSubfamily.mp (h.tails hA)
    have := hl _ hF
    rw [card_insert_of_notMem hx] at this
    omega
  obtain ⟨T,hc',ht⟩ := h.toCritical.link_patterns hr hL hs hp hc
  have hu : T.powerset ⊆ (Lubell.link R P).image (T ∩ ·) := by
    intro S hS
    obtain ⟨A,hA,he⟩ := ht (mem_powerset.mp hS)
    exact mem_image.mpr ⟨A,hA,he⟩
  have hle := (card_le_card hu).trans card_image_le
  rw [card_powerset,hc',link_size hr,show k-P.card+1 = k+1-P.card by omega] at hle
  refine hle.trans (card_le_card_of_injOn f ?_ ?_)
  · intro U hu'
    obtain ⟨hm,hpU⟩ := mem_filter.mp hu'
    obtain ⟨hb,hn,hsub⟩ := mem_extensions.mp (h.target _ hm)
    exact mem_filter.mpr ⟨mem_nonMemberSubfamily.mpr ⟨hb,hn⟩,hpU.trans hsub⟩
  intro U hU V hV he
  exact h.distinct (mem_filter.mp hU).1 (mem_filter.mp hV).1 he

end VCShadow.Descent
#print axioms VCShadow.Descent.Critical.link_patterns
#print axioms VCShadow.Descent.Paired.all_links
