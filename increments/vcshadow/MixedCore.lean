import RankPeeling

/-!
# A necessary subfamily with all points mixed

For two sizes the obstruction consists of two nonempty subfamilies,
one at each rank, with exactly the same union.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {d a b : ℕ} {x : α}

def AllMixed (F : Finset (Finset α)) : Prop :=
  F.Nonempty ∧ ∀ i ∈ usedPoints F, MixedPoint F i

theorem all_mixed_iff (hne : ∀ A ∈ F, A.Nonempty) :
    Peel F ∅ card ↔ ∀ G ⊆ F, ¬ AllMixed G := by
  constructor
  · rintro h G hg ⟨⟨B,hB⟩,hh⟩
    rcases h G hg with hs | ⟨i,hi,_,u,hu⟩
    · obtain ⟨i,hi⟩ := hne B (hg hB)
      obtain ⟨A,ha,C,hc,_,_,hne'⟩ := hh i (in_used hB hi)
      exact hne' (hs A ha C hc)
    obtain ⟨A,ha,C,hc,hia,hic,hne'⟩ := hh i hi
    exact hne' ((hu A ha hia).trans (hu C hc hic).symm)
  intro h G hg
  rcases G.eq_empty_or_nonempty with rfl | hn
  · left
    simp [Solid]
  have hm : ¬ ∀ i ∈ usedPoints G, MixedPoint G i := fun hh => h G hg ⟨hn,hh⟩
  push Not at hm
  obtain ⟨i,hi,hno⟩ := hm
  obtain ⟨A,ha,hia⟩ := mem_used.mp hi
  exact Or.inr ⟨i,hi,notMem_empty _,A.card,fun B hb hib =>
    by_contra fun he => hno ⟨B,hb,A,ha,hib,hia,he⟩⟩

theorem AllMixed.both (h : AllMixed G)
    (hr : ∀ A ∈ G, A.card = a ∨ A.card = b) (hx : x ∈ usedPoints G) :
    ∃ A ∈ G, x ∈ A ∧ A.card = a := by
  obtain ⟨A,ha,B,hb,hxa,hxb,hne⟩ := h.2 x hx
  rcases hr _ ha with he | he
  · exact ⟨A,ha,hxa,he⟩
  exact ⟨B,hb,hxb,(hr _ hb).resolve_right (fun hh => hne (he.trans hh.symm))⟩

theorem AllMixed.same_support (h : AllMixed G)
    (hr : ∀ A ∈ G, A.card = a ∨ A.card = b) :
    usedPoints (G.filter (fun A => A.card = a)) = usedPoints G := by
  refine Subset.antisymm ?_ ?_
  · intro i hi
    obtain ⟨A,ha,hA⟩ := mem_used.mp hi
    exact in_used (mem_filter.mp ha).1 hA
  intro i hi
  obtain ⟨A,ha,hA,hc⟩ := h.both hr hi
  exact in_used (mem_filter.mpr ⟨ha,hc⟩) hA

variable [Fintype α]

theorem failure_all_mixed (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ G ⊆ F, AllMixed G := by
  by_contra! hh
  have hp := (all_mixed_iff (F := F) (fun A ha =>
    card_pos.mp (by have := hl A ha;omega))).mpr hh
  have hs := peel_shadow hd hne hac hv hl hp
  exact hn (hs.2.mp (le_antisymm hs.1 hbad))

theorem equal_support_obstruction (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hr : ∀ A ∈ F, A.card = a ∨ A.card = b)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ L ⊆ F, ∃ U ⊆ F, L.Nonempty ∧ U.Nonempty ∧
      (∀ A ∈ L, A.card = a) ∧ (∀ A ∈ U, A.card = b) ∧ usedPoints L = usedPoints U := by
  obtain ⟨G,hg,hG⟩ := failure_all_mixed hd hne hac hv hl hbad hn
  obtain ⟨A,ha⟩ := hG.1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by have := hl A (hg ha);omega)
  have h1 (B : Finset α) (hb : B ∈ G) := hr B (hg hb)
  have h2 (B : Finset α) (hb : B ∈ G) := (h1 B hb).symm
  obtain ⟨X,hX,_,hx⟩ := hG.both h1 (in_used ha hi)
  obtain ⟨Y,hY,_,hy⟩ := hG.both h2 (in_used ha hi)
  exact ⟨_,(filter_subset _ _).trans hg,_,(filter_subset _ _).trans hg,
    ⟨X,mem_filter.mpr ⟨hX,hx⟩⟩,⟨Y,mem_filter.mpr ⟨hY,hy⟩⟩,
    fun _ hh => (mem_filter.mp hh).2,fun _ hh => (mem_filter.mp hh).2,
    (hG.same_support h1).trans (hG.same_support h2).symm⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.all_mixed_iff
#print axioms VCShadow.FieldProof.failure_all_mixed
#print axioms VCShadow.FieldProof.equal_support_obstruction
