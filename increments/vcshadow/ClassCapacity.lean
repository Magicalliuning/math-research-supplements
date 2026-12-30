import ClassEdges

/-!
# Exact preservation of Hall cut capacity and maximum deficiency

Restrict the search to whole classes on the left. Both optima stay
unchanged. This is a discrete counting proof using class averages.
-/
namespace VCShadow.Hall
open Finset
variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [DecidableEq κ]
    {L S V : Finset α} {R : Finset β} {c : α → ι} {e : β → κ}
    {N : α → Finset β}

def capacity (L : Finset α) (N : α → Finset β) (S : Finset α) :=
  (L \ S).card + (S.biUnion N).card

def deficit (N : α → Finset β) (S : Finset α) :=
  S.card - (S.biUnion N).card

theorem better_cut (hs : S ⊆ L) (hv : V ⊆ L)
    (hh : S.card + (V.biUnion N).card ≤ V.card + (S.biUnion N).card) :
    capacity L N V ≤ capacity L N S ∧ deficit N S ≤ deficit N V := by
  have := card_sdiff_add_card_eq_card hs
  have := card_sdiff_add_card_eq_card hv
  unfold capacity deficit
  omega

theorem Equitable.round (h : Equitable L R N c e) (hs : S ⊆ L) :
    ∃ V, Whole L V c ∧ capacity L N V ≤ capacity L N S ∧ deficit N S ≤ deficit N V := by
  let m := L.card + R.card
  have h1 : L.card ≤ m := by unfold m;omega
  have h2 : R.card ≤ m := by unfold m;omega
  have ht : S.biUnion N ⊆ R := biUnion_subset.mpr fun _ hu => h.inside _ (hs hu)
  let X := level L c (weight m L S c)
  let Y := level R e (weight m R (S.biUnion N) e)
  have hX : (∑ t ∈ range m.factorial, (X t).card) = m.factorial * S.card :=
    levels_sum h1 hs c
  have hY : (∑ t ∈ range m.factorial, (Y t).card) = m.factorial * (S.biUnion N).card :=
    levels_sum h2 ht e
  have hstep (t : ℕ) : (X t).biUnion N ⊆ Y t := by
    intro b hb
    obtain ⟨a,ha,hb'⟩ := mem_biUnion.mp hb
    obtain ⟨haL,hat⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.inside a haL hb',hat.trans_le (h.increasing h1 h2 hs haL hb')⟩
  have hex : ∃ t ∈ range m.factorial, S.card + (Y t).card ≤
      (X t).card + (S.biUnion N).card := by
    by_contra! hn
    have hp := Nat.factorial_pos m
    have hlt := sum_lt_sum_of_nonempty
      (show (range m.factorial).Nonempty from ⟨0,mem_range.mpr hp⟩) hn
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_range,hX,hY] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨t,_,he⟩ := hex
  have hw : Whole L (X t) c := level_whole _ _ _ _
  exact ⟨X t,hw,better_cut hs hw.1
    ((Nat.add_le_add_left (card_le_card (hstep t)) _).trans he)⟩

theorem Equitable.min_cut (h : Equitable L R N c e) :
    ∃ V, Whole L V c ∧ ∀ S ⊆ L, capacity L N V ≤ capacity L N S ∧
      deficit N S ≤ deficit N V := by
  obtain ⟨S,hs,hm⟩ := L.powerset.exists_min_image (capacity L N)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨V,hv,hc,_⟩ := h.round (mem_powerset.mp hs)
  refine ⟨V,hv,?_⟩
  intro U hu
  have hh := hc.trans (hm U (mem_powerset.mpr hu))
  refine ⟨hh,?_⟩
  have := card_sdiff_add_card_eq_card hu
  have := card_sdiff_add_card_eq_card hv.1
  unfold capacity at hh
  unfold deficit
  omega

theorem Equitable.iff_cut (h : Equitable L R N c e) (b : ℕ) :
    (∃ S ⊆ L, capacity L N S ≤ b) ↔
    ∃ V, Whole L V c ∧ capacity L N V ≤ b := by
  constructor
  · rintro ⟨S,hs,hc⟩
    obtain ⟨V,hv,hv',_⟩ := h.round hs
    exact ⟨V,hv,hv'.trans hc⟩
  rintro ⟨V,hv,hh⟩
  exact ⟨V,hv.1,hh⟩

end VCShadow.Hall
#print axioms VCShadow.Hall.Equitable.min_cut
#print axioms VCShadow.Hall.Equitable.iff_cut
