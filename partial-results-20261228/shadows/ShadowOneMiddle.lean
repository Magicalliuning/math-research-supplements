import ShadowMiddleGrowth

/-!
# The shadow conjecture with at most one interior member size

The support Q may be a proper subset of the ground set. All the
ranks from |Q|-d up are permitted, together with any one rank
strictly between d and |Q|-d.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {F : Finset (Finset α)} {Q S : Finset α} {d r : ℕ}

theorem Middle.grow_all (h : Middle d r F Q) (hd : 1 ≤ d)
    (hq : r+d < Q.card) (hbig : ∃ B ∈ F, r < B.card)
    (hs : S ⊆ Q) (hc : S.card ≤ r) :
    ∃ B ∈ F, r < B.card ∧ S ⊆ B := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨B,hb,hl⟩ := hbig
    exact ⟨B,hb,hl,empty_subset _⟩
  | @insert i S hi ih =>
    obtain ⟨hiq,hsq⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hi] at hc
    obtain ⟨B,hb,hbl,hsb⟩ := ih hsq (by omega)
    by_cases hib : i ∈ B
    · exact ⟨B,hb,hbl,insert_subset_iff.mpr ⟨hib,hsb⟩⟩
    obtain ⟨E,hse,heb,hec⟩ := exists_subsuperset_card_eq hsb
      (by omega : S.card ≤ r) (by omega)
    have hie : i ∉ E := fun he => hib (heb he)
    have he : E ∈ shadow r F := mem_shadow.mpr ⟨hec,B,hb,heb⟩
    have hn : E ∉ F := by
      intro hem
      rw [h.ac _ hem _ hb heb] at hec
      omega
    obtain ⟨C,hC,heC⟩ := h.grow hd hq he hn (mem_sdiff.mpr ⟨hiq,hie⟩)
    have hlt := card_le_card heC
    rw [card_insert_of_notMem hie,hec] at hlt
    exact ⟨C,hC,hlt,(insert_subset_insert i hse).trans heC⟩

theorem Middle.rigid (h : Middle d r F Q) (hd : 1 ≤ d) (hq : r+d < Q.card)
    (hmin : ∃ A ∈ F, A.card = r) : ∀ B ∈ F, B.card = r := by
  intro B hb
  by_contra hn
  have hlt : r < B.card := lt_of_le_of_ne (h.lower _ hb) (Ne.symm hn)
  obtain ⟨A,ha,hac⟩ := hmin
  obtain ⟨C,hc,hl,hac'⟩ := h.grow_all hd hq ⟨B,hb,hlt⟩ (h.supp _ ha) hac.le
  rw [h.ac _ ha _ hc hac'] at hac
  exact hl.ne hac.symm

theorem one_middle_shadow (hs : ∀ A ∈ F, A ⊆ Q)
    (hlevels : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (Q \ B).card ≤ d)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  obtain ⟨A,ha,hmin⟩ := F.exists_min_image card hne
  by_cases hq : A.card + d < Q.card
  · refine ⟨mixed_upper_bound hs hlevels hac hsize hvc, ?_, layer_eq_card⟩
    intro he
    have h : Middle d A.card F Q :=
      ⟨hac,hvc,hsize A ha,hmin,hs,hlevels A ha,he⟩
    exact (uniform_shadow hd hne hac hvc hsize (h.rigid hd hq ⟨A,ha,rfl⟩)).2.mp he
  · refine mixed_upper_shadow hs ?_ hd hne hac hvc hsize
    intro U hu B hb hlt
    have h0 := hmin U hu
    rw [card_sdiff_of_subset (hs B hb)]
    omega

theorem one_interior_rank (hs : ∀ A ∈ F, A ⊆ Q)
    (hinterior : ∀ A ∈ F, A.card + d < Q.card → A.card = r)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine one_middle_shadow hs ?_ hd hne hac hvc hsize
  intro A ha B hb hlt
  rw [card_sdiff_of_subset (hs B hb)]
  by_contra! hn
  have h1 := hinterior A ha (by omega)
  have h2 := hinterior B hb (by omega)
  omega

theorem counter_two_middle (hs : ∀ A ∈ F, A ⊆ Q)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ A ∈ F, ∃ B ∈ F, d < A.card ∧ A.card < B.card ∧ B.card + d < Q.card := by
  by_contra! h
  have hlev : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (Q \ B).card ≤ d := by
    intro A ha B hb hlt
    have h' := h A ha B hb (hsize A ha) hlt
    rw [card_sdiff_of_subset (hs B hb)]
    omega
  obtain ⟨hle,he⟩ := one_middle_shadow hs hlev hd hne hac hvc hsize
  exact hn (he.mp (le_antisymm hle hbad))

end VCShadow
