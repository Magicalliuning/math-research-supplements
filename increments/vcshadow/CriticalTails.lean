import CutLossSum

/-!
# An inclusion-minimal excess inside a point matching

The positive tails are chosen among the endpoints of one matching.
Minimality is with respect to their own (d-1)-shadow. In particular
the excess is one and all lower-dimensional links still have excess.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G R : Finset (Finset α)}
    {k : ℕ} {U T : Finset α} {x : α}

structure Critical (k : ℕ) (R : Finset (Finset α)) : Prop where
  excess : (shadow k R).card < R.card
  proper : ∀ G ⊂ R, G.card ≤ (shadow k G).card

structure Paired (k : ℕ) (F : Finset (Finset α)) (x : α)
    (R : Finset (Finset α)) (f : Finset α → Finset α) : Prop extends Critical k R where
  tails : R ⊆ F.memberSubfamily x
  distinct : Set.InjOn f R
  target : ∀ U ∈ R, f U ∈ extensions F x U

theorem critical_sub (hh : (shadow k G).card < G.card) : ∃ R ⊆ G, Critical k R := by
  classical
  let C := G.powerset.filter fun R => (shadow k R).card < R.card
  have hg : G ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hh⟩
  obtain ⟨R,hr,hm⟩ := C.exists_min_image card ⟨G,hg⟩
  obtain ⟨hr',he⟩ := mem_filter.mp hr
  have hsub := mem_powerset.mp hr'
  refine ⟨R,hsub,he,?_⟩
  intro S hS
  by_contra! hlt
  have hmem : S ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (hS.1.trans hsub),hlt⟩
  exact (card_lt_card hS).not_ge (hm S hmem)

theorem Critical.nonempty (h : Critical k R) : R.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt h.excess)

theorem Critical.unit (h : Critical k R) : (shadow k R).card + 1 = R.card := by
  obtain ⟨A,ha⟩ := h.nonempty
  have hh := (h.proper _ (erase_ssubset ha)).trans (card_le_card (shadow_mono (erase_subset A R)))
  have := card_erase_add_one ha
  have := h.excess
  omega

theorem Critical.remove (h : Critical k R) (hg : G ⊆ R) (hn : G.Nonempty) :
    (shadow k R \ shadow k (R \ G)).card < G.card := by
  obtain ⟨A,ha⟩ := hn
  have hp : R \ G ⊂ R := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hg ha))).2 ha⟩
  have := card_sdiff_add_card_eq_card hg
  have := card_sdiff_add_card_eq_card (shadow_mono (d := k) hp.1)
  have := h.proper _ hp
  have := h.excess
  omega

theorem Critical.through (h : Critical k R) (ht : ∃ U ∈ R, T ⊆ U) :
    ((shadow k R).filter fun S => T ⊆ S).card < (R.filter fun U => T ⊆ U).card := by
  obtain ⟨U,hu,htu⟩ := ht
  let G := R.filter fun V => T ⊆ V
  have hh := h.remove (show G ⊆ R from filter_subset _ _) ⟨U,mem_filter.mpr ⟨hu,htu⟩⟩
  refine lt_of_le_of_lt (card_le_card ?_) hh
  intro S hs
  obtain ⟨hm,hts⟩ := mem_filter.mp hs
  refine mem_sdiff.mpr ⟨hm,?_⟩
  intro hh'
  obtain ⟨_,B,hb,hsb⟩ := mem_shadow.mp hh'
  obtain ⟨hbr,hbn⟩ := mem_sdiff.mp hb
  exact hbn (mem_filter.mpr ⟨hbr,hts.trans hsb⟩)

theorem Critical.repeat_face (h : Critical k R) (ht : T ∈ shadow k R) :
    ∃ A ∈ R, ∃ B ∈ R, A ≠ B ∧ T ⊆ A ∧ T ⊆ B := by
  have hh := h.through (mem_shadow.mp ht).2
  have hpos := card_pos.mpr (show ((shadow k R).filter fun S => T ⊆ S).Nonempty from
    ⟨T,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩)
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp
    (show 1 < (R.filter fun W => T ⊆ W).card by omega)
  exact ⟨A,(mem_filter.mp ha).1,B,(mem_filter.mp hb).1,hne,(mem_filter.mp ha).2,
    (mem_filter.mp hb).2⟩

theorem Demand.paired (h : Demand (k+1) F x) : ∃ R f, Paired k F x R f := by
  obtain ⟨G,hg,hc,f,hf,ht⟩ := partial_matching _ _ _ h
  rw [← shadow_after_member] at hc
  obtain ⟨R,hr,hR⟩ := critical_sub ((card_le_card (shadow_mono hg)).trans_lt hc)
  exact ⟨R,f,hR,hr.trans hg,hf.mono (by exact fun _ hh => hr hh),
    fun U hu => ht U (hr hu)⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Demand.paired
#print axioms VCShadow.Descent.Critical.through
