import OrientedPetals

/-!
# Two successive exchange families in dimension three

When the missing triples have pair degrees at most t, each ordered pair
of distinct points has a first double section whose pair shadow has
complement degree at most 3t. A further exchange across any edge of that
shadow yields a VC-one antichain within 7t+4 of the original support size.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {U : Finset α} {t : ℕ} {x y z w : α}

/-- A potential violation before taking any subfamily. This keeps
the bound on missing triples on the original support. -/
structure Failure3 (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  ac : IsAC F
  vc : F.vcDim ≤ 3
  large : Large 3 F
  bad : (shadow 3 F).card ≤ F.card
  not_layer : ¬ Layer 3 F

theorem ofResidual (h : ResidualFamily 3 F) : Failure3 F :=
  ⟨h.tight.nonempty,h.ac,h.vc,h.large,h.tight.equal.ge,h.not_layer⟩

def HoleCap (F : Finset (Finset α)) (t : ℕ) : Prop :=
  ∀ x ∈ usedPoints F, ∀ y ∈ usedPoints F, x ≠ y → (missingLink F x y).card ≤ t

theorem allowance_three (hxy : x ≠ y) :
    (allowance 3 F x y).card ≤ (missingLink F x y).card + 1 := by
  have hs : allowance 3 F x y ⊆
      insert ∅ ((missingLink F x y).image (fun i => ({i} : Finset α))) := by
    intro T ht
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
    obtain ⟨hc,A,ha,hsa⟩ := low_iff.mp ht'
    rcases T.eq_empty_or_nonempty with he | hne
    · exact mem_insert.mpr (Or.inl he)
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have hh := singleton_subset_iff.mp hsa
    simp only [mem_erase] at hh
    obtain ⟨hiy,hix,hib⟩ := hh
    refine mem_insert_of_mem (mem_image_of_mem _ (in_missing.mpr
      ⟨in_used hb hib,hix,hiy,(hole_iff hxy hix hiy).mpr ?_⟩))
    intro hmem
    have hnx : x ∉ ({y,i} : Finset α) := by simp [hxy,hix.symm]
    exact hn (in_cut.mpr ⟨{x,y,i},hmem,by
      rw [erase_insert hnx,erase_insert (show y ∉ ({i} : Finset α) by simp [hiy.symm])]⟩)
  exact ((card_le_card hs).trans (card_insert_le _ _)).trans (Nat.add_le_add_right card_image_le _)

theorem rest_count (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F)
    (hxy : x ≠ y) : (rest x y F).card + 2 = (usedPoints F).card := by
  unfold rest
  have h1 := card_erase_add_one hx
  have h2 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,hy⟩)
  omega

theorem HoleCap.exchange (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F)
    (hxy : x ≠ y) (a : α) (ha : a ∈ rest x y F) :
    (absentNbr (twins x y (shadow 3 F)) (rest x y F) a).card ≤ 2*t := by
  obtain ⟨haq,hax,hay⟩ := pair_rest_iff.mp ha
  have h1 := ht _ hx a haq hax.symm
  have h2 := ht _ hy a haq hay.symm
  exact (card_le_card (exchange_misses hxy ha)).trans
    ((card_union_le _ _).trans (by omega))

theorem small_transfer (hs : shadow 2 G ⊆ F) (hle : F.card ≤ G.card + t)
    (hge : G.card ≤ (shadow 2 G).card)
    (hm : (absentNbr F U x).card ≤ 2*t) :
    (misses G U x).card ≤ 3*t := by
  let J := misses G U x \ absentNbr F U x
  have inj : Set.InjOn (fun i => ({x,i} : Finset α)) J := by
    intro i hi j _ he
    have hn := (mem_misses.mp (mem_sdiff.mp hi).1).2.1
    change ({x,i} : Finset α) = {x,j} at he
    have hh : i ∈ ({x,j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hh).resolve_left hn)
  have hsub : J.image (fun i => ({x,i} : Finset α)) ⊆ F \ shadow 2 G := by
    intro S hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨hiu,hn,hg⟩ := mem_misses.mp h1
    exact mem_sdiff.mpr ⟨by_contradiction (fun hh => h2 (mem_filter.mpr ⟨hiu,hn,hh⟩)),
      fun hh => hg (pair_iff.mpr hh)⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injOn inj] at h1
  have h2 := card_sdiff_add_card_eq_card hs
  have h3 := card_sdiff_add_card_inter (misses G U x) (absentNbr F U x)
  have h4 := card_le_card (show misses G U x ∩ absentNbr F U x ⊆ absentNbr F U x
    from inter_subset_right)
  unfold J at h1
  omega

theorem common_count (hz : z ∈ U) (hw : w ∈ U)
    (hm : ∀ i ∈ U, (misses G U i).card ≤ 3*t) :
    U.card ≤ (common z w G).card + 6*t + 2 := by
  have hs : U ⊆ common z w G ∪ (insert z (misses G U z) ∪ insert w (misses G U w)) := by
    intro i hi
    by_cases hiz : i ∈ insert z (misses G U z)
    · exact mem_union_right _ (mem_union_left _ hiz)
    by_cases hiw : i ∈ insert w (misses G U w)
    · exact mem_union_right _ (mem_union_right _ hiw)
    have help (x : α) (hn : i ∉ insert x (misses G U x)) : i ∈ nbr x G := by
      by_contra hh
      exact hn (mem_insert_of_mem (mem_misses.mpr
        ⟨hi,fun e => hn (mem_insert.mpr (Or.inl e)),hh⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨help _ hiz,help _ hiw⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (insert z (misses G U z)) (insert w (misses G U w))
  have h3 := card_insert_le z (misses G U z)
  have h4 := card_insert_le w (misses G U w)
  have h5 := hm _ hz
  have h6 := hm _ hw
  omega

variable [Fintype α]

theorem direct_first_depth (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hq : 3*t+5 ≤ (usedPoints F).card) :
    (shadow 2 (twins x y F)).card ≤ (twins x y F).card+t ∧
    ∀ a ∈ rest x y F, (misses (twins x y F) (rest x y F) a).card ≤ 3*t := by
  let K := twins x y (shadow 3 F)
  let D := twins x y F
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have h3 := h.bad
  have h4 := (allowance_three (F := F) hxy).trans (Nat.add_le_add_right (ht x hx y hy hxy) 1)
  have hc := rest_count hx hy hxy
  have hsub : shadow 2 D ⊆ K := shadow_twins h.ac x y
  have hne : D.Nonempty := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (rest x y F).card by omega)
    have hi : (rest x y F).card ≤ 2*t+1+K.card := (incident_cost (ht.exchange hx hy hxy a ha)).trans
      (Nat.add_le_add_left (card_filter_le _ _) _)
    have h5 := cut_allowance (by decide) h.ac h.vc h.large x y
    unfold K at hi
    exact card_pos.mp (by unfold D; omega)
  have h5 := strict_allowance (by decide) h.ac h.vc h.large hne
  have hk : K.card ≤ D.card+t := by unfold K D;omega
  have hge := (dimension_two_shadow hne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank h.ac h.large x y)).1
  exact ⟨(card_le_card hsub).trans hk,fun a ha =>
    small_transfer hsub hk hge (ht.exchange hx hy hxy a ha)⟩

theorem direct_second_depth (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hq : 3*t+5 ≤ (usedPoints F).card)
    (hz : z ∈ rest x y F) (hw : w ∈ nbr z (twins x y F)) :
    (usedPoints F).card ≤ (twins z w (twins x y F)).card + (7*t+4) := by
  obtain ⟨h1,h2⟩ := direct_first_depth h ht hx hy hxy hq
  have hwr : w ∈ rest x y F := by
    obtain ⟨_,A,ha,_,hwa⟩ := mem_nbr.mp hw
    obtain ⟨hxa,hya,hm,_⟩ := twins_lift h.ac ha
    exact pair_rest_iff.mpr ⟨in_used hm (mem_insert_of_mem hwa),
      fun e => hxa (e ▸ hwa),fun e => hya (e ▸ hwa)⟩
  have hc := common_count hz hwr h2
  have hsize := rest_count hx hy hxy
  have hslack := pair_slack (twins_ac h.ac x y) (double_vc (project_vc h.vc x) y)
    (twins_rank h.ac h.large x y) hw
  omega

theorem first_depth (h : ResidualFamily 3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hq : 3*t+5 ≤ (usedPoints F).card) :
    (shadow 2 (twins x y F)).card ≤ (twins x y F).card+t ∧
    ∀ a ∈ rest x y F, (misses (twins x y F) (rest x y F) a).card ≤ 3*t :=
  direct_first_depth (ofResidual h) ht hx hy hxy hq

theorem second_depth (h : ResidualFamily 3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hq : 3*t+5 ≤ (usedPoints F).card)
    (hz : z ∈ rest x y F) (hw : w ∈ nbr z (twins x y F)) :
    (usedPoints F).card ≤ (twins z w (twins x y F)).card + (7*t+4) :=
  direct_second_depth (ofResidual h) ht hx hy hxy hq hz hw

end VCShadow.Sections
#print axioms VCShadow.Sections.direct_first_depth
#print axioms VCShadow.Sections.direct_second_depth
