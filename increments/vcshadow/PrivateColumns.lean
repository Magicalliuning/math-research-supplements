import RootedColumns

/-! Charging each nonsingleton assigned column to a different unused index. -/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {R Q A B C : Finset α} {i j : α} {f : Finset α → α}

def Leaves (F : Finset (Finset α)) (R : Finset α) (f : Finset α → α) :=
  (F.erase R).filter fun A => col F R (f A) = {A}

def Internal (F : Finset (Finset α)) (R : Finset α) (f : Finset α → α) :=
  F.erase R \ Leaves F R f

def Unused (F : Finset (Finset α)) (R Q : Finset α) (f : Finset α → α) :=
  Q \ (F.erase R).image f

structure Charge (F : Finset (Finset α)) (R : Finset α) (f : Finset α → α)
    (A : Finset α) (i : α) : Prop where
  nonempty : (col F R i).Nonempty
  below : col F R i ⊂ col F R (f A)
  minimal : ∀ C ∈ F.erase R, col F R i ⊂ col F R (f C) →
    col F R (f A) ⊆ col F R (f C)

theorem Assignment.separate (h : Assignment F R Q f) (ha : A ∈ F.erase R)
    (hb : B ∈ F.erase R) (hne : B ≠ A) (hba : B ∈ col F R (f A)) :
    ∃ i ∈ Q, i ≠ f B ∧ B ∈ col F R i ∧ A ∉ col F R i := by
  have hA := (mem_erase.mp ha).2
  have hB := (mem_erase.mp hb).2
  have hex : ∃ i ∈ Q, i ≠ f B ∧ ¬ (i ∈ A ↔ i ∈ B) := by
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun hs => hne (h.ac _ hA _ hB hs).symm)
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (fun hs => hne (h.ac _ hB _ hA hs))
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
    by_cases he : i = f B
    · exact ⟨j,h.supp _ hB hjb,fun he' => hja ((he.trans he'.symm) ▸ hia),
        fun hh => hja (hh.mpr hjb)⟩
    · exact ⟨i,h.supp _ hA hia,he,fun hh => hib (hh.mp hia)⟩
  obtain ⟨i,hi,hn,hd⟩ := hex
  have hna : A ∉ col F R i := by
    intro h1
    have h2 := h.least A ha i hi h1 hba
    exact hd (by
      have hp := (mem_col.mp h1).2
      have hq := (mem_col.mp h2).2
      exact (show ∀ a b c : Prop, ¬(a ↔ c) → ¬(b ↔ c) → (a ↔ b) from
        by intros; tauto) _ _ _ hp hq)
  have heq : i ∈ A ↔ i ∈ R := by_contradiction fun hne' => hna (mem_col.mpr ⟨hA,hne'⟩)
  exact ⟨i,hi,hn,mem_col.mpr ⟨hB,fun he => hd (heq.trans he.symm)⟩,hna⟩

theorem Assignment.charge (h : Assignment F R Q f) (ha : A ∈ Internal F R f) :
    ∃ i ∈ Unused F R Q f, Charge F R f A i := by
  classical
  obtain ⟨ha',hn⟩ := mem_sdiff.mp ha
  let V := (col F R (f A)).erase A
  have hv : V.Nonempty := by
    by_contra hno
    apply hn
    refine mem_filter.mpr ⟨ha',Subset.antisymm ?_ (singleton_subset_iff.mpr (h.owns A ha'))⟩
    intro B hb
    exact mem_singleton.mpr (by_contradiction fun hne => hno ⟨B,mem_erase.mpr ⟨hne,hb⟩⟩)
  obtain ⟨B,hb,hmax⟩ := V.exists_max_image (fun C => (col F R (f C)).card) hv
  obtain ⟨hne,hba⟩ := mem_erase.mp hb
  have hbr : B ∈ F.erase R := mem_erase.mpr ⟨fun he =>
    (mem_col.mp hba).2 (by rw [he]),(mem_col.mp hba).1⟩
  obtain ⟨i,hi,hiB,hbi,hai⟩ := h.separate ha' hbr hne hba
  have hsub : col F R i ⊂ col F R (f A) := by
    refine ⟨(comparable h.vc h.root hbi hba).resolve_right
      (fun hh => hai (hh (h.owns A ha'))),fun hh => hai (hh (h.owns A ha'))⟩
  have hmin := h.least B hbr i hi hbi
  have hio : i ∉ (F.erase R).image f := by
    intro hh
    obtain ⟨C,hc,hfc⟩ := mem_image.mp hh
    have hci : C ∈ col F R i := hfc ▸ h.owns C hc
    have hcv : C ∈ V := mem_erase.mpr ⟨fun e => hai (e ▸ hci),hsub.1 hci⟩
    have hcb : col F R (f C) = col F R (f B) := by
      refine (eq_of_subset_of_card_le ?_ (hmax C hcv)).symm
      rwa [hfc]
    have he := h.distinguish hc hbr (by rw [hcb]; exact h.owns _ hbr)
      (by rw [← hcb]; exact h.owns _ hc)
    exact hiB (hfc.symm.trans (congrArg f he))
  refine ⟨i,mem_sdiff.mpr ⟨hi,hio⟩,⟨B,hbi⟩,hsub,?_⟩
  intro C hc hlt
  rcases comparable h.vc h.root hba (hlt.1 hbi) with hs | hs
  · exact hs
  by_cases he : C = A
  · subst C;exact Subset.rfl
  have hcv : C ∈ V := mem_erase.mpr ⟨he,hs (h.owns C hc)⟩
  have h1 := card_le_card hmin
  have h2 := card_lt_card hlt
  have h3 := hmax C hcv
  omega

theorem Assignment.many_leaves (h : Assignment F R Q f) :
    2 * F.card ≤ Q.card + (Leaves F R f).card + 2 := by
  classical
  have hi : (Internal F R f).card ≤ (Unused F R Q f).card := by
    apply card_le_card_of_injOn (fun A => if ha : A ∈ Internal F R f
      then Classical.choose (h.charge ha) else f A)
    · intro A ha
      change A ∈ Internal F R f at ha
      simp only [dif_pos ha]
      exact (Classical.choose_spec (h.charge ha)).1
    · intro A ha B hb he
      change A ∈ Internal F R f at ha
      change B ∈ Internal F R f at hb
      simp only [dif_pos ha,dif_pos hb] at he
      have h1 := (Classical.choose_spec (h.charge ha)).2
      have h2 := (Classical.choose_spec (h.charge hb)).2
      rw [← he] at h2
      have ha' := (mem_sdiff.mp ha).1
      have hb' := (mem_sdiff.mp hb).1
      exact h.distinguish ha' hb' (h2.minimal A ha' h1.below (h.owns _ hb'))
        (h1.minimal B hb' h2.below (h.owns _ ha'))
  have him : (F.erase R).image f ⊆ Q := by
    intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact h.index _ ha
  have h1 : (Unused F R Q f).card + ((F.erase R).image f).card = Q.card :=
    card_sdiff_add_card_eq_card him
  rw [card_image_of_injOn h.inj] at h1
  have h2 : (Internal F R f).card + (Leaves F R f).card = (F.erase R).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h3 := card_erase_add_one h.root
  omega

end VCShadow.Columns
#print axioms VCShadow.Columns.Assignment.many_leaves
