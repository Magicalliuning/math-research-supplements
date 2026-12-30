import FiveSpokes

/-! Variation in the members avoiding a vertex of degree five. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {D F G : Finset (Finset α)} {t z w i : α} {W : Finset α}

theorem varying_project_subset (z : α) (F : Finset (Finset α)) :
    varying (project z F) ⊆ (varying F).erase z := by
  intro x hx
  obtain ⟨⟨A,hA,hxA⟩,B,hB,hxB⟩ := varying_iff.mp hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
  obtain ⟨hxz,hxa⟩ := mem_erase.mp hxA
  exact mem_erase.mpr ⟨hxz,varying_iff.mpr
    ⟨⟨A,ha,hxa⟩,B,hb,fun hh => hxB (mem_erase.mpr ⟨hxz,hh⟩)⟩⟩

theorem all_varying_bound (F : Finset (Finset α)) :
    F.card ≤ 2^(varying F).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun A => A ∩ varying F) (fun _ _ =>
    mem_powerset.mpr inter_subset_right) ?_
  intro A ha B hb he
  change A ∩ varying F = B ∩ varying F at he
  ext x
  constructor
  · intro h
    by_contra hn
    have hx := varying_iff.mpr ⟨⟨A,ha,h⟩,B,hb,hn⟩
    exact hn (mem_inter.mp (show x ∈ B ∩ varying F by rw [← he];exact mem_inter.mpr ⟨h,hx⟩)).1
  intro h
  by_contra hn
  have hx := varying_iff.mpr ⟨⟨B,hb,h⟩,A,ha,hn⟩
  exact hn (mem_inter.mp (show x ∈ A ∩ varying F by rw [he];exact mem_inter.mpr ⟨h,hx⟩)).1

theorem ac_varying_three (ha : IsAC F) (hn : 3 ≤ F.card) : 3 ≤ (varying F).card := by
  have hh := ac_card_le_shatter_sperner ha (Subset.rfl : usedPoints F ⊆ usedPoints F)
  let S := (usedPoints F).filter fun i => F.Shatters {i}
  have hsu : S ⊆ varying F := by
    intro i hi
    obtain ⟨hu,hsh⟩ := mem_filter.mp hi
    obtain ⟨A,hA,he⟩ := hsh (empty_subset _)
    exact varying_iff.mpr ⟨mem_used.mp hu,A,hA,fun hin =>
      notMem_empty _ (he ▸ mem_inter.mpr ⟨mem_singleton_self _,hin⟩)⟩
  change F.card ≤ S.card.choose (S.card/2) at hh
  by_contra! hlt
  have hle := (card_le_card hsu).trans (show (varying F).card ≤ 2 by omega)
  have hch := (Nat.choose_le_choose (S.card/2) hle).trans (Nat.choose_le_middle _ 2)
  have h2 : Nat.choose 2 (2/2) = 2 := by decide
  omega

theorem twins_projection_cost (ha : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) (hs : F ⊆ G) (z w : α) :
    (twins z w F).card ≤ (nbr w (project z G)).card := by
  have hle := one_bound (twins_ac ha z w) (double_vc (d := 1) (project_vc hv z) w)
    (fun R hr => card_pos.mp (lt_of_lt_of_le (by decide) (twins_large ha hl z w R hr)))
  refine hle.trans (card_le_card ?_)
  intro i hi
  have hh := mem_inter.mp (twins_support ha z w hi)
  obtain ⟨hiw,A,hA,hwA,hiA⟩ := mem_nbr.mp hh.2
  have hwz : w ≠ z := by
    obtain ⟨R,hR,_⟩ := mem_used.mp hi
    exact ((twins_iff ha).mp hR).2.2.2.2.symm
  exact nbr_project.mpr ⟨mem_nbr.mpr ⟨hiw,A,hs hA,hwA,hiA⟩,hwz,(mem_nbr.mp hh.1).1⟩

theorem FiveSpokes.off_outside (h : FiveSpokes D t W) (hz : z ∉ W) (hw : w ∉ W)
    (huse : z ∈ usedPoints (D.nonMemberSubfamily t)) :
    5 ≤ (cut z w (D.nonMemberSubfamily t)).card := by
  let A := D.memberSubfamily t
  let C := D.nonMemberSubfamily t
  let P := project t D
  have hc : IsAC C := h.ac.subfamily (omit_sub D t)
  have hl : Large 2 C := h.large.subfamily (omit_sub D t)
  have hs : C ⊆ P := omit_project D t
  have ha : A ⊆ cut z w P := by
    intro R hr
    have hrW : R ⊆ W := (in_used hr).trans h.link_support.subset
    have hP : R ∈ P := mem_project.mpr
      ⟨(mem_memberSubfamily.mp hr).2,Or.inr (mem_memberSubfamily.mp hr).1⟩
    exact mem_project.mpr ⟨fun hin => hw (hrW hin),Or.inl
      (mem_project.mpr ⟨fun hin => hz (hrW hin),Or.inl hP⟩)⟩
  have hcost := twins_projection_cost hc (subfamily_vc h.vc (omit_sub D t)) hl hs z w
  have hdegree : 2 ≤ (nbr z P).card := by
    obtain ⟨B,hB,hzB⟩ := mem_used.mp huse
    have hsub : B.erase z ⊆ nbr z P := fun i hi =>
      mem_nbr.mpr ⟨(mem_erase.mp hi).1,B,hs hB,hzB,(mem_erase.mp hi).2⟩
    have := hl B hB
    have := card_erase_add_one hzB
    exact (show 2 ≤ (B.erase z).card by omega).trans (card_le_card hsub)
  have hle : A.card ≤ (shadow 2 (cut z w P)).card :=
    h.link_bound.trans (card_le_card (shadow_mono ha))
  have h1 : (nbr t D).card + (shadow 2 P).card = (shadow 2 D).card := pair_count t D
  have h2 := pair_count z P
  have h3 : (nbr w (project z P)).card + (shadow 2 (cut z w P)).card =
      (shadow 2 (project z P)).card := pair_count _ _
  have h4 : A.card + C.card = D.card := card_memberSubfamily_add_card_nonMemberSubfamily t D
  have h5 := cut_identity hc z w
  have := (congrArg card h.neighbors).trans h.size
  have := h.gap
  change 5 ≤ (cut z w C).card
  omega

theorem FiveSpokes.off_varies (h : FiveSpokes D t W) (hz : z ∉ W) (hw : w ∉ W)
    (hu : usedPoints (D.nonMemberSubfamily t) ⊆ insert z (insert w W)) :
    3 ≤ (W ∩ varying (D.nonMemberSubfamily t)).card := by
  let C := D.nonMemberSubfamily t
  by_cases hsub : usedPoints C ⊆ W
  · have hs : varying C ⊆ W := (filter_subset _ _).trans hsub
    change 3 ≤ (W ∩ varying C).card
    rw [inter_eq_right.mpr hs]
    exact ac_varying_three (h.ac.subfamily (omit_sub D t)) h.off_count
  have h5 : 5 ≤ (cut z w C).card := by
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hsub
    obtain ⟨hiC,hiW⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp (hu hiC) with rfl | hi'
    · exact h.off_outside hz hw hiC
    have he := (mem_insert.mp hi').resolve_right hiW
    subst i
    rw [cut_commute]
    exact h.off_outside hw hz hiC
  have hvar : varying (cut z w C) ⊆ W ∩ varying C := by
    intro i hi
    obtain ⟨hiw,hi'⟩ := mem_erase.mp (varying_project_subset w (project z C) hi)
    obtain ⟨hiz,hiv⟩ := mem_erase.mp (varying_project_subset z C hi')
    have hiu := hu (mem_filter.mp hiv).1
    exact mem_inter.mpr ⟨(mem_insert.mp ((mem_insert.mp hiu).resolve_left hiz)).resolve_left hiw,hiv⟩
  have hh := card_le_card hvar
  change 3 ≤ (W ∩ varying C).card
  by_contra! hn
  have hle := all_varying_bound (cut z w C)
  have h2 : (varying (cut z w C)).card ≤ 2 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h2
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.FiveSpokes.off_varies
