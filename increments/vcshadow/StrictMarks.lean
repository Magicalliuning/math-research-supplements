import MarkedExtremal
import ControlProof

/-! A double section supplies the extra unit after all penultimate marks. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
  {d : ℕ} {F : Finset (Finset α)} {x y : α}

theorem strict_marked_cut (hd : 3 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hne : (twins x y F).Nonempty) :
    (cut x y F).card + (unpaidTop d F x y).card < (lowFaces d (cut x y F)).card := by
  have hp := project_vc (project_vc hv x) y
  have hm := unpaid_marks (by omega) hac hl x y
  have hsize (A : Finset α) (ha : A ∈ cut x y F) : d-1 ≤ A.card := by
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have h1 := hl _ hb
    have h2 := Control.drop_bounds x B
    have h3 := Control.drop_bounds y (B.erase x)
    omega
  apply lt_of_le_of_ne (face_marks_bound hp hm)
  intro he
  have h : Paid d (cut x y F) (unpaidTop d F x y) := ⟨hm,hp,he⟩
  obtain ⟨R,hr⟩ := hne
  obtain ⟨hx,hy,hx',_,_⟩ := (twins_iff hac).mp hr
  have hc := hl _ hx'
  rw [card_insert_of_notMem hx] at hc
  have hmem : R ∈ cut x y F := mem_project.mpr ⟨hy,Or.inl (mem_project.mpr ⟨hx,Or.inr hx'⟩)⟩
  have hcl : ClearOf (unpaidTop d F x y) R := by
    intro S hs hsr
    have hrf := unpaid_lift (by omega) hs hmem hsr
    exact hx ((hac R hrf _ hx' (subset_insert _ _)).symm ▸ mem_insert_self _ _)
  exact twin_no_cube hac hr hd (h.clean_through hsize hmem hcl (by omega))

theorem strict_allowance (hd : 3 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (hne : (twins x y F).Nonempty) :
    (cut x y F).card < (cut x y (shadow d F)).card + (allowance d F x y).card := by
  let P := cut x y F
  let D := cut x y (shadow d F)
  let M := unpaidTop d F x y
  let E := allowance d F x y
  have hlt : P.card + M.card < (lowFaces d P).card := strict_marked_cut hd hac hv hl hne
  have hs : lowFaces d P ⊆ (D ∪ E) ∪ M := by
    intro T ht
    obtain ⟨hc,hh⟩ := low_iff.mp ht
    by_cases h : T ∈ D
    · exact mem_union_left _ (mem_union_left _ h)
    rcases hc.eq_or_lt with he | he
    · exact (h (projected_face (mem_shadow.mpr ⟨he,hh⟩))).elim
    by_cases hz : T.card = d-1
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_shadow.mpr ⟨hz,hh⟩,h⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨low_iff.mpr ⟨by omega,hh⟩,h⟩))
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le D E
  change P.card < D.card + E.card
  omega

theorem through_pair_exact_cut (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hp : ThroughPair F x y) (hne : (twins x y F).Nonempty) :
    (cut x y F).card ≤ (cut x y (shadow 3 F)).card := by
  have hsub : allowance 3 F x y ⊆ {∅} := by
    intro T ht
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
    obtain ⟨hc,A,ha,hsa⟩ := low_iff.mp ht'
    rcases T.eq_empty_or_nonempty with he | hne
    · exact mem_singleton.mpr he
    have := card_pos.mpr hne
    obtain ⟨z,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
    have hh := singleton_subset_iff.mp hsa
    simp only [mem_erase] at hh
    obtain ⟨hzy,hzx,hzb⟩ := hh
    obtain ⟨C,hC,hxc,hyc,hzc⟩ := hp.2 z (mem_used.mpr ⟨B,hb,hzb⟩) hzx hzy
    have hxy := (mem_nbr.mp hp.1).1
    have hnx : x ∉ ({y,z} : Finset α) := by simp [hxy.symm,hzx.symm]
    exfalso
    apply hn
    exact in_cut.mpr ⟨{x,y,z},mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hnx,card_pair hzy.symm],C,hC,insert_subset_iff.mpr ⟨hxc,insert_subset_iff.mpr ⟨hyc,singleton_subset_iff.mpr hzc⟩⟩⟩,
      by rw [erase_insert hnx,erase_insert (show y ∉ ({z} : Finset α) by simp [hzy.symm])]⟩
  have := card_le_card hsub
  rw [card_singleton] at this
  have := strict_allowance (by decide) hac hv hl hne
  omega

theorem residual_no_full_pair (h : ResidualFamily 3 F) : ¬ ThroughPair F x y := by
  intro hp
  have hdef := through_pair_defect h hp
  have hle := through_pair_exact_cut h.ac h.vc h.large hp hdef.1
  have he := hdef.2.2.2.2.2.2.1
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.strict_marked_cut
#print axioms VCShadow.Sections.strict_allowance
#print axioms VCShadow.Sections.residual_no_full_pair
