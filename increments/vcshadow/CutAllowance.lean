import MarkedProjection

/-!
# The two-point projection loss is controlled by faces below rank d-1
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : α} {d : ℕ} {S A : Finset α}

def unpaidTop (d : ℕ) (F : Finset (Finset α)) (x y : α) :=
  shadow (d-1) (cut x y F) \ cut x y (shadow d F)

def allowance (d : ℕ) (F : Finset (Finset α)) (x y : α) :=
  lowFaces (d-2) (cut x y F) \ cut x y (shadow d F)

theorem unpaid_lift (hd : 1 ≤ d) (ht : S ∈ unpaidTop d F x y)
    (ha : A ∈ cut x y F) (hs : S ⊆ A) : A ∈ F := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp ht
  have hc := (mem_shadow.mp hm).1
  obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
  have hsb := hs.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hnx : x ∉ S := fun h => notMem_erase x B (mem_erase.mp (hs h)).2
  have hny : y ∉ S := fun h => notMem_erase _ _ (hs h)
  have hx : x ∉ B := by
    intro hh
    apply hn
    exact in_cut.mpr ⟨insert x S,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hnx,hc];omega,B,hb,insert_subset_iff.mpr ⟨hh,hsb⟩⟩,
      by rw [erase_insert hnx,erase_eq_self.mpr hny]⟩
  have hy : y ∉ B := by
    intro hh
    have hxy : x ≠ y := fun he => hx (he.symm ▸ hh)
    apply hn
    exact in_cut.mpr ⟨insert y S,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hny,hc];omega,B,hb,insert_subset_iff.mpr ⟨hh,hsb⟩⟩,
      by rw [erase_eq_self.mpr (show x ∉ insert y S by simp [hxy,hnx]),erase_insert hny]⟩
  rwa [erase_eq_self.mpr hx,erase_eq_self.mpr hy]

theorem unpaid_marks (hd : 1 ≤ d) (hac : IsAC F) (hl : Large d F) (x y : α) :
    FaceMarks d (cut x y F) (unpaidTop d F x y) := by
  have hs : unpaidTop d F x y ⊆ shadow (d-1) (cut x y F) := sdiff_subset
  refine ⟨(shadow_ac _ _).subfamily hs,?_,fun _ ht => (mem_shadow.mp (hs ht)).2,?_,?_⟩
  · intro T ht
    rw [(mem_shadow.mp (hs ht)).1]
    omega
  · intro T ht A ha hta he
    have h1 := hl _ (unpaid_lift hd ht ha hta)
    have h2 := (mem_shadow.mp (hs ht)).1
    rw [he] at h2
    omega
  · intro T ht A ha B hb hta hab
    exact hac _ (unpaid_lift hd ht ha hta) _ (unpaid_lift hd ht hb (hta.trans hab)) hab

theorem cut_allowance (hd : 2 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hl : Large d F) (x y : α) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card + (allowance d F x y).card := by
  let P := cut x y F
  let D := cut x y (shadow d F)
  let M := unpaidTop d F x y
  let E := allowance d F x y
  have hle : P.card + M.card ≤ (lowFaces d P).card :=
    face_marks_bound (project_vc (project_vc hv x) y) (unpaid_marks (by omega) hac hl x y)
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
  change P.card ≤ D.card + E.card
  omega

/-- A full codegree pair is contained with each third support point.
Only the singleton terms are then needed after paying the marks. -/
def ThroughPair (F : Finset (Finset α)) (x y : α) : Prop :=
  y ∈ nbr x F ∧ ∀ z ∈ usedPoints F, z ≠ x → z ≠ y → ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A

theorem through_pair_slack (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hp : ThroughPair F x y) :
    (cut x y F).card ≤ (cut x y (shadow 3 F)).card + 1 := by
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
  exact (cut_allowance (by decide) hac hv hl x y).trans (Nat.add_le_add_left this _)

end VCShadow.Sections
#print axioms VCShadow.Sections.cut_allowance
#print axioms VCShadow.Sections.through_pair_slack
