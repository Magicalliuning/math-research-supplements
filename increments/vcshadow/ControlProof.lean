import CutControl

/-! Failure of the stronger pointwise projection bound away from tightness. -/
namespace VCShadow.Sections.Control
open Finset
variable {α : Type*} [DecidableEq α] {Q T : Finset α} {x y : α} {k : ℕ}

theorem drop_bounds (x : α) (T : Finset α) :
    (T.erase x).card ≤ T.card ∧ T.card ≤ (T.erase x).card+1 := by
  by_cases h : x ∈ T
  · have := card_erase_add_one h
    omega
  · simp [erase_eq_self.mpr h]

theorem projected_strict (hx : x ∉ Q) (hy : y ∉ Q) (hq : 2*k+5 ≤ Q.card) :
    (cut x y (shadow (k+3) (family k Q x y))).card < (cut x y (family k Q x y)).card := by
  refine cmp_cut ?_ hx hy hq
  intro R hr
  obtain ⟨T,ht,rfl⟩ := in_cut.mp hr
  obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp ht
  obtain ⟨M,_,rfl⟩ := mem_image.mp ha
  have h1 := drop_bounds x T
  have h2 := drop_bounds y (T.erase x)
  refine ⟨?_,by omega,by omega⟩
  exact ((erase_subset_erase y (erase_subset_erase x hs)).trans
    (by rw [erase_word hx hy]; exact sdiff_subset))

theorem control_vc (hx : x ∉ Q) (hy : y ∉ Q) (hne : x ≠ y) :
    (family k Q x y).vcDim ≤ k+3 := by
  apply vc_iff.mpr
  intro S h
  obtain ⟨A,ha,hsa⟩ := h.exists_superset
  obtain ⟨B,hb,hsb⟩ := h (empty_subset _)
  obtain ⟨U,_,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
  have hsub : S ⊆ (insert x (insert y Q)) \ word k Q x y V :=
    subset_sdiff.mpr ⟨hsa.trans (word_sub k U),disjoint_iff_inter_eq_empty.mpr hsb⟩
  have hle := card_le_card hsub
  rw [card_sdiff_of_subset (word_sub k V),card_insert_of_notMem (by simp [hx,hne]),
    card_insert_of_notMem hy] at hle
  have := word_bounds hx hy hne hv
  omega

theorem not_layer (hx : x ∉ Q) (hy : y ∉ Q) (hq : 2*k+5 ≤ Q.card) :
    ¬ Layer (k+3) (family k Q x y) := by
  obtain ⟨S,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset Q) (n := k) (by simp) (by omega)
  obtain ⟨T,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset Q) (n := k+2) (by simp) (by omega)
  have h1 : word k Q x y S ∈ family k Q x y :=
    mem_image_of_mem _ (band_iff.mpr ⟨hs,hsc.ge,by omega⟩)
  have h2 : word k Q x y T ∈ family k Q x y :=
    mem_image_of_mem _ (band_iff.mpr ⟨ht,by omega,by omega⟩)
  rintro ⟨r,P,_,_,he⟩
  rw [he] at h1 h2
  have hc := (mem_powersetCard.mp h1).2.trans (mem_powersetCard.mp h2).2.symm
  have hd (A : Finset α) : Disjoint (Q \ A) (label x y (A.card-k)) :=
    disjoint_left.mpr fun _ hi hj => not_base hx hy hj (mem_sdiff.mp hi).1
  unfold word at hc
  rw [card_union_of_disjoint (hd S),card_union_of_disjoint (hd T),
    card_sdiff_of_subset hs,card_sdiff_of_subset ht,hsc,htc] at hc
  simp [label] at hc
  omega

theorem control [Fintype α] (hx : x ∉ Q) (hy : y ∉ Q) (hne : x ≠ y) (hq : 2*k+5 ≤ Q.card) :
    let F := family k Q x y
    F.Nonempty ∧ IsAC F ∧ F.vcDim ≤ k+3 ∧ Large (k+3) F ∧ y ∈ nbr x F ∧
      F.card < (shadow (k+3) F).card ∧
      (cut x y (shadow (k+3) F)).card < (cut x y F).card := by
  let F := family k Q x y
  have hvc := control_vc (k := k) hx hy hne
  have hac := control_ac (k := k) hx hy hne
  obtain ⟨S,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset Q) (n := k+3) (by simp) (by omega)
  have hm : word k Q x y S ∈ F :=
    mem_image_of_mem _ (band_iff.mpr ⟨hs,by omega,by omega⟩)
  have hedge : y ∈ nbr x F := by
    exact mem_nbr.mpr ⟨hne.symm,_,hm,by simp [word,hsc,label],by simp [word,hsc,label]⟩
  have hsize (A : Finset α) (ha : A ∈ F) : Q.card ≤ A.card + k + 1 := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
    exact (word_bounds hx hy hne ht).1
  have hl : Large (k+3) F := fun A ha => by have := hsize A ha;omega
  have hsub (A : Finset α) (ha : A ∈ F) : A ⊆ insert x (insert y Q) := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp ha
    exact word_sub k T
  have hlevels (A : Finset α) (ha : A ∈ F) (B : Finset α) (hb : B ∈ F) (h : A.card < B.card) :
      (insert x (insert y Q) \ B).card < k+3 := by
    rw [card_sdiff_of_subset (hsub B hb),card_insert_of_notMem (by simp [hx,hne]),
      card_insert_of_notMem hy]
    have := hsize A ha
    omega
  obtain ⟨hle,he⟩ := mixed_upper_shadow hsub hlevels (by omega) ⟨_,hm⟩ hac hvc hl
  exact ⟨⟨_,hm⟩,hac,hvc,hl,hedge,lt_of_le_of_ne hle
    (fun h => not_layer hx hy hq (he.mp h)),projected_strict hx hy hq⟩

end VCShadow.Sections.Control
#print axioms VCShadow.Sections.Control.control
