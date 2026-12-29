import TwoHoleRank

/-!
# Double-section rigidity at the 2-hole 5-petal fan on ten points

Generalizing `SingleHole.single_allowance` to two-hole pairs (`(missingLink F x y).card = 2`)
and combining with `TenOneHole.ten_tight_five_petals`, `TwoHoleRank.twelve_tight_max_size`,
and `EightClassify.eight_gap_one_classify`:

1. (`two_hole_allowance`) For **any** family `F` on an arbitrary finite ground set and any
   distinct `x, y` with `(missingLink F x y).card = 2`, `(allowance 3 F x y).card ≤ 3`.
2. (`ten_petal_pair_twins`) In the 10-point 2-hole 5-petal fan `(T = {x, y, t}, Z, W)` of
   any minimal tight `Failure3 F`, the double section `D := twins x y F` and shadow twins
   `K := twins x y (shadow 3 F)` satisfy:
   - `D.Nonempty` and `3 ≤ D.card`;
   - `K.card ≤ D.card + 2` and `(shadow 2 D).card ≤ D.card + 2`;
   - `∀ z ∈ Z, ({t, z} : Finset α) ∉ K ∧ ({t, z} : Finset α) ∉ shadow 2 D`;
   - `t ∈ usedPoints D` and `3 ≤ (W.filter fun w => ({t, w} : Finset α) ∈ shadow 2 D).card`;
   - `∀ A ∈ D, 3 ≤ A.card ∧ A.card ≤ 5`.
3. (`ten_petal_pair_twins_gap_one_sub_tW`) If in addition `(shadow 2 D).card ≤ D.card + 1`,
   then `usedPoints D ⊆ insert t W` (so `Disjoint (usedPoints D) Z` and
   `(usedPoints D).card ≤ 6`), and `D` is either `Layer 2 D` or a single-omission layer
   `(usedPoints D).powersetCard r \ {X}` with `3 ≤ r` and `r ≤ 4`.
-/

namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- Any pair `{x, y}` missing exactly two third points has cut allowance at most `3`
(specifically `allowance 3 F x y ⊆ {∅, {z1}, {z2}}`). -/
theorem two_hole_allowance {F : Finset (Finset α)} {x y : α}
    (hxy : x ≠ y) (h2 : (missingLink F x y).card = 2) :
    (allowance 3 F x y).card ≤ 3 := by
  obtain ⟨z1, z2, hz12, hmeq⟩ := card_eq_two.mp h2
  have hs : allowance 3 F x y ⊆ ({∅, {z1}, {z2}} : Finset (Finset α)) := by
    intro T ht
    obtain ⟨ht', hn⟩ := mem_sdiff.mp ht
    obtain ⟨hc, A, ha, hsa⟩ := low_iff.mp ht'
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have hpos := card_pos.mpr hne
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain ⟨B, hb, rfl⟩ := in_cut.mp ha
    have hh := singleton_subset_iff.mp hsa
    simp only [mem_erase] at hh
    obtain ⟨hiy, hix, hib⟩ := hh
    have hi : i ∈ missingLink F x y := by
      refine in_missing.mpr ⟨in_used hb hib, hix, hiy, (hole_iff hxy hix hiy).mpr ?_⟩
      intro hmem
      apply hn
      have hnx : x ∉ ({y, i} : Finset α) := by simp [hxy, hix.symm]
      exact in_cut.mpr ⟨{x, y, i}, hmem, by
        rw [erase_insert hnx, erase_insert (show y ∉ ({i} : Finset α) by simp [hiy.symm])]⟩
    rw [hmeq, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  exact (card_le_card hs).trans (by
    have h1 := card_insert_le (∅ : Finset α) ({{z1}, {z2}} : Finset (Finset α))
    have h2' := card_insert_le ({z1} : Finset α) ({{z2}} : Finset (Finset α))
    rw [card_singleton] at h2'; omega)

omit [Fintype α] in
private theorem missing_eq_gaps_pair {F : Finset (Finset α)} {x y : α} (hxy : x ≠ y) :
    missingLink F x y = gaps 3 F {x, y} := by
  ext i
  unfold gaps
  rw [in_missing, mem_filter]
  constructor
  · rintro ⟨hiQ, hix, hiy, hhole⟩
    refine ⟨hiQ, by simp [hix, hiy], ?_⟩
    have hns := (hole_iff (F := F) hxy hix hiy).mp hhole
    have hset : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
    rwa [hset]
  · rintro ⟨hiQ, hni, hns⟩
    have hix : i ≠ x := fun e => hni (by simp [e])
    have hiy : i ≠ y := fun e => hni (by simp [e])
    refine ⟨hiQ, hix, hiy, (hole_iff hxy hix hiy).mpr ?_⟩
    have hset : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
    rwa [← hset]

/-- Double-section structural bounds for every pair `{x, y} ⊂ T` in the 10-point
2-hole 5-petal fan `(T = {x, y, t}, Z, W)`. -/
theorem ten_petal_pair_twins {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card = 10)
    {T Z W : Finset α} {x y t : α}
    (hTeq : T = {x, y, t}) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (_hZQ : Z ⊆ usedPoints F) (hZ2 : Z.card = 2) (_hdisjTZ : Disjoint T Z)
    (hWeq : W = usedPoints F \ (T ∪ Z)) (hW5 : W.card = 5)
    (hg_xy : gaps 3 F {x, y} = Z)
    (hg_xt : gaps 3 F {x, t} = Z)
    (hpet : ∀ w ∈ W, insert w T ∈ F) :
    let D := twins x y F
    let K := twins x y (shadow 3 F)
    D.Nonempty ∧ 3 ≤ D.card ∧
    K.card ≤ D.card + 2 ∧ (shadow 2 D).card ≤ D.card + 2 ∧
    (∀ z ∈ Z, ({t, z} : Finset α) ∉ K ∧ ({t, z} : Finset α) ∉ shadow 2 D) ∧
    t ∈ usedPoints D ∧
    3 ≤ (W.filter fun w => ({t, w} : Finset α) ∈ shadow 2 D).card ∧
    (∀ A ∈ D, 3 ≤ A.card ∧ A.card ≤ 5) := by
  intro D K
  have hW_disj : ∀ w ∈ W, w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ w ∉ Z := fun w hw => by
    have hni := (mem_sdiff.mp (hWeq ▸ hw)).2
    refine ⟨fun e => hni (mem_union_left _ (by simp [hTeq, e])),
      fun e => hni (mem_union_left _ (by simp [hTeq, e])),
      fun e => hni (mem_union_left _ (by simp [hTeq, e])),
      fun hz => hni (mem_union_right _ hz)⟩
  have htw_K : ∀ w ∈ W, ({t, w} : Finset α) ∈ K := fun w hw => by
    obtain ⟨hwx, hwy, hwt, _⟩ := hW_disj w hw
    have hA : insert w T ∈ F := hpet w hw
    rw [swap_pair_iff hxy hxt.symm hyt.symm hwx hwy hwt.symm]
    exact ⟨fun hh => hh ⟨insert w T, hA, by simp [hTeq], by simp [hTeq], mem_insert_self _ _⟩,
      fun hh => hh ⟨insert w T, hA, by simp [hTeq], by simp [hTeq], mem_insert_self _ _⟩⟩
  have hstar_inj : Set.InjOn (fun w => ({t, w} : Finset α)) (W : Set α) := fun w1 hw1 w2 _ he => by
    dsimp only at he
    have h1t : w1 ≠ t := (hW_disj w1 hw1).2.2.1
    have hm : w1 ∈ ({t, w2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left h1t)
  have hK5 : 5 ≤ K.card := by
    have hsub : W.image (fun w => ({t, w} : Finset α)) ⊆ K := fun E hE => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hE; exact htw_K w hw
    have hc := card_le_card hsub
    rw [card_image_of_injOn hstar_inj, hW5] at hc; exact hc
  have hmiss_xy : missingLink F x y = Z := (missing_eq_gaps_pair hxy).trans hg_xy
  have hallow : (allowance 3 F x y).card ≤ 3 := two_hole_allowance hxy (by rw [hmiss_xy, hZ2])
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  change (cut x y F).card + D.card = F.card at h1
  change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
  have hDne : D.Nonempty := by
    by_contra! hDe
    have hs := cut_allowance (by decide : 2 ≤ 3) h.ac h.vc h.large x y
    rw [hDe, card_empty] at h1
    have := h.bad; omega
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : K.card ≤ D.card + 2 := by have := h.bad; omega
  have hDgap : (shadow 2 D).card ≤ D.card + 2 :=
    (card_le_card (shadow_twins h.ac x y)).trans hKgap
  have hD3 : 3 ≤ D.card := by omega
  have hDac : IsAC D := twins_ac h.ac x y
  have hDvc : D.vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hDl : Large 2 D := twins_rank (k := 2) h.ac h.large x y
  have hD_sh_ge : D.card ≤ (shadow 2 D).card :=
    shadow_two_ge_card_of_large_one hDac hDvc (fun A hA => by have := hDl A hA; omega)
  have hno_tz : ∀ z ∈ Z, ({t, z} : Finset α) ∉ K ∧ ({t, z} : Finset α) ∉ shadow 2 D := fun z hzZ => by
    have hnotK : ({t, z} : Finset α) ∉ K := fun htzK => by
      obtain ⟨_, _, hxsh, _⟩ := twins_lift (shadow_ac 3 F) htzK
      have hz_gap : z ∈ gaps 3 F {x, t} := hg_xt.symm ▸ hzZ
      have hns : insert z ({x, t} : Finset α) ∉ shadow 3 F := (mem_filter.mp hz_gap).2.2
      have hset : insert x ({t, z} : Finset α) = insert z ({x, t} : Finset α) := by
        ext i; simp; tauto
      exact hns (hset ▸ hxsh)
    exact ⟨hnotK, fun hsh => hnotK (shadow_twins h.ac x y hsh)⟩
  let Wmiss := W.filter fun w => ({t, w} : Finset α) ∉ shadow 2 D
  let Wgood := W.filter fun w => ({t, w} : Finset α) ∈ shadow 2 D
  have hWmiss_img_sub : Wmiss.image (fun w => ({t, w} : Finset α)) ⊆ K := fun E hE => by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hE; exact htw_K w (mem_filter.mp hw).1
  have hWmiss_disj : Disjoint (shadow 2 D) (Wmiss.image fun w => ({t, w} : Finset α)) :=
    disjoint_left.mpr fun E hE1 hE2 => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hE2; exact (mem_filter.mp hw).2 hE1
  have hWmiss_le2 : Wmiss.card ≤ 2 := by
    have hc := card_le_card (union_subset (shadow_twins h.ac x y) hWmiss_img_sub)
    rw [card_union_of_disjoint hWmiss_disj,
      card_image_of_injOn (hstar_inj.mono (filter_subset _ _))] at hc
    change (shadow 2 D).card + Wmiss.card ≤ K.card at hc
    omega
  have hWpart : Wgood.card + Wmiss.card = W.card := card_filter_add_card_filter_not _
  have hWgood_ge3 : 3 ≤ Wgood.card := by omega
  have htU : t ∈ usedPoints D := by
    obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < Wgood.card)
    obtain ⟨_, A, hAD, htwA⟩ := mem_shadow.mp (mem_filter.mp hw0).2
    exact in_used hAD (htwA (mem_insert_self _ _))
  have hDsize : ∀ A ∈ D, 3 ≤ A.card ∧ A.card ≤ 5 := fun A hAD => by
    refine ⟨hDl A hAD, ?_⟩
    obtain ⟨hnxA, _, hxAF, _⟩ := twins_lift h.ac hAD
    have hmax := twelve_tight_max_size ht h (by omega) hxAF
    rw [card_insert_of_notMem hnxA, hQ10] at hmax; omega
  exact ⟨hDne, hD3, hKgap, hDgap, hno_tz, htU, hWgood_ge3, hDsize⟩

/-- If a petal-pair double section `D := twins x y F` on `n = 10` has gap at most `1`,
then `usedPoints D ⊆ insert t W` (disjoint from `Z`, size `≤ 6`) and `D` is classified
as a complete layer or single-omission layer of rank `r ∈ {3, 4}`. -/
theorem ten_petal_pair_twins_gap_one_sub_tW {F : Finset (Finset α)}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card = 10)
    {T Z W : Finset α} {x y t : α}
    (hTeq : T = {x, y, t}) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hZQ : Z ⊆ usedPoints F) (hZ2 : Z.card = 2) (hdisjTZ : Disjoint T Z)
    (hWeq : W = usedPoints F \ (T ∪ Z)) (hW5 : W.card = 5)
    (hg_xy : gaps 3 F {x, y} = Z)
    (hg_xt : gaps 3 F {x, t} = Z)
    (hpet : ∀ w ∈ W, insert w T ∈ F)
    (hgap1 : (shadow 2 (twins x y F)).card ≤ (twins x y F).card + 1) :
    let D := twins x y F
    usedPoints D ⊆ insert t W ∧ Disjoint (usedPoints D) Z ∧ (usedPoints D).card ≤ 6 ∧
    (Layer 2 D ∨ ∃ r X, 3 ≤ r ∧ r ≤ 4 ∧ (usedPoints D).card = r + 2 ∧
      X ∈ (usedPoints D).powersetCard r ∧ D = (usedPoints D).powersetCard r \ {X}) := by
  intro D
  obtain ⟨hDne, _, _, _, hno_tz, htU, _, _⟩ :=
    ten_petal_pair_twins ht h hQ10 hTeq hxy hxt hyt hZQ hZ2 hdisjTZ hWeq hW5 hg_xy hg_xt hpet
  have hDac : IsAC D := twins_ac h.ac x y
  have hDvc : D.vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hDl : Large 2 D := twins_rank (k := 2) h.ac h.large x y
  have hU_sub_rest : usedPoints D ⊆ ((usedPoints F).erase x).erase y := fun i hi => by
    obtain ⟨A, hAD, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxAF, _⟩ := twins_lift h.ac hAD
    exact mem_erase.mpr ⟨fun e => hny (e ▸ hiA), mem_erase.mpr ⟨fun e => hnx (e ▸ hiA),
      in_used hxAF (mem_insert_of_mem hiA)⟩⟩
  have hxQ : x ∈ usedPoints F := by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
    exact in_used (hpet w hw) (mem_insert_of_mem (by simp [hTeq]))
  have hyQ : y ∈ usedPoints F := by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
    exact in_used (hpet w hw) (mem_insert_of_mem (by simp [hTeq]))
  have hU_le8 : (usedPoints D).card ≤ 8 := by
    have h1 := card_le_card hU_sub_rest
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hyQ⟩)
    have h3 := card_erase_add_one hxQ
    omega
  have hcomp := eight_complete hDac hDvc hDl hgap1 hU_le8
  have hdisjUZ : Disjoint (usedPoints D) Z := disjoint_left.mpr fun z hzU hzZ => by
    have htz : t ≠ z := fun e => disjoint_left.mp hdisjTZ (by simp [hTeq]) (e ▸ hzZ)
    obtain ⟨_, A, hAD, htA, hzA⟩ := mem_nbr.mp (hcomp t htU z hzU htz)
    exact (hno_tz z hzZ).2 (mem_shadow.mpr ⟨card_pair htz, A, hAD,
      insert_subset_iff.mpr ⟨htA, singleton_subset_iff.mpr hzA⟩⟩)
  have hU_sub_tW : usedPoints D ⊆ insert t W := fun i hiU => by
    have h1 := hU_sub_rest hiU
    have h1' := mem_erase.mp h1
    have h2' := mem_erase.mp h1'.2
    have hiy : i ≠ y := h1'.1
    have hix : i ≠ x := h2'.1
    have hiQ : i ∈ usedPoints F := h2'.2
    by_cases hit : i = t
    · exact hit ▸ mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rw [hWeq]
      refine mem_sdiff.mpr ⟨hiQ, fun hTZ => ?_⟩
      rcases mem_union.mp hTZ with hiT | hiZ
      · rw [hTeq] at hiT; simp only [mem_insert, mem_singleton] at hiT
        rcases hiT with rfl | rfl | rfl
        · exact hix rfl
        · exact hiy rfl
        · exact hit rfl
      · exact disjoint_left.mp hdisjUZ hiU hiZ
  have hU_le6 : (usedPoints D).card ≤ 6 :=
    (card_le_card hU_sub_tW).trans ((card_insert_le t W).trans (by omega))
  have hcls := eight_gap_one_classify hDne hDac hDvc hDl hgap1 hU_le8
  refine ⟨hU_sub_tW, hdisjUZ, hU_le6, ?_⟩
  rcases hcls with hL | ⟨r, X, hr3, hUr, hXm, hDeq⟩
  · exact Or.inl hL
  · change (usedPoints D).card = r + 2 at hUr
    exact Or.inr ⟨r, X, hr3, by omega, hUr, hXm, hDeq⟩

end VCShadow.Sections

#print axioms VCShadow.Sections.two_hole_allowance
#print axioms VCShadow.Sections.ten_petal_pair_twins
#print axioms VCShadow.Sections.ten_petal_pair_twins_gap_one_sub_tW
