import EightGap

/-!
# Classification of gap-one VC-two antichains on at most eight points

Every nonempty gap-one VC-two antichain with all member sizes at least 3 using
at most 8 points is either a complete layer `Layer 2 F` or a single-omission
layer `Q.powersetCard r \ {X}` with `3 ≤ r`, `Q.card = r + 2`, and
`X ∈ Q.powersetCard r`.

Key components:
1. `vc1_ac_card_le`: any VC-1 antichain on `m ≥ 1` points has at most `m` sets.
2. `six_shat_sharp`: sharp shattered-pair deficit bounds for any VC-2 antichain
   `L` on `≤ 6` points (`7 ≤ |L| → |L| ≤ |shat| + 3`, `8 ≤ |L| → |L| ≤ |shat| + 2`,
   `9 ≤ |L| → |L| ≤ |shat| + 1`, `12 ≤ |L| → |L| ≤ |shat|`).
3. `seven_shat_deficit_bounds`: for any VC-2 antichain `A` with `Large 1 A` on
   `≤ 7` points, `8 ≤ |A| → |A| ≤ |shat| + 4` and `14 ≤ |A| → |A| ≤ |shat| + 1`.
4. `interior_eight_ne_27`: no VC-2 antichain on 8 points with all member sizes
   in `{3, 4, 5}` has 27 members (splitting at a point `u` gives
   `8 ≤ |F_u|, |F_{-u}| ≤ 19` by `SevenClassify` + `NoAttach`, contradicting
   `|shat F_u| + |shat F_{-u}| ≤ 21`).
5. `eight_gap_one_classify`: combines `EightGap.eight_complete`,
   `SevenClassify.seven_gap_one_classify`, complementation, and
   `interior_eight_ne_27`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

/-- Any VC-dimension at most one antichain on `U` (`1 ≤ U.card`) has at most `U.card` members. -/
theorem vc1_ac_card_le [Fintype α] {M : Finset (Finset α)} {U : Finset α}
    (hac : IsAC M) (hv : M.vcDim ≤ 1) (hs : usedPoints M ⊆ U) (hU : 1 ≤ U.card) :
    M.card ≤ U.card := by
  induction hn : U.card using Nat.strong_induction_on generalizing M U with
  | h n ih =>
    rcases M.eq_empty_or_nonempty with rfl | hMne
    · simp
    by_cases h0 : (∅ : Finset α) ∈ M
    · have h1 : M.card ≤ 1 := card_le_one.mpr fun A hA B hB =>
        (hac _ h0 _ hA (empty_subset _)).symm.trans (hac _ h0 _ hB (empty_subset _))
      omega
    by_cases hsing : ∃ a : α, ({a} : Finset α) ∈ M
    · obtain ⟨a, haM⟩ := hsing
      have haU : a ∈ U := hs (in_used haM (mem_singleton_self a))
      have hM_er : usedPoints (M.erase {a}) ⊆ U.erase a := fun j hj => by
        obtain ⟨B, hB, hjB⟩ := mem_used.mp hj
        obtain ⟨hneB, hBM⟩ := mem_erase.mp hB
        have hna : a ∉ B := fun haB =>
          hneB (hac _ haM _ hBM (singleton_subset_iff.mpr haB)).symm
        exact mem_erase.mpr ⟨fun e => hna (e ▸ hjB), hs (in_used hBM hjB)⟩
      have hadd := card_erase_add_one haM
      have hUer : (U.erase a).card + 1 = U.card := card_erase_add_one haU
      by_cases hU1 : U.card = 1
      · have hUe : U.erase a = ∅ := card_eq_zero.mp (by omega)
        have hMe : M.erase {a} = ∅ := by
          by_contra hne
          obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.mpr hne
          have hBe : B = ∅ := by
            by_contra hBne
            obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hBne
            have := hM_er (in_used hB hj)
            rw [hUe] at this; exact notMem_empty _ this
          exact h0 (hBe ▸ (mem_erase.mp hB).2)
        rw [hMe, card_empty] at hadd; omega
      · have hle := ih (U.erase a).card (by omega)
          (hac.subfamily (erase_subset _ _)) (subfamily_vc hv (erase_subset _ _))
          hM_er (by omega) rfl
        omega
    · have hl : Large 1 M := fun A hA => by
        by_contra! hlt
        rcases A.eq_empty_or_nonempty with rfl | hAne
        · exact h0 hA
        · obtain ⟨a, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hAne; omega : A.card = 1)
          exact hsing ⟨a, hA⟩
      have hgap1 : NoGap 1 M := fun S μ h => by
        have := card_pos.mpr h.1; have := h.2.1; omega
      have hsh := (noGap_shadow le_rfl hMne hac hv hl hgap1).1
      rw [singletons] at hsh
      exact hn ▸ hsh.trans (card_le_card hs)

/-- Projecting an antichain onto its split points inside `V` preserves cardinality,
antichain property, VC dimension, and maps shattered pairs into `shatteredPairs M`. -/
private theorem split_proj_props {M : Finset (Finset α)} {V : Finset α}
    (hac : IsAC M) (hs : usedPoints M ⊆ V) :
    let P := V.filter fun i => M.Shatters {i}
    let T := M.image fun A => A ∩ P
    T.card = M.card ∧ IsAC T ∧ T.vcDim ≤ M.vcDim ∧ usedPoints T ⊆ P ∧
    shatteredPairs T ⊆ shatteredPairs M := by
  intro P T
  have hsub (A B : Finset α) (ha : A ∈ M) (hb : B ∈ M) (h : A ∩ P ⊆ B ∩ P) : A ⊆ B := by
    intro j hj
    by_cases hp : j ∈ P
    · exact (mem_inter.mp (h (mem_inter.mpr ⟨hj, hp⟩))).1
    · by_contra hjb
      have hsh : M.Shatters {j} := fun S hS => by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact ⟨B, hb, by ext k; simp [hjb]⟩
        · have he : S = {j} := eq_of_subset_of_card_le hS
            (by rw [card_singleton]; exact card_pos.mpr hne)
          subst he; exact ⟨A, ha, by ext k; simp [hj]⟩
      exact hp (mem_filter.mpr ⟨hs (in_used ha hj), hsh⟩)
  have hinj : Set.InjOn (fun A : Finset α => A ∩ P) (↑M : Set (Finset α)) := fun A ha B hb he =>
    hac A ha B hb (hsub A B ha hb he.subset)
  have hTcard : T.card = M.card := card_image_of_injOn hinj
  have hTac : IsAC T := fun X hX Y hY hXY => by
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hX
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hY
    exact congrArg (· ∩ P) (hac A ha B hb (hsub A B ha hb hXY))
  have hTused : usedPoints T ⊆ P := fun j hj => by
    obtain ⟨X, hX, hjX⟩ := mem_used.mp hj
    obtain ⟨A, _, rfl⟩ := mem_image.mp hX
    exact (mem_inter.mp hjX).2
  have hsh_lift : ∀ E : Finset α, T.Shatters E → M.Shatters E := fun E hE => by
    obtain ⟨X0, hX0, hEX0⟩ := hE.exists_superset
    have hEP : E ⊆ P := hEX0.trans ((in_used hX0).trans hTused)
    intro S hS
    obtain ⟨X, hX, hEq⟩ := hE hS
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    refine ⟨A, hA, ?_⟩
    rw [← hEq]; ext j; simp only [mem_inter]
    exact ⟨fun ⟨hjE, hjA⟩ => ⟨hjE, hjA, hEP hjE⟩, fun ⟨hjE, hjA, _⟩ => ⟨hjE, hjA⟩⟩
  have hTvc : T.vcDim ≤ M.vcDim := vc_iff.mpr fun E hE => (hsh_lift E hE).card_le_vcDim
  have hTsh : shatteredPairs T ⊆ shatteredPairs M := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨mem_shatterer.mpr (hsh_lift E (mem_shatterer.mp hsh)), hEc⟩
  exact ⟨hTcard, hTac, hTvc, hTused, hTsh⟩

private theorem shat_zero_implies_vc1 {M : Finset (Finset α)}
    (h0 : (shatteredPairs M).card = 0) : M.vcDim ≤ 1 := by
  refine vc_iff.mpr fun S hS => ?_
  by_contra! hgt
  obtain ⟨E, hES, hEc⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
  have hE : E ∈ shatteredPairs M := mem_filter.mpr ⟨mem_shatterer.mpr fun P hPE => by
    obtain ⟨A, hA, hEq⟩ := hS (hPE.trans hES)
    exact ⟨A, hA, by rw [← inter_eq_left.mpr hES, inter_assoc, hEq, inter_eq_right.mpr hPE]⟩, hEc⟩
  have := card_pos.mpr ⟨E, hE⟩
  omega

private theorem split_card_floors {M : Finset (Finset α)} {V : Finset α}
    (hac : IsAC M) (hs : usedPoints M ⊆ V) :
    let p := (V.filter fun i => M.Shatters {i}).card
    (2 ≤ M.card → 2 ≤ p) ∧
    (3 ≤ M.card → 3 ≤ p) ∧
    (4 ≤ M.card → 4 ≤ p) ∧
    (7 ≤ M.card → 5 ≤ p) ∧
    (11 ≤ M.card → 6 ≤ p) := by
  intro p
  have hb : M.card ≤ p.choose (p / 2) := ac_card_le_shatter_sperner hac hs
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega
  · by_contra! hlt; interval_cases p <;> norm_num [Nat.choose] at hb <;> omega

private theorem split_four_shat {M : Finset (Finset α)} {V : Finset α}
    (hac : IsAC M) (hs : usedPoints M ⊆ V)
    (hp4 : (V.filter fun i => M.Shatters {i}).card ≤ 4) :
    (M.card = 5 → 4 ≤ (shatteredPairs M).card) ∧
    (M.card = 6 → 6 ≤ (shatteredPairs M).card) := by
  obtain ⟨hTc, hTac, _, hTu, hTsh⟩ := split_proj_props hac hs
  have hfl := split_card_floors hac hs
  constructor
  · intro h5
    have hp4' : (V.filter fun i => M.Shatters {i}).card = 4 := by have := hfl.2.2.1 (by omega); omega
    have h4 := (four_link_shatters hTac hTu hp4').2 (by omega)
    exact h4.trans (card_le_card hTsh)
  · intro h6
    have hp4' : (V.filter fun i => M.Shatters {i}).card = 4 := by have := hfl.2.2.1 (by omega); omega
    have h6' := (four_link_shatters hTac hTu hp4').1 (by omega)
    exact h6'.trans (card_le_card hTsh)

private theorem split_five_shat {M : Finset (Finset α)} {V : Finset α}
    (hac : IsAC M) (hs : usedPoints M ⊆ V)
    (hp5 : (V.filter fun i => M.Shatters {i}).card ≤ 5) (h8 : 8 ≤ M.card) :
    M.card ≤ (shatteredPairs M).card := by
  obtain ⟨hTc, hTac, _, hTu, hTsh⟩ := split_proj_props hac hs
  have hfl := split_card_floors hac hs
  have hp5' : (V.filter fun i => M.Shatters {i}).card = 5 := by have := hfl.2.2.2.1 (by omega); omega
  have hsh := (five_shattered_sharp hTac hTu hp5').2.2 (by omega)
  exact (hTc ▸ hsh).trans (card_le_card hTsh)

private theorem shat_or_split_ge [Fintype α] {M : Finset (Finset α)} {V : Finset α}
    (hac : IsAC M) (hs : usedPoints M ⊆ V) (h2 : 2 ≤ M.card) :
    1 ≤ (shatteredPairs M).card ∨ M.card ≤ (V.filter fun i => M.Shatters {i}).card := by
  by_cases h0 : (shatteredPairs M).card = 0
  · right
    obtain ⟨hTc, hTac, hTvc, hTu, _⟩ := split_proj_props hac hs
    have hvc1 : M.vcDim ≤ 1 := shat_zero_implies_vc1 h0
    have hfl := (split_card_floors hac hs).1 h2
    have hle := vc1_ac_card_le hTac (hTvc.trans hvc1) hTu (by omega)
    omega
  · left; omega

/-- Sharp lower bound on shattered pairs of a 7-set antichain on 5 points. -/
private theorem five_seven_shat_ge_six {L : Finset (Finset α)} {W : Finset α}
    (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5) (h7 : L.card = 7) :
    6 ≤ (shatteredPairs L).card := by
  let d (x : α) := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
  have hsum : ∑ x ∈ W, d x = 2 * (shatteredPairs L).card := sum_deg_shat hs
  have hlink_used (x : α) : usedPoints (L.memberSubfamily x) ⊆ W.erase x := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have homit_used (x : α) : usedPoints (L.nonMemberSubfamily x) ⊆ W.erase x :=
    (omit_used L x).trans (erase_subset_erase x hs)
  have hq4 (x : α) (hx : x ∈ W) : (W.erase x).card = 4 := by
    have := card_erase_add_one hx; omega
  have hsplit_ge (x : α) (k : ℕ)
      (hsub : k ≤ (shatteredPairs (L.memberSubfamily x)).card ∨
        k ≤ (shatteredPairs (L.nonMemberSubfamily x)).card) :
      k + d x ≤ (shatteredPairs L).card := by
    let Dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).image
      fun i => ({x, i} : Finset α)
    have hinj : Set.InjOn (fun i => ({x, i} : Finset α))
        ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L) := fun i hi j _ he => by
      have hne := (mem_erase.mp (mem_filter.mp hi).1).1
      dsimp only at he
      have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have hDx_card : Dx.card = d x := card_image_of_injOn hinj
    have hDx_sub : Dx ⊆ shatteredPairs L := fun E hE => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
    rcases hsub with hm | hn
    · have hM_sub : shatteredPairs (L.memberSubfamily x) ⊆ shatteredPairs L := fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        have hEx : x ∉ E := fun h => by
          obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
          exact (mem_erase.mp (hlink_used x (in_used hB (hEB h)))).1 rfl
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        obtain ⟨B, hB, hEq⟩ := mem_shatterer.mp hsh hSE
        exact ⟨insert x B, (mem_memberSubfamily.mp hB).1, by rwa [inter_insert_of_notMem hEx]⟩
      have hdisj : Disjoint (shatteredPairs (L.memberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h2
          obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
          exact (mem_erase.mp (hlink_used x (in_used hB (hEB (mem_insert_self _ _))))).1 rfl
      have hle := card_le_card (union_subset hM_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle; omega
    · have hN_sub : shatteredPairs (L.nonMemberSubfamily x) ⊆ shatteredPairs L := fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        obtain ⟨B, hB, hEq⟩ := mem_shatterer.mp hsh hSE
        exact ⟨B, (mem_nonMemberSubfamily.mp hB).1, hEq⟩
      have hdisj : Disjoint (shatteredPairs (L.nonMemberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h2
          obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
          exact (mem_erase.mp (homit_used x (in_used hB (hEB (mem_insert_self _ _))))).1 rfl
      have hle := card_le_card (union_subset hN_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle; omega
  by_cases h6e : ∃ x ∈ W, (L.memberSubfamily x).card = 6 ∨ (L.nonMemberSubfamily x).card = 6
  · obtain ⟨x, hx, hh⟩ := h6e
    have h6s : 6 + d x ≤ (shatteredPairs L).card := hsplit_ge x 6 (hh.imp
      (four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).1
      (four_link_shatters (hac.subfamily (omit_sub L x)) (homit_used x) (hq4 x hx)).1)
    omega
  push Not at h6e
  by_cases h5e : ∃ x ∈ W, (L.memberSubfamily x).card = 5 ∨ (L.nonMemberSubfamily x).card = 5
  · obtain ⟨x, hx, hh⟩ := h5e
    obtain ⟨hc, _, _, h22, _, _, _⟩ := deg_shat_ge hac hs hw hx
    have hd2 : 2 ≤ d x := h22 (by omega) (by omega) (by omega)
    have h4s : 4 + d x ≤ (shatteredPairs L).card := hsplit_ge x 4 (hh.imp
      (four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).2
      (four_link_shatters (hac.subfamily (omit_sub L x)) (homit_used x) (hq4 x hx)).2)
    omega
  push Not at h5e
  have h15 : 15 ≤ ∑ x ∈ W, d x := by
    calc 15 = ∑ _x ∈ W, 3 := by rw [sum_const, hw, smul_eq_mul]
      _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
          obtain ⟨hc, ha6, hb6, _, h34, h43, _⟩ := deg_shat_ge hac hs hw hx
          have := h6e x hx; have := h5e x hx
          by_cases h3 : (L.memberSubfamily x).card = 3
          · exact h34 (by omega) (by omega)
          · exact h43 (by omega) (by omega)
  omega

/-- Coordinate-splitting shattered-pair budget on any ground set `V`. -/
private theorem gen_split_shat_lb {L : Finset (Finset α)} {V : Finset α}
    (_hac : IsAC L) (hv : L.vcDim ≤ 2) (hs : usedPoints L ⊆ V)
    {x : α} (_hxV : x ∈ V) :
    let M := L.memberSubfamily x
    let N := L.nonMemberSubfamily x
    let dx := ((V.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
    (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs L).card ∧
    (M.card + N.card = L.card) ∧
    (((V.erase x).filter fun y => M.Shatters {y}).card +
     ((V.erase x).filter fun y => N.Shatters {y}).card ≤ (V.erase x).card + dx) := by
  intro M N dx
  have hM_used : usedPoints M ⊆ V.erase x := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have hN_used : usedPoints N ⊆ V.erase x := (omit_used L x).trans (erase_subset_erase x hs)
  have hshM_sub : shatteredPairs M ⊆ shatteredPairs L := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hEx : x ∉ E := fun h => by
      obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
      exact (mem_erase.mp (hM_used (in_used hB (hEB h)))).1 rfl
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hB, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨insert x B, (mem_memberSubfamily.mp hB).1, by rwa [inter_insert_of_notMem hEx]⟩
  have hshN_sub : shatteredPairs N ⊆ shatteredPairs L := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hB, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨B, (mem_nonMemberSubfamily.mp hB).1, hEq⟩
  let Dx := ((V.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).image
    fun i => ({x, i} : Finset α)
  have hDx_card : Dx.card = dx := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_erase.mp (mem_filter.mp hi).1).1
    have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hDx_sub : Dx ⊆ shatteredPairs L := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
  have hdisj_MN : Disjoint (shatteredPairs M) (shatteredPairs N) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1) (mem_shatterer.mp (mem_filter.mp h2).1)
  have hdisj_MD : Disjoint (shatteredPairs M) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_erase.mp (hM_used (in_used hB (hEB (mem_insert_self _ _))))).1 rfl
  have hdisj_ND : Disjoint (shatteredPairs N) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_erase.mp (hN_used (in_used hB (hEB (mem_insert_self _ _))))).1 rfl
  refine ⟨?_, card_memberSubfamily_add_card_nonMemberSubfamily x L, ?_⟩
  · have hc := card_le_card (union_subset (union_subset hshM_sub hshN_sub) hDx_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_MD, hdisj_ND⟩),
      card_union_of_disjoint hdisj_MN, hDx_card] at hc
    exact hc
  · let spM := (V.erase x).filter fun y => M.Shatters {y}
    let spN := (V.erase x).filter fun y => N.Shatters {y}
    have hinter_sub : spM ∩ spN ⊆ (V.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_inter.mp hy
      obtain ⟨hyE, hm⟩ := mem_filter.mp h1
      obtain ⟨_, hn⟩ := mem_filter.mp h2
      exact mem_filter.mpr ⟨hyE, mem_filter.mpr
        ⟨mem_shatterer.mpr (pair_shatters_of_split (mem_erase.mp hyE).1.symm hm hn),
         card_pair (mem_erase.mp hyE).1.symm⟩⟩
    have hu := card_union_add_card_inter spM spN
    have hule : (spM ∪ spN).card ≤ (V.erase x).card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hile := card_le_card hinter_sub
    change spM.card + spN.card ≤ (V.erase x).card + dx
    omega

/-- Sharp shattered-pair deficit bounds for any VC-2 antichain on at most 6 points. -/
theorem six_shat_sharp [Fintype α] {L : Finset (Finset α)} {W : Finset α}
    (hac : IsAC L) (hv : L.vcDim ≤ 2) (hs : usedPoints L ⊆ W) (hW : W.card = 6) :
    (7 ≤ L.card → L.card ≤ (shatteredPairs L).card + 3) ∧
    (8 ≤ L.card → L.card ≤ (shatteredPairs L).card + 2) ∧
    (9 ≤ L.card → L.card ≤ (shatteredPairs L).card + 1) ∧
    (12 ≤ L.card → L.card ≤ (shatteredPairs L).card) := by
  let d (x : α) := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
  have hsum : ∑ x ∈ W, d x = 2 * (shatteredPairs L).card := sum_deg_shat hs
  have hlink_used (x : α) : usedPoints (L.memberSubfamily x) ⊆ W.erase x := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have homit_used (x : α) : usedPoints (L.nonMemberSubfamily x) ⊆ W.erase x :=
    (omit_used L x).trans (erase_subset_erase x hs)
  have hW5 (x : α) (hx : x ∈ W) : (W.erase x).card = 5 := by
    have := card_erase_add_one hx; omega
  have hsplit (x : α) (hx : x ∈ W) :
      (shatteredPairs (L.memberSubfamily x)).card + (shatteredPairs (L.nonMemberSubfamily x)).card + d x ≤
        (shatteredPairs L).card ∧
      (L.memberSubfamily x).card + (L.nonMemberSubfamily x).card = L.card ∧
      ((W.erase x).filter fun y => (L.memberSubfamily x).Shatters {y}).card +
        ((W.erase x).filter fun y => (L.nonMemberSubfamily x).Shatters {y}).card ≤ 5 + d x := by
    obtain ⟨h1, h2, h3⟩ := gen_split_shat_lb hac hv hs hx
    rw [hW5 x hx] at h3
    exact ⟨h1, h2, h3⟩
  have hside_le10 (x : α) (hx : x ∈ W) :
      (L.memberSubfamily x).card ≤ 10 ∧ (L.nonMemberSubfamily x).card ≤ 10 := by
    have h1 := ac_sperner (link_ac hac x)
    have h2 := ac_sperner (hac.subfamily (omit_sub L x))
    have hu1 : (usedPoints (L.memberSubfamily x)).card ≤ 5 :=
      (card_le_card (hlink_used x)).trans (hW5 x hx).le
    have hu2 : (usedPoints (L.nonMemberSubfamily x)).card ≤ 5 :=
      (card_le_card (homit_used x)).trans (hW5 x hx).le
    have hch (n : ℕ) (hn : n ≤ 5) : n.choose (n / 2) ≤ 10 := by interval_cases n <;> decide
    exact ⟨h1.trans (hch _ hu1), h2.trans (hch _ hu2)⟩
  -- Helper: given a coordinate `x` and a side `M` (`a = |M|`), `N` (`b = |N|`) with `a ≥ b`.
  have hpair_step (x : α) (hx : x ∈ W) {M N : Finset (Finset α)}
      (hMac : IsAC M) (hNac : IsAC N)
      (hMu : usedPoints M ⊆ W.erase x) (hNu : usedPoints N ⊆ W.erase x)
      (hbud : (shatteredPairs M).card + (shatteredPairs N).card + d x ≤ (shatteredPairs L).card)
      (hadd : M.card + N.card = L.card)
      (hsp : ((W.erase x).filter fun y => M.Shatters {y}).card +
             ((W.erase x).filter fun y => N.Shatters {y}).card ≤ 5 + d x)
      (hge : N.card ≤ M.card) :
      (M.card ≥ 8 → L.card ≤ (shatteredPairs L).card + if N.card = 1 then 1 else 0) ∧
      (M.card = 7 → N.card ≤ 1 → L.card ≤ (shatteredPairs L).card + (1 + N.card)) ∧
      (M.card = 7 → 2 ≤ N.card → N.card ≤ 4 → L.card ≤ (shatteredPairs L).card + 1) ∧
      (M.card = 7 → N.card ≥ 6 → L.card ≤ (shatteredPairs L).card) ∧
      (M.card = 7 → N.card = 5 → 4 ≤ d x) := by
    have hMsh := five_shattered_sharp hMac hMu (hW5 x hx)
    have hNsh := five_shattered_sharp hNac hNu (hW5 x hx)
    have hMfl := split_card_floors hMac hMu
    have hNfl := split_card_floors hNac hNu
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hM8
      have hMle := hMsh.2.2 hM8
      have hMsp5 := hMfl.2.2.2.1 (by omega)
      by_cases hN1 : N.card = 1
      · simp [hN1]; omega
      simp [hN1]
      by_cases hN0 : N.card = 0
      · omega
      by_cases hN8 : 8 ≤ N.card
      · have := hNsh.2.2 hN8; omega
      by_cases hN6 : 6 ≤ N.card
      · have := hNsh.1 hN6; have := hNfl.2.2.1 (by omega); omega
      by_cases hN5 : N.card = 5
      · have := hNfl.2.2.1 (by omega)
        rcases shat_or_split_ge hNac hNu (by omega) with hs1 | hsp5 <;> omega
      by_cases hN4 : N.card = 4
      · have := hNfl.2.2.1 (by omega); omega
      by_cases hN3 : N.card = 3
      · have := hNfl.2.1 (by omega); omega
      · have := hNfl.1 (by omega); omega
    · intro hM7 hN1
      have h6 := five_seven_shat_ge_six hMac hMu (hW5 x hx) hM7
      omega
    · intro hM7 hN2 hN4
      have h6 := five_seven_shat_ge_six hMac hMu (hW5 x hx) hM7
      have hMsp5 := hMfl.2.2.2.1 (by omega)
      by_cases hN4' : N.card = 4
      · have := hNfl.2.2.1 (by omega); omega
      by_cases hN3 : N.card = 3
      · have := hNfl.2.1 (by omega); omega
      · have := hNfl.1 (by omega); omega
    · intro hM7 hN6
      have h6 := five_seven_shat_ge_six hMac hMu (hW5 x hx) hM7
      have hMsp5 := hMfl.2.2.2.1 (by omega)
      by_cases hN7 : N.card = 7
      · have := five_seven_shat_ge_six hNac hNu (hW5 x hx) hN7
        have := hNfl.2.2.2.1 (by omega); omega
      · have := hNsh.1 (by omega); have := hNfl.2.2.1 (by omega); omega
    · intro hM7 hN5
      have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
  have h12 : 12 ≤ L.card → L.card ≤ (shatteredPairs L).card := by
    intro hL12
    by_cases h8 : ∃ x ∈ W, 8 ≤ (L.memberSubfamily x).card ∨ 8 ≤ (L.nonMemberSubfamily x).card
    · obtain ⟨x, hx, hbx⟩ := h8
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hle := hside_le10 x hx
      by_cases hge : (L.nonMemberSubfamily x).card ≤ (L.memberSubfamily x).card
      · have h1 := (hpair_step x hx (link_ac hac x) (hac.subfamily (omit_sub L x))
          (hlink_used x) (homit_used x) hbud hadd hsp hge).1 (by omega)
        have hNne1 : (L.nonMemberSubfamily x).card ≠ 1 := by omega
        simp [hNne1] at h1; exact h1
      · have h1 := (hpair_step x hx (hac.subfamily (omit_sub L x)) (link_ac hac x)
          (homit_used x) (hlink_used x) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
        have hMne1 : (L.memberSubfamily x).card ≠ 1 := by omega
        simp [hMne1] at h1; exact h1
    push Not at h8
    by_cases h76 : ∃ x ∈ W,
        ((L.memberSubfamily x).card = 7 ∧ 6 ≤ (L.nonMemberSubfamily x).card) ∨
        ((L.nonMemberSubfamily x).card = 7 ∧ 6 ≤ (L.memberSubfamily x).card)
    · obtain ⟨x, hx, hbx⟩ := h76
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      rcases hbx with ⟨hM7, hN6⟩ | ⟨hN7, hM6⟩
      · exact (hpair_step x hx (link_ac hac x) (hac.subfamily (omit_sub L x))
          (hlink_used x) (homit_used x) hbud hadd hsp (by have := (h8 x hx).2; omega)).2.2.2.1 hM7 hN6
      · exact (hpair_step x hx (hac.subfamily (omit_sub L x)) (link_ac hac x)
          (homit_used x) (hlink_used x) (by omega) (by omega) (by omega)
          (by have := (h8 x hx).1; omega)).2.2.2.1 hN7 hM6
    push Not at h76
    by_cases h66 : ∃ x ∈ W, (L.memberSubfamily x).card = 6 ∧ (L.nonMemberSubfamily x).card = 6
    · obtain ⟨x, hx, hM6, hN6⟩ := h66
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hMsh := (five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)).1 (by omega)
      have hNsh := (five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)).1 (by omega)
      have hMfl := (split_card_floors (link_ac hac x) (hlink_used x)).2.2.1 (by omega)
      have hNfl := (split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)).2.2.1 (by omega)
      by_cases hspM4 : ((W.erase x).filter fun y => (L.memberSubfamily x).Shatters {y}).card ≤ 4
      · have := (split_four_shat (link_ac hac x) (hlink_used x) hspM4).2 hM6; omega
      by_cases hspN4 : ((W.erase x).filter fun y => (L.nonMemberSubfamily x).Shatters {y}).card ≤ 4
      · have := (split_four_shat (hac.subfamily (omit_sub L x)) (homit_used x) hspN4).2 hN6; omega
      · omega
    push Not at h66
    -- Every x ∈ W has (7, 5) or (5, 7), so L.card = 12 and dx ≥ 4 for all x ∈ W.
    have hL12eq : L.card = 12 := by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < W.card)
      have hadd := card_memberSubfamily_add_card_nonMemberSubfamily x L
      have := h8 x hx; have := h76 x hx; have := h66 x hx; omega
    have hlb : 24 ≤ ∑ x ∈ W, d x := by
      calc 24 = ∑ _x ∈ W, 4 := by rw [sum_const, smul_eq_mul, hW]
        _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
            obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
            have := h8 x hx; have := h76 x hx; have := h66 x hx
            by_cases hM7 : (L.memberSubfamily x).card = 7
            · exact (hpair_step x hx (link_ac hac x) (hac.subfamily (omit_sub L x))
                (hlink_used x) (homit_used x) hbud hadd hsp (by omega)).2.2.2.2 hM7 (by omega)
            · exact (hpair_step x hx (hac.subfamily (omit_sub L x)) (link_ac hac x)
                (homit_used x) (hlink_used x) (by omega) (by omega) (by omega)
                (by omega)).2.2.2.2 (by omega) (by omega)
    omega
  have h9 : 9 ≤ L.card → L.card ≤ (shatteredPairs L).card + 1 := by
    intro hL9
    by_cases hL12 : 12 ≤ L.card
    · have := h12 hL12; omega
    by_cases h7 : ∃ x ∈ W, 7 ≤ (L.memberSubfamily x).card ∨ 7 ≤ (L.nonMemberSubfamily x).card
    · obtain ⟨x, hx, hbx⟩ := h7
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      by_cases hge : (L.nonMemberSubfamily x).card ≤ (L.memberSubfamily x).card
      · by_cases hM8 : 8 ≤ (L.memberSubfamily x).card
        · have h1 := (hpair_step x hx (link_ac hac x) (hac.subfamily (omit_sub L x))
            (hlink_used x) (homit_used x) hbud hadd hsp hge).1 hM8
          split_ifs at h1 <;> omega
        · have hM7' : (L.memberSubfamily x).card = 7 := by omega
          exact (hpair_step x hx (link_ac hac x) (hac.subfamily (omit_sub L x))
            (hlink_used x) (homit_used x) hbud hadd hsp hge).2.2.1 hM7' (by omega) (by omega)
      · by_cases hN8 : 8 ≤ (L.nonMemberSubfamily x).card
        · have h1 := (hpair_step x hx (hac.subfamily (omit_sub L x)) (link_ac hac x)
            (homit_used x) (hlink_used x) (by omega) (by omega) (by omega) (by omega)).1 hN8
          split_ifs at h1 <;> omega
        · have hN7' : (L.nonMemberSubfamily x).card = 7 := by omega
          exact (hpair_step x hx (hac.subfamily (omit_sub L x)) (link_ac hac x)
            (homit_used x) (hlink_used x) (by omega) (by omega) (by omega)
            (by omega)).2.2.1 hN7' (by omega) (by omega)
    push Not at h7
    by_cases h6sp4 : ∃ x ∈ W,
        ((L.memberSubfamily x).card = 6 ∧
          ((W.erase x).filter fun y => (L.memberSubfamily x).Shatters {y}).card ≤ 4) ∨
        ((L.nonMemberSubfamily x).card = 6 ∧
          ((W.erase x).filter fun y => (L.nonMemberSubfamily x).Shatters {y}).card ≤ 4)
    · obtain ⟨x, hx, hbx⟩ := h6sp4
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
      have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
      rcases hbx with ⟨hM6, hsp4⟩ | ⟨hN6, hsp4⟩
      · have hMsh6 := (split_four_shat (link_ac hac x) (hlink_used x) hsp4).2 hM6
        have hMsp4 := hMfl.2.2.1 (by omega)
        by_cases hN5 : (L.nonMemberSubfamily x).card = 5
        · have := hNfl.2.2.1 (by omega)
          rcases shat_or_split_ge (hac.subfamily (omit_sub L x)) (homit_used x) (by omega) with hs1 | hsp5 <;> omega
        by_cases hN4 : (L.nonMemberSubfamily x).card = 4
        · have := hNfl.2.2.1 (by omega); omega
        · have := hNfl.2.1 (by omega); omega
      · have hNsh6 := (split_four_shat (hac.subfamily (omit_sub L x)) (homit_used x) hsp4).2 hN6
        have hNsp4 := hNfl.2.2.1 (by omega)
        by_cases hM5 : (L.memberSubfamily x).card = 5
        · have := hMfl.2.2.1 (by omega)
          rcases shat_or_split_ge (link_ac hac x) (hlink_used x) (by omega) with hs1 | hsp5 <;> omega
        by_cases hM4 : (L.memberSubfamily x).card = 4
        · have := hMfl.2.2.1 (by omega); omega
        · have := hMfl.2.1 (by omega); omega
    push Not at h6sp4
    by_cases hL11 : L.card = 11
    · have hlb : 24 ≤ ∑ x ∈ W, d x := by
        calc 24 = ∑ _x ∈ W, 4 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
              obtain ⟨_, hadd, hsp⟩ := hsplit x hx
              have := h7 x hx; have := h6sp4 x hx
              have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
              have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
              by_cases hM6 : (L.memberSubfamily x).card = 6
              · have := this.1 hM6; have := hNfl.2.2.1 (by omega); omega
              · have := this.2 (by omega); have := hMfl.2.2.1 (by omega); omega
      omega
    · have hlb : 18 ≤ ∑ x ∈ W, d x := by
        calc 18 = ∑ _x ∈ W, 3 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
              obtain ⟨_, hadd, hsp⟩ := hsplit x hx
              have := h7 x hx; have := h6sp4 x hx
              have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
              have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
              by_cases hM6 : (L.memberSubfamily x).card = 6
              · have := this.1 hM6; have := hNfl.2.1 (by omega); omega
              by_cases hN6 : (L.nonMemberSubfamily x).card = 6
              · have := this.2 hN6; have := hMfl.2.1 (by omega); omega
              · have := hMfl.2.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
      omega
  have h8 : 8 ≤ L.card → L.card ≤ (shatteredPairs L).card + 2 := by
    intro hL8
    by_cases hL9 : 9 ≤ L.card
    · have := h9 hL9; omega
    have hL8eq : L.card = 8 := by omega
    by_cases h6 : ∃ x ∈ W, 6 ≤ (L.memberSubfamily x).card ∨ 6 ≤ (L.nonMemberSubfamily x).card
    · obtain ⟨x, hx, hbx⟩ := h6
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
      have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
      rcases hbx with hM6 | hN6
      · by_cases hM8 : (L.memberSubfamily x).card = 8
        · have := (five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)).2.2 (by omega); omega
        by_cases hM7 : (L.memberSubfamily x).card = 7
        · have := five_seven_shat_ge_six (link_ac hac x) (hlink_used x) (hW5 x hx) hM7; omega
        · have hM6' : (L.memberSubfamily x).card = 6 := by omega
          by_cases hsp4 : ((W.erase x).filter fun y => (L.memberSubfamily x).Shatters {y}).card ≤ 4
          · have := (split_four_shat (link_ac hac x) (hlink_used x) hsp4).2 hM6'; omega
          · have := (five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)).1 (by omega)
            have := hNfl.1 (by omega); omega
      · by_cases hN8 : (L.nonMemberSubfamily x).card = 8
        · have := (five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)).2.2 (by omega); omega
        by_cases hN7 : (L.nonMemberSubfamily x).card = 7
        · have := five_seven_shat_ge_six (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx) hN7; omega
        · have hN6' : (L.nonMemberSubfamily x).card = 6 := by omega
          by_cases hsp4 : ((W.erase x).filter fun y => (L.nonMemberSubfamily x).Shatters {y}).card ≤ 4
          · have := (split_four_shat (hac.subfamily (omit_sub L x)) (homit_used x) hsp4).2 hN6'; omega
          · have := (five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)).1 (by omega)
            have := hMfl.1 (by omega); omega
    push Not at h6
    have hlb : 12 ≤ ∑ x ∈ W, d x := by
      calc 12 = ∑ _x ∈ W, 2 := by rw [sum_const, smul_eq_mul, hW]
        _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
            obtain ⟨_, hadd, hsp⟩ := hsplit x hx
            have := h6 x hx
            have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
            have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
            by_cases hM4 : 4 ≤ (L.memberSubfamily x).card
            · have := hMfl.2.2.1 hM4; have := hNfl.2.1 (by omega); omega
            · have := hMfl.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
    omega
  have h7 : 7 ≤ L.card → L.card ≤ (shatteredPairs L).card + 3 := by
    intro hL7
    by_cases hL8 : 8 ≤ L.card
    · have := h8 hL8; omega
    have hL7eq : L.card = 7 := by omega
    by_cases h6 : ∃ x ∈ W, 6 ≤ (L.memberSubfamily x).card ∨ 6 ≤ (L.nonMemberSubfamily x).card
    · obtain ⟨x, hx, hbx⟩ := h6
      obtain ⟨hbud, _, _⟩ := hsplit x hx
      rcases hbx with hM6 | hN6
      · have := (five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)).1 hM6; omega
      · have := (five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)).1 hN6; omega
    push Not at h6
    by_cases h5sp4 : ∃ x ∈ W,
        ((L.memberSubfamily x).card = 5 ∧
          ((W.erase x).filter fun y => (L.memberSubfamily x).Shatters {y}).card ≤ 4) ∨
        ((L.nonMemberSubfamily x).card = 5 ∧
          ((W.erase x).filter fun y => (L.nonMemberSubfamily x).Shatters {y}).card ≤ 4)
    · obtain ⟨x, hx, hbx⟩ := h5sp4
      obtain ⟨hbud, _, _⟩ := hsplit x hx
      rcases hbx with ⟨hM5, hsp4⟩ | ⟨hN5, hsp4⟩
      · have := (split_four_shat (link_ac hac x) (hlink_used x) hsp4).1 hM5; omega
      · have := (split_four_shat (hac.subfamily (omit_sub L x)) (homit_used x) hsp4).1 hN5; omega
    push Not at h5sp4
    have hlb : 12 ≤ ∑ x ∈ W, d x := by
      calc 12 = ∑ _x ∈ W, 2 := by rw [sum_const, smul_eq_mul, hW]
        _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => by
            obtain ⟨_, hadd, hsp⟩ := hsplit x hx
            have := h6 x hx; have := h5sp4 x hx
            have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
            have hNfl := split_card_floors (hac.subfamily (omit_sub L x)) (homit_used x)
            by_cases hM5 : (L.memberSubfamily x).card = 5
            · have := this.1 hM5; have := hNfl.1 (by omega); omega
            by_cases hN5 : (L.nonMemberSubfamily x).card = 5
            · have := this.2 hN5; have := hMfl.1 (by omega); omega
            · by_cases hM4 : (L.memberSubfamily x).card = 4
              · have := hMfl.2.2.1 (by omega); have := hNfl.2.1 (by omega); omega
              · have := hMfl.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
    omega
  exact ⟨h7, h8, h9, h12⟩

/-- Shattered-pair deficit bounds on at most 7 points for VC-2 antichains with `Large 1 A`:
`14 ≤ |A| → |A| ≤ |shat A| + 1` and `8 ≤ |A| → |A| ≤ |shat A| + 4`. -/
theorem seven_shat_deficit_bounds [Fintype α] {A : Finset (Finset α)} {V : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (_hl : Large 1 A)
    (hs : usedPoints A ⊆ V) (hV : V.card = 7) :
    (14 ≤ A.card → A.card ≤ (shatteredPairs A).card + 1) ∧
    (8 ≤ A.card → A.card ≤ (shatteredPairs A).card + 4) := by
  let d (x : α) := ((V.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
  have hsum : ∑ x ∈ V, d x = 2 * (shatteredPairs A).card := sum_deg_shat hs
  have hlink_used (x : α) : usedPoints (A.memberSubfamily x) ⊆ V.erase x := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have homit_used (x : α) : usedPoints (A.nonMemberSubfamily x) ⊆ V.erase x :=
    (omit_used A x).trans (erase_subset_erase x hs)
  have hV6 (x : α) (hx : x ∈ V) : (V.erase x).card = 6 := by
    have := card_erase_add_one hx; omega
  have hsplit (x : α) (hx : x ∈ V) :
      (shatteredPairs (A.memberSubfamily x)).card + (shatteredPairs (A.nonMemberSubfamily x)).card + d x ≤
        (shatteredPairs A).card ∧
      (A.memberSubfamily x).card + (A.nonMemberSubfamily x).card = A.card ∧
      ((V.erase x).filter fun y => (A.memberSubfamily x).Shatters {y}).card +
        ((V.erase x).filter fun y => (A.nonMemberSubfamily x).Shatters {y}).card ≤ 6 + d x := by
    obtain ⟨h1, h2, h3⟩ := gen_split_shat_lb hac hv hs hx
    rw [hV6 x hx] at h3
    exact ⟨h1, h2, h3⟩
  have hMvc (x : α) : (A.memberSubfamily x).vcDim ≤ 2 :=
    subfamily_vc (project_vc hv x) (fun S hS =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩)
  have hNvc (x : α) : (A.nonMemberSubfamily x).vcDim ≤ 2 := subfamily_vc hv (omit_sub A x)
  have h14 : 14 ≤ A.card → A.card ≤ (shatteredPairs A).card + 1 := by
    intro hA14
    -- Helper: if some coordinate x has a side M with M.card ≥ N.card and is not in the three
    -- balanced edge cases ((8,6) with spM=6, (8,7), (7,7)), we directly conclude A.card ≤ shat + 1.
    have hgood (x : α) (hx : x ∈ V) {M N : Finset (Finset α)}
        (hMac : IsAC M) (hMvc : M.vcDim ≤ 2) (hNac : IsAC N) (hNvc' : N.vcDim ≤ 2)
        (hMu : usedPoints M ⊆ V.erase x) (hNu : usedPoints N ⊆ V.erase x)
        (hbud : (shatteredPairs M).card + (shatteredPairs N).card + d x ≤ (shatteredPairs A).card)
        (hadd : M.card + N.card = A.card)
        (hsp : ((V.erase x).filter fun y => M.Shatters {y}).card +
               ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 6 + d x)
        (hge : N.card ≤ M.card) :
        A.card ≤ (shatteredPairs A).card + 1 ∨ 4 ≤ d x := by
      have hMsh := six_shat_sharp hMac hMvc hMu (hV6 x hx)
      have hNsh := six_shat_sharp hNac hNvc' hNu (hV6 x hx)
      have hMfl := split_card_floors hMac hMu
      have hNfl := split_card_floors hNac hNu
      by_cases hN8 : 8 ≤ N.card
      · have := hMsh.2.1 (by omega); have := hNsh.2.1 hN8
        have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.2.1 (by omega); left; omega
      by_cases hN7 : N.card = 7
      · by_cases hM9 : 9 ≤ M.card
        · have := hMsh.2.2.1 hM9; have := hNsh.1 (by omega)
          have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.2.1 (by omega); left; omega
        · have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.2.1 (by omega); right; omega
      by_cases hN6 : N.card = 6
      · by_cases hspN4 : ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 4
        · have hN6s := (split_four_shat hNac hNu hspN4).2 hN6
          have := hMsh.2.1 (by omega); have := hMfl.2.2.2.1 (by omega)
          have := hNfl.2.2.1 (by omega); left; omega
        · have hspN5 : 5 ≤ ((V.erase x).filter fun y => N.Shatters {y}).card := by omega
          rcases shat_or_split_ge hNac hNu (by omega) with hNsh1 | hspN6
          · by_cases hM9 : 9 ≤ M.card
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); left; omega
              · have := hMsh.2.2.1 hM9; left; omega
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); left; omega
              · right; omega
          · by_cases hM9 : 9 ≤ M.card
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); left; omega
              · have := hMsh.2.2.1 hM9; left; omega
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); left; omega
              · right; omega
      by_cases hN5 : N.card = 5
      · have := hNfl.2.2.1 (by omega)
        rcases shat_or_split_ge hNac hNu (by omega) with hNsh1 | hspN5
        · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
          · have := split_five_shat hMac hMu hspM5 (by omega)
            have := hMfl.2.2.2.1 (by omega); left; omega
          · have := hMsh.2.2.1 (by omega); left; omega
        · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
          · have := split_five_shat hMac hMu hspM5 (by omega)
            have := hMfl.2.2.2.1 (by omega); left; omega
          · have := hMsh.2.2.1 (by omega); left; omega
      by_cases hN4 : N.card = 4
      · have := hNfl.2.2.1 (by omega)
        by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
        · have := split_five_shat hMac hMu hspM5 (by omega)
          have := hMfl.2.2.2.1 (by omega); left; omega
        · have := hMsh.2.2.1 (by omega); left; omega
      by_cases hN3 : N.card = 3
      · have := hNfl.2.1 (by omega); have := hMfl.2.2.2.2 (by omega)
        have := hMsh.2.2.1 (by omega); left; omega
      by_cases hN2 : N.card = 2
      · have := hNfl.1 (by omega); have := hMfl.2.2.2.2 (by omega)
        have := hMsh.2.2.2 (by omega); left; omega
      · -- N.card ≤ 1, so M.card ≥ 13 ≥ 12.
        have := hMsh.2.2.2 (by omega); left; omega
    by_cases hdone : ∃ x ∈ V, ¬ (4 ≤ d x)
    · obtain ⟨x, hx, hlt⟩ := hdone
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      by_cases hge : (A.nonMemberSubfamily x).card ≤ (A.memberSubfamily x).card
      · exact (hgood x hx (link_ac hac x) (hMvc x) (hac.subfamily (omit_sub A x)) (hNvc x)
          (hlink_used x) (homit_used x) hbud hadd hsp hge).resolve_right hlt
      · exact (hgood x hx (hac.subfamily (omit_sub A x)) (hNvc x) (link_ac hac x) (hMvc x)
          (homit_used x) (hlink_used x) (by omega) (by omega) (by omega) (by omega)).resolve_right hlt
    push Not at hdone
    -- Note: if A.card ≥ 16, no split can land in (8,6),(8,7),(7,7); check directly!
    by_cases h16 : 16 ≤ A.card
    · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < V.card)
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hge_or : (A.nonMemberSubfamily x).card ≤ (A.memberSubfamily x).card ∨
          (A.memberSubfamily x).card ≤ (A.nonMemberSubfamily x).card := le_total _ _
      have h16_side {M N : Finset (Finset α)} (hMac : IsAC M) (hMvc : M.vcDim ≤ 2)
          (hNac : IsAC N) (hNvc' : N.vcDim ≤ 2)
          (hMu : usedPoints M ⊆ V.erase x) (hNu : usedPoints N ⊆ V.erase x)
          (hbud' : (shatteredPairs M).card + (shatteredPairs N).card + d x ≤ (shatteredPairs A).card)
          (hadd' : M.card + N.card = A.card)
          (hsp' : ((V.erase x).filter fun y => M.Shatters {y}).card +
                  ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 6 + d x)
          (hge' : N.card ≤ M.card) : A.card ≤ (shatteredPairs A).card + 1 := by
        have hMsh := six_shat_sharp hMac hMvc hMu (hV6 x hx)
        have hNsh := six_shat_sharp hNac hNvc' hNu (hV6 x hx)
        have hMfl := split_card_floors hMac hMu
        have hNfl := split_card_floors hNac hNu
        by_cases hN8 : 8 ≤ N.card
        · have := hMsh.2.1 (by omega); have := hNsh.2.1 hN8
          have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.2.1 (by omega); omega
        by_cases hN7 : N.card = 7
        · have := hMsh.2.2.1 (by omega); have := hNsh.1 (by omega)
          have := hMfl.2.2.2.1 (by omega); have := hNfl.2.2.2.1 (by omega); omega
        by_cases hN6 : N.card = 6
        · by_cases hspN4 : ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 4
          · have := (split_four_shat hNac hNu hspN4).2 hN6
            have := hMsh.2.2.1 (by omega); have := hMfl.2.2.2.1 (by omega)
            have := hNfl.2.2.1 (by omega); omega
          · rcases shat_or_split_ge hNac hNu (by omega) with _ | _
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); omega
              · have := hMsh.2.2.1 (by omega); omega
            · by_cases hspM5 : ((V.erase x).filter fun y => M.Shatters {y}).card ≤ 5
              · have := split_five_shat hMac hMu hspM5 (by omega)
                have := hMfl.2.2.2.1 (by omega); omega
              · have := hMsh.2.2.1 (by omega); omega
        by_cases hN5 : N.card = 5
        · have := hNfl.2.2.1 (by omega); have := hMfl.2.2.2.2 (by omega)
          have := hMsh.2.2.1 (by omega)
          rcases shat_or_split_ge hNac hNu (by omega) with _ | _ <;> omega
        by_cases hN4 : N.card = 4
        · have := hNfl.2.2.1 (by omega); have := hMfl.2.2.2.2 (by omega)
          have := hMsh.2.2.2 (by omega); omega
        by_cases hN3 : N.card = 3
        · have := hNfl.2.1 (by omega); have := hMfl.2.2.2.2 (by omega)
          have := hMsh.2.2.2 (by omega); omega
        by_cases hN2 : N.card = 2
        · have := hNfl.1 (by omega); have := hMfl.2.2.2.2 (by omega)
          have := hMsh.2.2.2 (by omega); omega
        · have := hMsh.2.2.2 (by omega); omega
      rcases hge_or with hge | hge
      · exact h16_side (link_ac hac x) (hMvc x) (hac.subfamily (omit_sub A x)) (hNvc x)
          (hlink_used x) (homit_used x) hbud hadd hsp hge
      · exact h16_side (hac.subfamily (omit_sub A x)) (hNvc x) (link_ac hac x) (hMvc x)
          (homit_used x) (hlink_used x) (by omega) (by omega) (by omega) hge
    have hlb : 28 ≤ ∑ x ∈ V, d x := by
      calc 28 = ∑ _x ∈ V, 4 := by rw [sum_const, smul_eq_mul, hV]
        _ ≤ ∑ x ∈ V, d x := sum_le_sum hdone
    omega
  have h8 : 8 ≤ A.card → A.card ≤ (shatteredPairs A).card + 4 := by
    intro hA8
    by_cases hA14 : 14 ≤ A.card
    · have := h14 hA14; omega
    -- Now 8 ≤ A.card ≤ 13.
    have hkill_ge7 (x : α) (hx : x ∈ V) {M N : Finset (Finset α)}
        (hMac : IsAC M) (hMvc : M.vcDim ≤ 2) (hNac : IsAC N) (hNvc' : N.vcDim ≤ 2)
        (hMu : usedPoints M ⊆ V.erase x) (hNu : usedPoints N ⊆ V.erase x)
        (hbud : (shatteredPairs M).card + (shatteredPairs N).card + d x ≤ (shatteredPairs A).card)
        (hadd : M.card + N.card = A.card)
        (hsp : ((V.erase x).filter fun y => M.Shatters {y}).card +
               ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 6 + d x)
        (hM7 : 7 ≤ M.card) (hge : N.card ≤ M.card) :
        A.card ≤ (shatteredPairs A).card + 4 := by
      have hMsh := six_shat_sharp hMac hMvc hMu (hV6 x hx)
      have hMfl := split_card_floors hMac hMu
      have hNfl := split_card_floors hNac hNu
      have hMsp5 := hMfl.2.2.2.1 hM7
      by_cases hM12 : 12 ≤ M.card
      · have := hMsh.2.2.2 hM12; omega
      by_cases hM9 : 9 ≤ M.card
      · have := hMsh.2.2.1 hM9
        by_cases hN4 : 4 ≤ N.card
        · have := hNfl.2.2.1 hN4; omega
        · omega
      by_cases hM8 : M.card = 8
      · have := hMsh.2.1 (by omega)
        by_cases hN4 : 4 ≤ N.card
        · have := hNfl.2.2.1 hN4; omega
        by_cases hN3 : N.card = 3
        · have := hNfl.2.1 (by omega); omega
        · omega
      · have hM7' : M.card = 7 := by omega
        have := hMsh.1 (by omega)
        by_cases hN6 : N.card = 6
        · by_cases hspN4 : ((V.erase x).filter fun y => N.Shatters {y}).card ≤ 4
          · have := (split_four_shat hNac hNu hspN4).2 hN6; omega
          · rcases shat_or_split_ge hNac hNu (by omega) with _ | _ <;> omega
        by_cases hN5 : N.card = 5
        · have := hNfl.2.2.1 (by omega)
          rcases shat_or_split_ge hNac hNu (by omega) with _ | _ <;> omega
        by_cases hN4 : N.card = 4
        · have := hNfl.2.2.1 (by omega); omega
        by_cases hN3 : N.card = 3
        · have := hNfl.2.1 (by omega); omega
        by_cases hN2 : N.card = 2
        · have := hNfl.1 (by omega); omega
        · omega
    by_cases h7 : ∃ x ∈ V, 7 ≤ (A.memberSubfamily x).card ∨ 7 ≤ (A.nonMemberSubfamily x).card
    · obtain ⟨x, hx, hbx⟩ := h7
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      by_cases hge : (A.nonMemberSubfamily x).card ≤ (A.memberSubfamily x).card
      · exact hkill_ge7 x hx (link_ac hac x) (hMvc x) (hac.subfamily (omit_sub A x)) (hNvc x)
          (hlink_used x) (homit_used x) hbud hadd hsp (by omega) hge
      · exact hkill_ge7 x hx (hac.subfamily (omit_sub A x)) (hNvc x) (link_ac hac x) (hMvc x)
          (homit_used x) (hlink_used x) (by omega) (by omega) (by omega) (by omega) (by omega)
    push Not at h7
    by_cases h6sp4 : ∃ x ∈ V,
        ((A.memberSubfamily x).card = 6 ∧
          ((V.erase x).filter fun y => (A.memberSubfamily x).Shatters {y}).card ≤ 4) ∨
        ((A.nonMemberSubfamily x).card = 6 ∧
          ((V.erase x).filter fun y => (A.nonMemberSubfamily x).Shatters {y}).card ≤ 4)
    · obtain ⟨x, hx, hbx⟩ := h6sp4
      obtain ⟨hbud, hadd, hsp⟩ := hsplit x hx
      have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
      have hNfl := split_card_floors (hac.subfamily (omit_sub A x)) (homit_used x)
      rcases hbx with ⟨hM6, hsp4⟩ | ⟨hN6, hsp4⟩
      · have h6s := (split_four_shat (link_ac hac x) (hlink_used x) hsp4).2 hM6
        by_cases hA11 : 11 ≤ A.card
        · have := hMfl.2.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
        · omega
      · have h6s := (split_four_shat (hac.subfamily (omit_sub A x)) (homit_used x) hsp4).2 hN6
        by_cases hA11 : 11 ≤ A.card
        · have := hNfl.2.2.1 (by omega); have := hMfl.2.2.1 (by omega); omega
        · omega
    push Not at h6sp4
    -- Every x ∈ V has both sides ≤ 6, and any 6-side has sp ≥ 5.
    have hA12 : A.card ≤ 12 := by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < V.card)
      have hadd := card_memberSubfamily_add_card_nonMemberSubfamily x A
      have := h7 x hx; omega
    by_cases hA11 : 11 ≤ A.card
    · have hlb : 21 ≤ ∑ x ∈ V, d x := by
        calc 21 = ∑ _x ∈ V, 3 := by rw [sum_const, smul_eq_mul, hV]
          _ ≤ ∑ x ∈ V, d x := sum_le_sum fun x hx => by
              obtain ⟨_, hadd, hsp⟩ := hsplit x hx
              have := h7 x hx; have := h6sp4 x hx
              have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
              have hNfl := split_card_floors (hac.subfamily (omit_sub A x)) (homit_used x)
              by_cases hM6 : (A.memberSubfamily x).card = 6
              · have := this.1 hM6; have := hNfl.2.2.1 (by omega); omega
              · have := this.2 (by omega); have := hMfl.2.2.1 (by omega); omega
      omega
    by_cases hA9 : 9 ≤ A.card
    · have hlb : 14 ≤ ∑ x ∈ V, d x := by
        calc 14 = ∑ _x ∈ V, 2 := by rw [sum_const, smul_eq_mul, hV]
          _ ≤ ∑ x ∈ V, d x := sum_le_sum fun x hx => by
              obtain ⟨_, hadd, hsp⟩ := hsplit x hx
              have := h7 x hx; have := h6sp4 x hx
              have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
              have hNfl := split_card_floors (hac.subfamily (omit_sub A x)) (homit_used x)
              by_cases hM6 : (A.memberSubfamily x).card = 6
              · have := this.1 hM6; have := hNfl.2.1 (by omega); omega
              by_cases hN6 : (A.nonMemberSubfamily x).card = 6
              · have := this.2 hN6; have := hMfl.2.1 (by omega); omega
              · have := hMfl.2.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
      omega
    · have hA8eq : A.card = 8 := by omega
      have hlb : 7 ≤ ∑ x ∈ V, d x := by
        calc 7 = ∑ _x ∈ V, 1 := by rw [sum_const, smul_eq_mul, hV]
          _ ≤ ∑ x ∈ V, d x := sum_le_sum fun x hx => by
              obtain ⟨_, hadd, hsp⟩ := hsplit x hx
              have := h7 x hx; have := h6sp4 x hx
              have hMfl := split_card_floors (link_ac hac x) (hlink_used x)
              have hNfl := split_card_floors (hac.subfamily (omit_sub A x)) (homit_used x)
              by_cases hM6 : (A.memberSubfamily x).card = 6
              · have := this.1 hM6; have := hNfl.1 (by omega); omega
              by_cases hN6 : (A.nonMemberSubfamily x).card = 6
              · have := this.2 hN6; have := hMfl.1 (by omega); omega
              by_cases hM4 : 4 ≤ (A.memberSubfamily x).card
              · have := hMfl.2.2.1 hM4; have := hNfl.2.1 (by omega); omega
              · have := hMfl.2.1 (by omega); have := hNfl.2.2.1 (by omega); omega
      omega
  exact ⟨h14, h8⟩

private theorem compl_ac' {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) (hac : IsAC F) : IsAC (F.image (Q \ ·)) := fun X hX Y hY hXY => by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
  have hBA : B ⊆ A := fun j hj => by
    by_contra hnj
    exact (mem_sdiff.mp (hXY (mem_sdiff.mpr ⟨hsub B hB hj, hnj⟩))).2 hj
  rw [hac _ hB _ hA hBA]

private theorem compl_vc' {F : Finset (Finset α)} {Q : Finset α} {d : ℕ}
    (hv : F.vcDim ≤ d) : (F.image (Q \ ·)).vcDim ≤ d := by
  refine vc_iff.mpr fun T hsh => ?_
  obtain ⟨X0, hX0, hTX0⟩ := hsh.exists_superset
  have hTQ : T ⊆ Q := hTX0.trans (by obtain ⟨A, _, rfl⟩ := mem_image.mp hX0; exact sdiff_subset)
  refine vc_iff.mp hv T fun P hP => ?_
  obtain ⟨X, hX, hEq⟩ := hsh (sdiff_subset : T \ P ⊆ T)
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  refine ⟨A, hA, ?_⟩
  ext j; have h1 := Finset.ext_iff.mp hEq j
  simp only [mem_inter, mem_sdiff] at h1 ⊢
  constructor
  · rintro ⟨hjT, hjA⟩; by_contra hnjP; exact (h1.mpr ⟨hjT, hnjP⟩).2.2 hjA
  · intro hjP; refine ⟨hP hjP, ?_⟩; by_contra hnjA
    exact (h1.mp ⟨hP hjP, hTQ (hP hjP), hnjA⟩).2 hjP

private theorem compl_card' {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) : (F.image (Q \ ·)).card = F.card :=
  card_image_of_injOn fun A hA B hB he => by
    have hinvol (X : Finset α) (hX : X ⊆ Q) : Q \ (Q \ X) = X := by
      ext j; simp only [mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by by_contra hn; exact h2 ⟨h1, hn⟩,
        fun h => ⟨hX h, fun h2 => h2.2 h⟩⟩
    have := congrArg (Q \ ·) he
    rwa [hinvol A (hsub A hA), hinvol B (hsub B hB)] at this

/-- No VC-2 antichain of size 27 on 8 points has all member sizes in `{3, 4, 5}`. -/
theorem interior_eight_ne_27 [Fintype α] {F : Finset (Finset α)} {Q : Finset α}
    (hQ : Q.card = 8) (hsub : ∀ A ∈ F, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ 5)
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hF27 : F.card = 27) : False := by
  have hl : Large 2 F := fun A hA => (hsub A hA).2.1
  have hused_sub : usedPoints F ⊆ Q := fun j hj => by
    obtain ⟨A, hA, hjA⟩ := mem_used.mp hj; exact (hsub A hA).1 hjA
  have hsh_sub : shadow 2 F ⊆ Q.powersetCard 2 := fun E hE => by
    obtain ⟨hEc, A, hA, hEA⟩ := mem_shadow.mp hE
    exact mem_powersetCard.mpr ⟨hEA.trans (hsub A hA).1, hEc⟩
  have hgap : (shadow 2 F).card ≤ F.card + 1 :=
    (card_le_card hsh_sub).trans (by rw [card_powersetCard, hQ, hF27]; decide)
  have hused_eq : usedPoints F = Q := eq_of_subset_of_card_le hused_sub (by
    by_contra! hlt
    have h7 : (usedPoints F).card ≤ 7 := by omega
    have hsh21 : (shadow 2 F).card ≤ 21 :=
      (card_le_card (fun E hE => by
        obtain ⟨hEc, A, hA, hEA⟩ := mem_shadow.mp hE
        exact mem_powersetCard.mpr ⟨hEA.trans (in_used hA), hEc⟩ :
          shadow 2 F ⊆ (usedPoints F).powersetCard 2)).trans
        (by rw [card_powersetCard]; exact (Nat.choose_le_choose 2 h7).trans (by decide))
    have hle := (dimension_two_shadow (card_pos.mp (by omega)) hac hv hl).1
    omega)
  have hcomp := eight_complete hac hv hl hgap (by rw [hused_eq, hQ])
  have homit_le19 : ∀ (G : Finset (Finset α)),
      (∀ A ∈ G, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ 5) → IsAC G → G.vcDim ≤ 2 → G.card = 27 →
      ∀ u ∈ Q, (G.nonMemberSubfamily u).card ≤ 19 := by
    intro G hGsub hGac hGvc hG27 u huQ
    have hGl : Large 2 G := fun A hA => (hGsub A hA).2.1
    have hGused_sub : usedPoints G ⊆ Q := fun j hj => by
      obtain ⟨A, hA, hjA⟩ := mem_used.mp hj; exact (hGsub A hA).1 hjA
    have hGsh_sub : shadow 2 G ⊆ Q.powersetCard 2 := fun E hE => by
      obtain ⟨hEc, A, hA, hEA⟩ := mem_shadow.mp hE
      exact mem_powersetCard.mpr ⟨hEA.trans (hGsub A hA).1, hEc⟩
    have hGgap : (shadow 2 G).card ≤ G.card + 1 :=
      (card_le_card hGsh_sub).trans (by rw [card_powersetCard, hQ, hG27]; decide)
    have hGused_eq : usedPoints G = Q := eq_of_subset_of_card_le hGused_sub (by
      by_contra! hlt
      have h7 : (usedPoints G).card ≤ 7 := by omega
      have hsh21 : (shadow 2 G).card ≤ 21 :=
        (card_le_card (fun E hE => by
          obtain ⟨hEc, A, hA, hEA⟩ := mem_shadow.mp hE
          exact mem_powersetCard.mpr ⟨hEA.trans (in_used hA), hEc⟩ :
            shadow 2 G ⊆ (usedPoints G).powersetCard 2)).trans
          (by rw [card_powersetCard]; exact (Nat.choose_le_choose 2 h7).trans (by decide))
      have hle := (dimension_two_shadow (card_pos.mp (by omega)) hGac hGvc hGl).1
      omega)
    have hGcomp := eight_complete hGac hGvc hGl hGgap (by rw [hGused_eq, hQ])
    have hnbr7 : (nbr u G).card = 7 := by
      have heq : nbr u G = Q.erase u := by
        ext v; rw [mem_erase]
        constructor
        · intro hv'; exact ⟨(mem_nbr.mp hv').1, hGused_eq ▸ (mem_filter.mp hv').1⟩
        · rintro ⟨hvu, hvQ⟩; exact hGcomp u (hGused_eq.symm ▸ huQ) v (hGused_eq.symm ▸ hvQ) hvu.symm
      rw [heq]; have := card_erase_add_one huQ; omega
    by_contra! h20
    have hNu_used : usedPoints (G.nonMemberSubfamily u) ⊆ Q.erase u :=
      (omit_used G u).trans (erase_subset_erase u hGused_sub)
    have hNu_le7 : (usedPoints (G.nonMemberSubfamily u)).card ≤ 7 :=
      (card_le_card hNu_used).trans (by have := card_erase_add_one huQ; omega)
    have hNu_sh21 : (shadow 2 (G.nonMemberSubfamily u)).card ≤ 21 :=
      (card_le_card (fun E hE => by
        obtain ⟨hEc, A, hA, hEA⟩ := mem_shadow.mp hE
        exact mem_powersetCard.mpr ⟨hEA.trans (in_used hA), hEc⟩ :
          shadow 2 (G.nonMemberSubfamily u) ⊆ (usedPoints (G.nonMemberSubfamily u)).powersetCard 2)).trans
        (by rw [card_powersetCard]; exact (Nat.choose_le_choose 2 hNu_le7).trans (by decide))
    have hcls := seven_gap_one_classify (card_pos.mp (by omega))
      (hGac.subfamily (omit_sub G u)) (subfamily_vc hGvc (omit_sub G u))
      (hGl.subfamily (omit_sub G u)) (by omega) hNu_le7
    have hcls' : Layer 2 (G.nonMemberSubfamily u) ∨
        ∃ (r : ℕ) (U X : Finset α), 3 ≤ r ∧ U.card = r + 2 ∧ X ∈ U.powersetCard r ∧
          G.nonMemberSubfamily u = U.powersetCard r \ {X} :=
      hcls.imp id fun ⟨r, X, hr, hU, hX, hEq⟩ => ⟨r, usedPoints (G.nonMemberSubfamily u), X, hr, hU, hX, hEq⟩
    have hnd := nondeletable_of_layer_minus_one_classify hGac hGvc hGl hGgap
      (hGused_eq.symm ▸ huQ) hcls'
    have hadd := card_memberSubfamily_add_card_nonMemberSubfamily u G
    omega
  obtain ⟨u, huQ⟩ := card_pos.mp (by omega : 0 < Q.card)
  have hNu_le19 : (F.nonMemberSubfamily u).card ≤ 19 := homit_le19 F hsub hac hv hF27 u huQ
  -- Apply the same bound to the complement family `Fc = F.image (Q \ ·)` to get `|F_u| ≤ 19`.
  let Fc := F.image (Q \ ·)
  have hFc_sub : ∀ B ∈ Fc, B ⊆ Q ∧ 3 ≤ B.card ∧ B.card ≤ 5 := fun B hB => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have ⟨hAQ, hlo, hhi⟩ := hsub A hA
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQ]; omega,
      by rw [card_sdiff_of_subset hAQ, hQ]; omega⟩
  have hFc_Nu_le19 : (Fc.nonMemberSubfamily u).card ≤ 19 :=
    homit_le19 Fc hFc_sub (compl_ac' (fun A hA => (hsub A hA).1) hac) (compl_vc' hv)
      ((compl_card' (fun A hA => (hsub A hA).1)).trans hF27) u huQ
  have hMu_le19 : (F.memberSubfamily u).card ≤ 19 := by
    have hle : (F.memberSubfamily u).card ≤ (Fc.nonMemberSubfamily u).card :=
      card_le_card_of_injOn (fun A => Q \ insert u A)
        (fun A hA => by
          obtain ⟨hmem, _⟩ := mem_memberSubfamily.mp hA
          exact mem_nonMemberSubfamily.mpr ⟨mem_image_of_mem _ hmem,
            fun hm => (mem_sdiff.mp hm).2 (mem_insert_self _ _)⟩)
        (fun A1 h1 A2 h2 he => by
          obtain ⟨hm1, hn1⟩ := mem_memberSubfamily.mp h1
          obtain ⟨hm2, hn2⟩ := mem_memberSubfamily.mp h2
          have hinvol (X : Finset α) (hX : X ⊆ Q) : Q \ (Q \ X) = X := by
            ext j; simp only [mem_sdiff]; exact ⟨fun ⟨h1', h2'⟩ => by by_contra hn; exact h2' ⟨h1', hn⟩,
              fun h => ⟨hX h, fun h2' => h2'.2 h⟩⟩
          have h12 : insert u A1 = insert u A2 := by
            have := congrArg (Q \ ·) he
            rwa [hinvol _ (hsub _ hm1).1, hinvol _ (hsub _ hm2).1] at this
          have := congrArg (·.erase u) h12
          simpa [erase_insert hn1, erase_insert hn2] using this)
    omega
  have hadd := card_memberSubfamily_add_card_nonMemberSubfamily u F
  have hV7 : (Q.erase u).card = 7 := by have := card_erase_add_one huQ; omega
  have hMu_used : usedPoints (F.memberSubfamily u) ⊆ Q.erase u := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnu⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnu (e ▸ hjb), (hsub _ hmem).1 (mem_insert_of_mem hjb)⟩
  have hNu_used : usedPoints (F.nonMemberSubfamily u) ⊆ Q.erase u :=
    (omit_used F u).trans (erase_subset_erase u hused_sub)
  have hMu_vc : (F.memberSubfamily u).vcDim ≤ 2 :=
    subfamily_vc (project_vc hv u) (fun S hS =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩)
  have hNu_vc : (F.nonMemberSubfamily u).vcDim ≤ 2 := subfamily_vc hv (omit_sub F u)
  have hMu_l1 : Large 1 (F.memberSubfamily u) := link_min hl u
  have hNu_l1 : Large 1 (F.nonMemberSubfamily u) := fun A hA =>
    le_trans (by decide : 2 ≤ 3) (hl A (omit_sub F u hA))
  have hMbd := seven_shat_deficit_bounds (link_ac hac u) hMu_vc hMu_l1 hMu_used hV7
  have hNbd := seven_shat_deficit_bounds (hac.subfamily (omit_sub F u)) hNu_vc hNu_l1 hNu_used hV7
  have hdisj : Disjoint (shatteredPairs (F.memberSubfamily u))
      (shatteredPairs (F.nonMemberSubfamily u)) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1) (mem_shatterer.mp (mem_filter.mp h2).1)
  have hsh_sum21 : (shatteredPairs (F.memberSubfamily u)).card +
      (shatteredPairs (F.nonMemberSubfamily u)).card ≤ 21 := by
    have hsub2 : shatteredPairs (F.memberSubfamily u) ∪ shatteredPairs (F.nonMemberSubfamily u) ⊆
        (Q.erase u).powersetCard 2 := union_subset
      (fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
        exact mem_powersetCard.mpr ⟨hEB.trans ((in_used hB).trans hMu_used), hEc⟩)
      (fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
        exact mem_powersetCard.mpr ⟨hEB.trans ((in_used hB).trans hNu_used), hEc⟩)
    have hc := card_le_card hsub2
    rw [card_union_of_disjoint hdisj, card_powersetCard, hV7,
      show Nat.choose 7 2 = 21 by decide] at hc
    exact hc
  by_cases hM14 : 14 ≤ (F.memberSubfamily u).card
  · have := hMbd.1 hM14; have := hNbd.2 (by omega); omega
  · have := hMbd.2 (by omega); have := hNbd.1 (by omega); omega

/-- Unified triple-shattering kill when a VC-2 family contains a complete layer `U^(r)`
(or `U^(r) \ {X}`) with `r ≥ 3`, `|U| = r + 2`, plus a cross-pair `{y, e}` (`y ∉ U, e ∈ U`,
with `e ∉ X` in the omission case). -/
private theorem shatter_of_cross_pair_and_layer {G : Finset (Finset α)} {U X : Finset α}
    {r : ℕ} {y e : α}
    (hr : 3 ≤ r) (hU : U.card = r + 2) (hnyU : y ∉ U) (heU : e ∈ U)
    (hye : ({y, e} : Finset α) ∈ G)
    (hH_sub : U.powersetCard r \ {X} ⊆ G) (hneX : e ∉ X) :
    ¬ G.vcDim ≤ 2 := by
  intro hv
  have her_card : (U.erase e).card = r + 1 := by have := card_erase_add_one heU; omega
  have hT_exists : ∃ T ∈ (U.erase e).powersetCard 3, T ≠ X := by
    have h4 : 4 ≤ ((U.erase e).powersetCard 3).card := by
      rw [card_powersetCard, her_card]
      exact (show 4 = Nat.choose 4 3 by decide).trans_le (Nat.choose_le_choose 3 (by omega))
    obtain ⟨T1, hT1, T2, hT2, hne⟩ := one_lt_card.mp (by omega : 1 < ((U.erase e).powersetCard 3).card)
    by_cases h1 : T1 = X
    · exact ⟨T2, hT2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨T1, hT1, h1⟩
  obtain ⟨T, hTp, hTneX⟩ := hT_exists
  obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hTp
  have hTU : T ⊆ U := hTsub.trans (erase_subset _ _)
  have hneT : e ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  have hUTc : (U \ T).card = r - 1 := by rw [card_sdiff_of_subset hTU, hU, hTc]; omega
  have heUT : e ∈ U \ T := mem_sdiff.mpr ⟨heU, hneT⟩
  have hsh : G.Shatters T := fun S hST => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨{y, e}, hye, ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hjT, rfl | rfl⟩
      · exact hnyU (hTU hjT)
      · exact hneT hjT
    · have hSc_pos : 1 ≤ S.card := card_pos.mpr hSne
      have hSc_le : S.card ≤ 3 := hTc ▸ card_le_card hST
      by_cases hfull : S.card = r
      · have hSeq : S = T := eq_of_subset_of_card_le hST (by omega)
        rw [hSeq]
        exact ⟨T, hH_sub (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hTU, by omega⟩,
          fun hm => hTneX (mem_singleton.mp hm)⟩), inter_self _⟩
      · have hrem : r - S.card - 1 ≤ ((U \ T).erase e).card := by
          have := card_erase_add_one heUT; omega
        obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq hrem
        have hdisjSR : Disjoint S (insert e R) := disjoint_left.mpr fun j hjS hjR => by
          rcases mem_insert.mp hjR with rfl | hjR'
          · exact hneT (hST hjS)
          · exact (mem_sdiff.mp (mem_of_mem_erase (hRsub hjR'))).2 (hST hjS)
        have hneR : e ∉ R := fun h => (mem_erase.mp (hRsub h)).1 rfl
        have hmem_pow : S ∪ insert e R ∈ U.powersetCard r := mem_powersetCard.mpr
          ⟨union_subset (hST.trans hTU) (insert_subset_iff.mpr
            ⟨heU, hRsub.trans ((erase_subset _ _).trans sdiff_subset)⟩), by
            rw [card_union_of_disjoint hdisjSR, card_insert_of_notMem hneR, hRc]; omega⟩
        have hneX' : S ∪ insert e R ≠ X := fun he =>
          hneX (he ▸ mem_union_right _ (mem_insert_self _ _))
        refine ⟨S ∪ insert e R, hH_sub (mem_sdiff.mpr ⟨hmem_pow, fun hm => hneX' (mem_singleton.mp hm)⟩), ?_⟩
        ext j; simp only [mem_inter, mem_union, mem_insert]
        constructor
        · rintro ⟨hjT, hjS | rfl | hjR⟩
          · exact hjS
          · exact (hneT hjT).elim
          · exact ((mem_sdiff.mp (mem_of_mem_erase (hRsub hjR))).2 hjT).elim
        · intro hjS; exact ⟨hST hjS, Or.inl hjS⟩
  have := hsh.card_le_vcDim.trans hv
  omega

/-- Every nonempty gap-one VC-two antichain with all member sizes at least 3 using
at most 8 points is either a complete layer or a single-omission layer
`Q.powersetCard r \ {X}` with `3 ≤ r`, `Q.card = r + 2`, and `X ∈ Q.powersetCard r`. -/
theorem eight_gap_one_classify [Fintype α]
    {F : Finset (Finset α)} (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 8) :
    Layer 2 F ∨
      ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r + 2 ∧
        X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} := by
  by_cases h7 : (usedPoints F).card ≤ 7
  · exact seven_gap_one_classify hne hac hv hl hgap h7
  let Q := usedPoints F
  have hQ8 : Q.card = 8 := by change (usedPoints F).card = 8; omega
  have hcomp := eight_complete hac hv hl hgap hsize
  have hsh_eq : shadow 2 F = Q.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, A, hA, hEA⟩; exact ⟨hEA.trans (in_used hA), hc⟩
    · rintro ⟨hEQ, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, A, hA, hxA, hyA⟩ := mem_nbr.mp (hcomp x (hEQ hx) y (hEQ hy) hxy)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])
      exact ⟨hEc, A, hA, hE_eq ▸ insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩⟩
  have hsh28 : (shadow 2 F).card = 28 := by
    rw [hsh_eq, card_powersetCard, hQ8]; decide
  have hle := (dimension_two_shadow hne hac hv hl).1
  by_cases heq : F.card = (shadow 2 F).card
  · exact Or.inl ((dimension_two_shadow hne hac hv hl).2.mp heq)
  right
  have hF27 : F.card = 27 := by omega
  -- Every member of F has size ≤ 6.
  have hle6 : ∀ A ∈ F, A.card ≤ 6 := fun A hA => by
    have hAQ : A ⊆ Q := in_used hA
    have hle8 : A.card ≤ 8 := hQ8 ▸ card_le_card hAQ
    by_contra! h7'
    have hcases : A.card = 7 ∨ A.card = 8 := by omega
    rcases hcases with hA7 | hA8
    · obtain ⟨v, hv_eq⟩ := card_eq_one.mp (show (Q \ A).card = 1 by
        rw [card_sdiff_of_subset hAQ, hQ8, hA7])
      have hv_in : ∀ B ∈ F.erase A, v ∈ B := fun B hB => by
        by_contra hnv
        obtain ⟨hneB, hBF⟩ := mem_erase.mp hB
        have hBA : B ⊆ A := fun j hj => by
          by_contra hnj
          have : j ∈ Q \ A := mem_sdiff.mpr ⟨in_used hBF hj, hnj⟩
          rw [hv_eq, mem_singleton] at this; exact hnv (this ▸ hj)
        exact hneB (hac _ hBF _ hA hBA)
      have hFe_le : (F.erase A).card ≤ (F.memberSubfamily v).card :=
        card_le_card_of_injOn (·.erase v)
          (fun B hB => mem_memberSubfamily.mpr
            ⟨by rw [insert_erase (hv_in B hB)]; exact (mem_erase.mp hB).2, notMem_erase _ _⟩)
          (fun B1 h1 B2 h2 he => by
            have := congrArg (insert v) he
            rwa [insert_erase (hv_in B1 h1), insert_erase (hv_in B2 h2)] at this)
      have hlk_vc : (F.memberSubfamily v).vcDim ≤ 2 :=
        subfamily_vc (project_vc hv v) (fun B hB =>
          mem_project.mpr ⟨(mem_memberSubfamily.mp hB).2, Or.inr (mem_memberSubfamily.mp hB).1⟩)
      have hlk_sh := shadow_two_ge_card_of_large_one (link_ac hac v) hlk_vc (link_min hl v)
      have hsh_sub : shadow 2 (F.memberSubfamily v) ⊆ A.powersetCard 2 := fun E hE => by
        obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
        refine mem_powersetCard.mpr ⟨fun j hj => ?_, hEc⟩
        obtain ⟨hmem, hnv⟩ := mem_memberSubfamily.mp hB
        by_contra hnjA
        have : j ∈ Q \ A := mem_sdiff.mpr ⟨in_used hmem (mem_insert_of_mem (hEB hj)), hnjA⟩
        rw [hv_eq, mem_singleton] at this; exact hnv (this ▸ hEB hj)
      have hsh21 : (shadow 2 (F.memberSubfamily v)).card ≤ 21 :=
        (card_le_card hsh_sub).trans (by rw [card_powersetCard, hA7]; decide)
      have hadd := card_erase_add_one hA
      omega
    · have htop : A = Q := eq_of_subset_of_card_le hAQ (by omega)
      have h1 : F.card ≤ 1 := card_le_one.mpr fun B hB C hC =>
        (hac _ hB _ hA ((in_used hB).trans htop.symm.subset)).trans
        (hac _ hC _ hA ((in_used hC).trans htop.symm.subset)).symm
      omega
  -- Pass to complement G = F.image (Q \ ·) with sizes in {2, 3, 4, 5}.
  let G := F.image (Q \ ·)
  have hG_card : G.card = 27 := (compl_card' (fun A hA => in_used hA)).trans hF27
  have hG_ac : IsAC G := compl_ac' (fun A hA => in_used hA) hac
  have hG_vc : G.vcDim ≤ 2 := compl_vc' hv
  have hG_sub : ∀ B ∈ G, B ⊆ Q ∧ 2 ≤ B.card ∧ B.card ≤ 5 := fun B hB => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hlo := hl A hA; have hhi := hle6 A hA
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset (in_used hA), hQ8]; omega,
      by rw [card_sdiff_of_subset (in_used hA), hQ8]; omega⟩
  let G2 := G.filter fun B => B.card = 2
  let H := G.filter fun B => 3 ≤ B.card
  have hpart : G2.card + H.card = 27 := by
    have he : H = G.filter fun B => ¬ B.card = 2 := by
      ext B; simp only [H, mem_filter]
      exact ⟨fun ⟨h, hc⟩ => ⟨h, by omega⟩, fun ⟨h, hn⟩ => ⟨h, by have := (hG_sub B h).2.1; omega⟩⟩
    rw [he, card_filter_add_card_filter_not (fun B : Finset α => B.card = 2), hG_card]
  by_cases hHe : H = ∅
  · have hF6 : F ⊆ Q.powersetCard 6 := fun A hA => by
      refine mem_powersetCard.mpr ⟨in_used hA, ?_⟩
      have hlo := hl A hA; have hhi := hle6 A hA
      by_contra hne6
      have hm : Q \ A ∈ H := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
        rw [card_sdiff_of_subset (in_used hA), hQ8]; omega⟩
      rw [hHe] at hm; exact notMem_empty _ hm
    have hmiss : (Q.powersetCard 6 \ F).card = 1 := by
      have := card_sdiff_add_card_eq_card hF6
      rw [card_powersetCard, hQ8, show Nat.choose 8 6 = 28 by decide, hF27] at this; omega
    obtain ⟨X, hXeq⟩ := card_eq_one.mp hmiss
    have hXp : X ∈ Q.powersetCard 6 := (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).1
    refine ⟨6, X, by decide, by omega, hXp, ?_⟩
    ext A; simp only [mem_sdiff, mem_singleton]
    constructor
    · intro hAF; exact ⟨hF6 hAF, fun e =>
        (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).2 (e ▸ hAF)⟩
    · rintro ⟨hAp, hneX⟩
      by_contra hnF
      have : A ∈ Q.powersetCard 6 \ F := mem_sdiff.mpr ⟨hAp, hnF⟩
      rw [hXeq, mem_singleton] at this; exact hneX this
  -- Otherwise H is nonempty, giving a contradiction!
  exfalso
  have hH_ne : H.Nonempty := nonempty_iff_ne_empty.mpr hHe
  have hH_ac : IsAC H := hG_ac.subfamily (filter_subset _ _)
  have hH_vc : H.vcDim ≤ 2 := subfamily_vc hG_vc (filter_subset _ _)
  have hH_l : Large 2 H := fun B hB => (mem_filter.mp hB).2
  have hG2_sub : G2 ⊆ Q.powersetCard 2 := fun B hB =>
    mem_powersetCard.mpr ⟨(hG_sub B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
  have hHsh_sub : shadow 2 H ⊆ Q.powersetCard 2 := fun E hE => by
    obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
    exact mem_powersetCard.mpr ⟨hEB.trans (hG_sub B (mem_filter.mp hB).1).1, hEc⟩
  have hdisj : Disjoint G2 (shadow 2 H) := disjoint_left.mpr fun E h2 h3 => by
    obtain ⟨_, B, hB, hEB⟩ := mem_shadow.mp h3
    have hEq := hG_ac _ (mem_filter.mp h2).1 _ (mem_filter.mp hB).1 hEB
    have h1 := (mem_filter.mp h2).2; have h2' := (mem_filter.mp hB).2
    rw [hEq] at h1; omega
  have hsum28 : G2.card + (shadow 2 H).card ≤ 28 := by
    have := card_le_card (union_subset hG2_sub hHsh_sub)
    rwa [card_union_of_disjoint hdisj, card_powersetCard, hQ8,
      show Nat.choose 8 2 = 28 by decide] at this
  have hH_gap : (shadow 2 H).card ≤ H.card + 1 := by omega
  let U := usedPoints H
  have hUQ : U ⊆ Q := fun j hj => by
    obtain ⟨B, hB, hjB⟩ := mem_used.mp hj
    exact (hG_sub B (mem_filter.mp hB).1).1 hjB
  have hU5 : 5 ≤ U.card := by
    by_contra! hlt
    exact hH_gap.not_gt (four_gap hH_ac hH_l hH_ne (Nat.lt_succ_iff.mp hlt))
  have hU_le8 : U.card ≤ 8 := hQ8 ▸ card_le_card hUQ
  have hH_comp := eight_complete hH_ac hH_vc hH_l hH_gap hU_le8
  have hH_sh_eq : shadow 2 H = U.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, B, hB, hEB⟩; exact ⟨hEB.trans (in_used hB), hc⟩
    · rintro ⟨hEU, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, B, hB, hxB, hyB⟩ := mem_nbr.mp (hH_comp x (hEU hx) y (hEU hy) hxy)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])
      exact ⟨hEc, B, hB, hE_eq ▸ insert_subset_iff.mpr ⟨hxB, singleton_subset_iff.mpr hyB⟩⟩
  by_cases hU8 : U.card = 8
  · have hUeq : U = Q := eq_of_subset_of_card_le hUQ (by omega)
    have hsh28' : (shadow 2 H).card = 28 := by
      rw [hH_sh_eq, hUeq, card_powersetCard, hQ8]; decide
    have hG2_0 : G2.card = 0 := by omega
    have hF_35 : ∀ A ∈ F, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ 5 := fun A hA => by
      refine ⟨in_used hA, hl A hA, ?_⟩
      have hhi := hle6 A hA
      by_contra hnot
      have hA6 : A.card = 6 := by omega
      have hm : Q \ A ∈ G2 := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
        rw [card_sdiff_of_subset (in_used hA), hQ8, hA6]⟩
      have := card_pos.mpr ⟨Q \ A, hm⟩
      omega
    exact interior_eight_ne_27 hQ8 hF_35 hac hv hF27
  · have hU_le7 : U.card ≤ 7 := by omega
    have hcls := seven_gap_one_classify hH_ne hH_ac hH_vc hH_l hH_gap hU_le7
    have hG2_miss : ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card ≤ 1 := by
      have hG2_in : G2 ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE =>
        mem_sdiff.mpr ⟨hG2_sub hE, fun hEU => disjoint_left.mp hdisj hE (hH_sh_eq.symm ▸ hEU)⟩
      have h1 := card_sdiff_add_card_eq_card hG2_in
      have h2 := card_sdiff_add_card_eq_card (powersetCard_mono (n := 2) hUQ)
      have hshU : (shadow 2 H).card = U.card.choose 2 := by rw [hH_sh_eq, card_powersetCard]
      rw [card_powersetCard, card_powersetCard, hQ8, show Nat.choose 8 2 = 28 by decide] at h2
      have hHle := (dimension_two_shadow hH_ne hH_ac hH_vc hH_l).1
      omega
    rcases hcls with ⟨r, V, hr, hvr, hHeq⟩ | ⟨r, X, hr, hUr, hXp, hHeq⟩
    · have hVU : V = U := by
        ext i; simp only [U, mem_used, hHeq, mem_powersetCard]
        constructor
        · intro hiV
          obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((V.erase i).powersetCard (r - 1)).card by
            rw [card_powersetCard, show (V.erase i).card = r + 1 by
              have := card_erase_add_one hiV; omega]
            exact Nat.choose_pos (by omega))
          have hRp := mem_powersetCard.mp hR
          exact ⟨insert i R, ⟨insert_subset_iff.mpr ⟨hiV, hRp.1.trans (erase_subset _ _)⟩, by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
            mem_insert_self _ _⟩
        · rintro ⟨B, ⟨hBV, _⟩, hiB⟩; exact hBV hiB
      subst hVU
      -- At least 5 cross-pairs exist, and G2 misses at most 1 pair from Q^(2) \ U^(2).
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Q \ U).card by
        rw [card_sdiff_of_subset hUQ, hQ8]; omega)
      have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
      have hnyU : y ∉ U := (mem_sdiff.mp hy).2
      let cross := U.image fun e => ({y, e} : Finset α)
      have hcross_sub : cross ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE => by
        obtain ⟨e, heU, rfl⟩ := mem_image.mp hE
        have hye : y ≠ e := fun h => hnyU (h ▸ heU)
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hyQ, singleton_subset_iff.mpr (hUQ heU)⟩, card_pair hye⟩,
          fun hm => hnyU ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))⟩
      have hcross_card : cross.card = U.card := card_image_of_injOn fun e1 he1 e2 _ he => by
        have h1 : e1 ∈ ({y, e2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp h1).resolve_left fun h => hnyU (h ▸ he1))
      have hcross_inter : (cross ∩ G2).Nonempty := card_pos.mp (by
        have hsd := card_sdiff_add_card_inter cross G2
        have hle1 : (cross \ G2).card ≤ ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card :=
          card_le_card (sdiff_subset_sdiff hcross_sub Subset.rfl)
        omega)
      obtain ⟨E, hE⟩ := hcross_inter
      obtain ⟨e, heU, rfl⟩ := mem_image.mp (mem_inter.mp hE).1
      exact shatter_of_cross_pair_and_layer (by omega) hvr hnyU heU
        ((filter_subset _ _) (mem_inter.mp hE).2)
        (sdiff_subset.trans (hHeq.symm.subset.trans (filter_subset _ _)))
        (by simp : e ∉ (∅ : Finset α)) hG_vc
    · -- H = U.powersetCard r \ {X}: G2 = Q^(2) \ U^(2), pick y ∈ Q \ U and e ∈ U \ X!
      have hH_card : H.card = U.card.choose 2 - 1 := by
        rw [hHeq, card_sdiff_of_subset (singleton_subset_iff.mpr hXp), card_singleton,
          card_powersetCard, hUr, show (r + 2).choose r = (r + 2).choose 2 by
            simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have hsh_card : (shadow 2 H).card = U.card.choose 2 := by rw [hH_sh_eq, card_powersetCard]
      have hG2_full : Q.powersetCard 2 \ U.powersetCard 2 ⊆ G2 := by
        have hG2_in : G2 ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE =>
          mem_sdiff.mpr ⟨hG2_sub hE, fun hEU => disjoint_left.mp hdisj hE (hH_sh_eq.symm ▸ hEU)⟩
        have h1 := card_sdiff_add_card_eq_card hG2_in
        have h2 := card_sdiff_add_card_eq_card (powersetCard_mono (n := 2) hUQ)
        rw [card_powersetCard, card_powersetCard, hQ8, show Nat.choose 8 2 = 28 by decide] at h2
        have hpos : 1 ≤ U.card.choose 2 := Nat.choose_pos (by omega)
        have h0 : ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card = 0 := by omega
        exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Q \ U).card by
        rw [card_sdiff_of_subset hUQ, hQ8]; omega)
      have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
      have hnyU : y ∉ U := (mem_sdiff.mp hy).2
      obtain ⟨hXU, hXc⟩ := mem_powersetCard.mp hXp
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (U \ X).card by
        rw [card_sdiff_of_subset hXU, hUr, hXc]; omega)
      have heU : e ∈ U := (mem_sdiff.mp he).1
      have hneX : e ∉ X := (mem_sdiff.mp he).2
      have hye_ne : y ≠ e := fun h => hnyU (h ▸ heU)
      have hye_G2 : ({y, e} : Finset α) ∈ G2 := hG2_full (mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hyQ, singleton_subset_iff.mpr (hUQ heU)⟩, card_pair hye_ne⟩,
        fun hm => hnyU ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))⟩)
      exact shatter_of_cross_pair_and_layer hr hUr hnyU heU
        ((filter_subset _ _) hye_G2) (hHeq.symm.subset.trans (filter_subset _ _)) hneX hG_vc

end VCShadow.Sections
#print axioms VCShadow.Sections.vc1_ac_card_le
#print axioms VCShadow.Sections.six_shat_sharp
#print axioms VCShadow.Sections.seven_shat_deficit_bounds
#print axioms VCShadow.Sections.interior_eight_ne_27
#print axioms VCShadow.Sections.eight_gap_one_classify
