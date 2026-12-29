import SevenClassify
import GraphEndpoint

/-!
# Gap-one pair shadow completeness on at most eight used points

Any antichain `F` of VC dimension at most two, with all member sizes at least
three and `|H₂(F)| ≤ |F| + 1`, on at most eight used points has complete pair
shadow on `usedPoints F`.

The proof combines:
1. `SevenClassify.seven_gap_one_classify` + `NoAttach.nondeletable_of_layer_minus_one_classify`
   to show that no omitted point on 8 points is deletable (`|nbr w F| + 1 ≤ |F_w|`).
2. `six_seven_shat_deficit_le_four`: every VC-2 antichain `L` on 6 points with
   `7 ≤ L.card` satisfies `L.card ≤ (shatteredPairs L).card + 4`, proved by
   splitting at a coordinate (`DenseTraces.no_common_trace`), `SevenGap.five_shattered_sharp`,
   Sperner split-coordinate lower bounds, and degree-sum counting.
3. At a hypothetical nonedge `u ≁ v` on 8 points (`|W| = 6`):
   - Degrees lie in `{4, 5, 6}`.
   - If either endpoint has degree 5 (with the other ≥ 5), `five_shattered_sharp`
     contradicts `LinkBudget.nonedge_shattered_deficit`.
   - If both endpoints have degree 6, `six_seven_shat_deficit_le_four` contradicts
     `LinkBudget.nonedge_shattered_deficit`.
   - If either endpoint has degree 4, `SmallSections.dense_four` and
     `GraphEndpoint.eight_nonedge_graph_degree_le_four` force both links to be
     5-edge graphs on 4 points shattering 4 pairs each; disjointness of their
     shattered pairs (`SevenGap.three_way_shat`) forces `|N_u ∩ N_v| ≤ 2`,
     yielding `9 ≤ |A ∪ B| ≤ |shadow 2 (cut u v F)| ≤ |C| + 3` (ruling out
     `|C| ≤ 5`), `|C| ≤ 4` when `|C| = 6` (since every `S ∈ C` lies in `N_u` or
     `N_v` and avoids the missing edge), and `six_seven_shat_deficit_le_four`
     when `7 ≤ |C|`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem card_sdiff_pair_le_two {a b : α} [DecidableEq α] :
    ({a, b} : Finset α).card ≤ 2 := card_le_two

private theorem split_points_of_ac {K : Finset (Finset α)} {V : Finset α}
    (hac : IsAC K) (hs : usedPoints K ⊆ V) (hV : V.card = 5) :
    let sp := V.filter fun y =>
      (∃ A ∈ K, y ∈ A) ∧ (∃ A ∈ K, y ∉ A)
    (2 ≤ K.card → 2 ≤ sp.card) ∧
    (3 ≤ K.card → 3 ≤ sp.card) ∧
    (4 ≤ K.card → 4 ≤ sp.card) ∧
    (7 ≤ K.card → 5 ≤ sp.card) := by
  intro sp
  have hbound : ∀ m : ℕ, m ≤ 4 → sp.card ≤ m → K.card ≤ m.choose (m / 2) := by
    intro m hm hle
    have hns_ge : 5 - m ≤ (V \ sp).card := by
      have hsub : sp ⊆ V := filter_subset _ _
      have hsp5 : sp.card ≤ 5 := hV ▸ card_le_card hsub
      rw [card_sdiff_of_subset hsub, hV]; omega
    obtain ⟨B, hBsub, hBc⟩ := exists_subset_card_eq hns_ge
    let U := V \ B
    have hBU : B ⊆ V := hBsub.trans sdiff_subset
    have hUc : U.card = m := by rw [card_sdiff_of_subset hBU, hV, hBc]; omega
    have hconst : ∀ y ∈ B, (∀ A ∈ K, y ∈ A) ∨ (∀ A ∈ K, y ∉ A) := fun y hy => by
      by_cases hall : ∀ A ∈ K, y ∈ A
      · exact Or.inl hall
      · refine Or.inr fun A hA hyA => ?_
        have hnot : ∃ A ∈ K, y ∉ A := by
          by_contra hno
          exact hall fun B hB => by by_contra hnB; exact hno ⟨B, hB, hnB⟩
        exact (mem_sdiff.mp (hBsub hy)).2 (mem_filter.mpr ⟨hBU hy, ⟨A, hA, hyA⟩, hnot⟩)
    have hinj : Set.InjOn (fun A : Finset α => A ∩ U) (↑K : Set (Finset α)) := by
      intro A1 hA1 A2 hA2 he
      ext y
      by_cases hyU : y ∈ U
      · have := Finset.ext_iff.mp he y
        simpa [mem_inter, hyU] using this
      · by_cases hyB : y ∈ B
        · rcases hconst y hyB with hall | hno
          · exact ⟨fun _ => hall A2 hA2, fun _ => hall A1 hA1⟩
          · exact ⟨fun h => (hno A1 hA1 h).elim, fun h => (hno A2 hA2 h).elim⟩
        · have hyV : y ∉ V := fun hV' => hyU (mem_sdiff.mpr ⟨hV', hyB⟩)
          exact ⟨fun h => (hyV (hs (in_used hA1 h))).elim,
                 fun h => (hyV (hs (in_used hA2 h))).elim⟩
    have hacU : IsAC (K.image (· ∩ U)) := by
      intro S1 hS1 S2 hS2 hsub
      obtain ⟨A1, hA1, rfl⟩ := mem_image.mp hS1
      obtain ⟨A2, hA2, rfl⟩ := mem_image.mp hS2
      have hA12 : A1 ⊆ A2 := fun y hy1 => by
        by_cases hyU : y ∈ U
        · exact (mem_inter.mp (hsub (mem_inter.mpr ⟨hy1, hyU⟩))).1
        · have hyV : y ∈ V := hs (in_used hA1 hy1)
          have hyB : y ∈ B := by
            by_contra hnb; exact hyU (mem_sdiff.mpr ⟨hyV, hnb⟩)
          rcases hconst y hyB with hall | hno
          · exact hall A2 hA2
          · exact (hno A1 hA1 hy1).elim
      rw [hac A1 hA1 A2 hA2 hA12]
    have hK_eq : K.card = (K.image (· ∩ U)).card := (card_image_of_injOn hinj).symm
    rw [hK_eq]
    have husedU : usedPoints (K.image (· ∩ U)) ⊆ U := fun y hy => by
      obtain ⟨S, hS, hyS⟩ := mem_used.mp hy
      obtain ⟨_, _, rfl⟩ := mem_image.mp hS
      exact (mem_inter.mp hyS).2
    have hsperner := ac_sperner hacU
    have hu_le : (usedPoints (K.image (· ∩ U))).card ≤ m := hUc ▸ card_le_card husedU
    have hu_c : (usedPoints (K.image (· ∩ U))).card.choose
        ((usedPoints (K.image (· ∩ U))).card / 2) ≤ m.choose (m / 2) := by
      have hu4 : (usedPoints (K.image (· ∩ U))).card ≤ 4 := hu_le.trans hm
      interval_cases (usedPoints (K.image (· ∩ U))).card <;>
        interval_cases m <;> first | omega | decide
    exact hsperner.trans hu_c
  refine ⟨fun h2 => ?_, fun h3 => ?_, fun h4 => ?_, fun h7 => ?_⟩
  · by_contra! hlt
    have h1 := hbound 1 (by decide) (by omega)
    have hc : (1 : ℕ).choose (1 / 2) = 1 := by decide
    rw [hc] at h1; omega
  · by_contra! hlt
    have h2' := hbound 2 (by decide) (by omega)
    have hc : (2 : ℕ).choose (2 / 2) = 2 := by decide
    rw [hc] at h2'; omega
  · by_contra! hlt
    have h3' := hbound 3 (by decide) (by omega)
    have hc : (3 : ℕ).choose (3 / 2) = 3 := by decide
    rw [hc] at h3'; omega
  · by_contra! hlt
    have h4' := hbound 4 (by decide) (by omega)
    have hc : (4 : ℕ).choose (4 / 2) = 6 := by decide
    rw [hc] at h4'; omega

private theorem pair_shattered_of_both_split {L : Finset (Finset α)} {x y : α}
    (hxy : x ≠ y)
    (hm1 : ∃ A ∈ L.memberSubfamily x, y ∈ A)
    (hm0 : ∃ A ∈ L.memberSubfamily x, y ∉ A)
    (hn1 : ∃ A ∈ L.nonMemberSubfamily x, y ∈ A)
    (hn0 : ∃ A ∈ L.nonMemberSubfamily x, y ∉ A) :
    ({x, y} : Finset α) ∈ shatteredPairs L := by
  refine mem_filter.mpr ⟨mem_shatterer.mpr ?_, card_pair hxy⟩
  intro S hS
  have hcases : S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {x, y} := by
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · right; right; right
      exact eq_of_subset_of_card_le hS (by
        rw [card_pair hxy]; exact (card_pair hxy).symm ▸ card_le_card
          (insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hyS⟩))
    · right; left
      ext i; simp only [mem_singleton]
      exact ⟨fun hi => (mem_insert.mp (hS hi)).resolve_right fun e => hyS (mem_singleton.mp e ▸ hi),
             fun e => e ▸ hxS⟩
    · right; right; left
      ext i; simp only [mem_singleton]
      exact ⟨fun hi => mem_singleton.mp ((mem_insert.mp (hS hi)).resolve_left fun e => hxS (e ▸ hi)),
             fun e => e ▸ hyS⟩
    · left
      ext i; simp only [notMem_empty, iff_false]
      intro hi; exact (mem_insert.mp (hS hi)).elim (fun e => hxS (e ▸ hi))
        (fun e => hyS (mem_singleton.mp e ▸ hi))
  rcases hcases with rfl | rfl | rfl | rfl
  · obtain ⟨A, hA, hny⟩ := hn0
    obtain ⟨hAF, hnx⟩ := mem_nonMemberSubfamily.mp hA
    exact ⟨A, hAF, by ext i; simp [mem_inter]; rintro (rfl | rfl); exact hnx; exact hny⟩
  · obtain ⟨A, hA, hny⟩ := hm0
    obtain ⟨hAF, hnx⟩ := mem_memberSubfamily.mp hA
    exact ⟨insert x A, hAF, by
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hi => (h2.elim (fun e => (hxy (e.symm.trans hi)).elim)
        (fun h => (hny (hi ▸ h)).elim))), fun e => ⟨Or.inl e, Or.inl e⟩⟩⟩
  · obtain ⟨A, hA, hyA⟩ := hn1
    obtain ⟨hAF, hnx⟩ := mem_nonMemberSubfamily.mp hA
    exact ⟨A, hAF, by
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun e => (hnx (e ▸ h2)).elim) id,
             fun e => ⟨Or.inr e, e ▸ hyA⟩⟩⟩
  · obtain ⟨A, hA, hyA⟩ := hm1
    obtain ⟨hAF, _⟩ := mem_memberSubfamily.mp hA
    exact ⟨insert x A, hAF, by
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨And.left, fun h => ⟨h, h.elim Or.inl (fun e => Or.inr (e ▸ hyA))⟩⟩⟩

private theorem six_split_shat_lb {L : Finset (Finset α)} {W : Finset α}
    ( _hac : IsAC L) (hv : L.vcDim ≤ 2) (hs : usedPoints L ⊆ W) (hW : W.card = 6)
    {x : α} (hxW : x ∈ W) :
    let M := L.memberSubfamily x
    let N := L.nonMemberSubfamily x
    let dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
    (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs L).card ∧
    (M.card + N.card = L.card) ∧
    (let spM := (W.erase x).filter fun y => (∃ A ∈ M, y ∈ A) ∧ (∃ A ∈ M, y ∉ A)
     let spN := (W.erase x).filter fun y => (∃ A ∈ N, y ∈ A) ∧ (∃ A ∈ N, y ∉ A)
     spM.card + spN.card ≤ 5 + dx) := by
  intro M N dx
  have hM_used : usedPoints M ⊆ W.erase x := fun j hj => by
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have hN_used : usedPoints N ⊆ W.erase x := (omit_used L x).trans (erase_subset_erase x hs)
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
  let Dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).image
    fun i => ({x, i} : Finset α)
  have hDx_card : Dx.card = dx := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_erase.mp (mem_filter.mp hi).1).1
    have hm : i ∈ ({x, j} : Finset α) := by
      rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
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
  · intro spM spN
    have hinter_sub : spM ∩ spN ⊆ (W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_inter.mp hy
      obtain ⟨hyE, hm1, hm0⟩ := mem_filter.mp h1
      obtain ⟨_, hn1, hn0⟩ := mem_filter.mp h2
      exact mem_filter.mpr ⟨hyE, pair_shattered_of_both_split (mem_erase.mp hyE).1.symm hm1 hm0 hn1 hn0⟩
    have hu := card_union_add_card_inter spM spN
    have hule : (spM ∪ spN).card ≤ (W.erase x).card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have her : (W.erase x).card = 5 := by have := card_erase_add_one hxW; omega
    have hile := card_le_card hinter_sub
    omega

theorem six_seven_shat_deficit_le_four {L : Finset (Finset α)} {W : Finset α}
    (hac : IsAC L) (hv : L.vcDim ≤ 2) (hs : usedPoints L ⊆ W) (hW : W.card = 6)
    (h7 : 7 ≤ L.card) :
    L.card ≤ (shatteredPairs L).card + 4 := by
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
  have hkill_big (x : α) (hx : x ∈ W)
      (hbig : 7 ≤ (L.memberSubfamily x).card ∨ 7 ≤ (L.nonMemberSubfamily x).card) :
      L.card ≤ (shatteredPairs L).card + 4 := by
    obtain ⟨hbud, hadd, hsp⟩ := six_split_shat_lb hac hv hs hW hx
    have hMsh := five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)
    have hNsh := five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)
    have hMsp := split_points_of_ac (link_ac hac x) (hlink_used x) (hW5 x hx)
    have hNsp := split_points_of_ac (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)
    rcases hbig with hM7 | hN7
    · have hM5 : 5 ≤ _ := hMsp.2.2.2 hM7
      by_cases hM8 : 8 ≤ (L.memberSubfamily x).card
      · have hMle := hMsh.2.2 hM8
        by_cases hN6 : 6 ≤ (L.nonMemberSubfamily x).card
        · have := hNsh.2.1 hN6; omega
        · by_cases hN5 : (L.nonMemberSubfamily x).card = 5
          · have := hNsp.2.2.1 (by omega); omega
          · omega
      · have hMle := hMsh.2.1 (by omega)
        by_cases hN6 : 6 ≤ (L.nonMemberSubfamily x).card
        · have := hNsh.2.1 hN6; omega
        · by_cases hN4 : 4 ≤ (L.nonMemberSubfamily x).card
          · have := hNsp.2.2.1 hN4; omega
          · by_cases hN3 : (L.nonMemberSubfamily x).card = 3
            · have := hNsp.2.1 (by omega); omega
            · omega
    · have hN5 : 5 ≤ _ := hNsp.2.2.2 hN7
      by_cases hN8 : 8 ≤ (L.nonMemberSubfamily x).card
      · have hNle := hNsh.2.2 hN8
        by_cases hM6 : 6 ≤ (L.memberSubfamily x).card
        · have := hMsh.2.1 hM6; omega
        · by_cases hM5 : (L.memberSubfamily x).card = 5
          · have := hMsp.2.2.1 (by omega); omega
          · omega
      · have hNle := hNsh.2.1 (by omega)
        by_cases hM6 : 6 ≤ (L.memberSubfamily x).card
        · have := hMsh.2.1 hM6; omega
        · by_cases hM4 : 4 ≤ (L.memberSubfamily x).card
          · have := hMsp.2.2.1 hM4; omega
          · by_cases hM3 : (L.memberSubfamily x).card = 3
            · have := hMsp.2.1 (by omega); omega
            · omega
  by_cases hbig : ∃ x ∈ W, 7 ≤ (L.memberSubfamily x).card ∨ 7 ≤ (L.nonMemberSubfamily x).card
  · obtain ⟨x, hx, hbx⟩ := hbig; exact hkill_big x hx hbx
  push Not at hbig
  have hle12 : L.card ≤ 12 := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < W.card)
    have hadd := card_memberSubfamily_add_card_nonMemberSubfamily x L
    have := hbig x hx
    omega
  have hkill_six (x : α) (hx : x ∈ W)
      (hsix : (L.memberSubfamily x).card = 6 ∨ (L.nonMemberSubfamily x).card = 6) :
      L.card ≤ (shatteredPairs L).card + 4 := by
    obtain ⟨hbud, hadd, hsp⟩ := six_split_shat_lb hac hv hs hW hx
    have hMsh := five_shattered_sharp (link_ac hac x) (hlink_used x) (hW5 x hx)
    have hNsh := five_shattered_sharp (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)
    have hMsp := split_points_of_ac (link_ac hac x) (hlink_used x) (hW5 x hx)
    have hNsp := split_points_of_ac (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)
    rcases hsix with hM6 | hN6
    · have hMle := hMsh.2.1 (by omega)
      have hMsp4 := hMsp.2.2.1 (by omega)
      by_cases hN6' : 6 ≤ (L.nonMemberSubfamily x).card
      · have := hNsh.1 hN6'; omega
      · by_cases hN4 : 4 ≤ (L.nonMemberSubfamily x).card
        · have := hNsp.2.2.1 hN4; omega
        · by_cases hN3 : (L.nonMemberSubfamily x).card = 3
          · have := hNsp.2.1 (by omega); omega
          · by_cases hN2 : (L.nonMemberSubfamily x).card = 2
            · have := hNsp.1 (by omega); omega
            · omega
    · have hNle := hNsh.2.1 (by omega)
      have hNsp4 := hNsp.2.2.1 (by omega)
      by_cases hM6' : 6 ≤ (L.memberSubfamily x).card
      · have := hMsh.1 hM6'; omega
      · by_cases hM4 : 4 ≤ (L.memberSubfamily x).card
        · have := hMsp.2.2.1 hM4; omega
        · by_cases hM3 : (L.memberSubfamily x).card = 3
          · have := hMsp.2.1 (by omega); omega
          · by_cases hM2 : (L.memberSubfamily x).card = 2
            · have := hMsp.1 (by omega); omega
            · omega
  by_cases hsix : ∃ x ∈ W, (L.memberSubfamily x).card = 6 ∨ (L.nonMemberSubfamily x).card = 6
  · obtain ⟨x, hx, hsx⟩ := hsix; exact hkill_six x hx hsx
  push Not at hsix
  have hle10 : L.card ≤ 10 := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < W.card)
    have hadd := card_memberSubfamily_add_card_nonMemberSubfamily x L
    have := hbig x hx; have := hsix x hx; omega
  have hdx_lb : ∀ x ∈ W,
      (9 ≤ L.card → 3 ≤ d x) ∧ (L.card = 8 → 2 ≤ d x) ∧ (L.card = 7 → 1 ≤ d x) := by
    intro x hx
    obtain ⟨_, hadd, hsp⟩ := six_split_shat_lb hac hv hs hW hx
    have hMsp := split_points_of_ac (link_ac hac x) (hlink_used x) (hW5 x hx)
    have hNsp := split_points_of_ac (hac.subfamily (omit_sub L x)) (homit_used x) (hW5 x hx)
    have h1 := hbig x hx; have h2 := hsix x hx
    change _ + _ ≤ 5 + d x at hsp
    refine ⟨fun h9 => ?_, fun h8 => ?_, fun h7' => ?_⟩
    · have := hMsp.2.2.1 (by omega); have := hNsp.2.2.1 (by omega); omega
    · by_cases hM4 : 4 ≤ (L.memberSubfamily x).card
      · have := hMsp.2.2.1 hM4; have := hNsp.2.1 (by omega); omega
      · have := hMsp.2.1 (by omega); have := hNsp.2.2.1 (by omega); omega
    · by_cases hM4 : 4 ≤ (L.memberSubfamily x).card
      · have := hMsp.2.2.1 hM4; have := hNsp.1 (by omega); omega
      · by_cases hM3 : (L.memberSubfamily x).card = 3
        · have := hMsp.2.1 (by omega); have := hNsp.2.2.1 (by omega); omega
        · have := hMsp.1 (by omega); have := hNsp.2.2.1 (by omega); omega
  by_cases h9 : 9 ≤ L.card
  · have hlb : 18 ≤ ∑ x ∈ W, d x := by
      calc 18 = ∑ _x ∈ W, 3 := by rw [sum_const, smul_eq_mul, hW]
        _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => (hdx_lb x hx).1 h9
    omega
  · by_cases h8 : L.card = 8
    · have hlb : 12 ≤ ∑ x ∈ W, d x := by
        calc 12 = ∑ _x ∈ W, 2 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => (hdx_lb x hx).2.1 h8
      omega
    · have h7' : L.card = 7 := by omega
      have hlb : 6 ≤ ∑ x ∈ W, d x := by
        calc 6 = ∑ _x ∈ W, 1 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ x ∈ W, d x := sum_le_sum fun x hx => (hdx_lb x hx).2.2 h7'
      omega

private theorem graph_five_on_four_shat {A : Finset (Finset α)} {N : Finset α}
    (hN : N.card = 4) (hAsub : A ⊆ N.powersetCard 2) (hA5 : A.card = 5) :
    (shatteredPairs A).card = 4 ∧
    (∀ T ⊆ N, T.card = 3 → 2 ≤ (shatteredPairs A ∩ T.powersetCard 2).card) ∧
    (∃ e ∈ N.powersetCard 2, e ∉ A ∧ ∀ E ∈ N.powersetCard 2, E ≠ e → E ∈ A) := by
  have hmiss_card : (N.powersetCard 2 \ A).card = 1 := by
    have := card_sdiff_add_card_eq_card hAsub
    rw [card_powersetCard, hN, show Nat.choose 4 2 = 6 by decide, hA5] at this; omega
  obtain ⟨e, he_eq⟩ := card_eq_one.mp hmiss_card
  have he_in : e ∈ N.powersetCard 2 \ A := he_eq.symm ▸ mem_singleton_self e
  have he_p : e ∈ N.powersetCard 2 := (mem_sdiff.mp he_in).1
  have he_nA : e ∉ A := (mem_sdiff.mp he_in).2
  have hall : ∀ E ∈ N.powersetCard 2, E ≠ e → E ∈ A := fun E hEp hne => by
    by_contra hnA
    have : E ∈ N.powersetCard 2 \ A := mem_sdiff.mpr ⟨hEp, hnA⟩
    rw [he_eq, mem_singleton] at this; exact hne this
  obtain ⟨heN, hec⟩ := mem_powersetCard.mp he_p
  obtain ⟨a, hae, b, hbe, hab⟩ := one_lt_card.mp (by omega : 1 < e.card)
  have he_pair : e = {a, b} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hae, singleton_subset_iff.mpr hbe⟩) (by rw [card_pair hab, hec])).symm
  have hcomp_c : (N \ e).card = 2 := by rw [card_sdiff_of_subset heN, hN, hec]
  obtain ⟨c, hc_in, d, hd_in, hcd⟩ := one_lt_card.mp (by omega : 1 < (N \ e).card)
  have hcomp_pair : N \ e = {c, d} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hc_in, singleton_subset_iff.mpr hd_in⟩) (by rw [card_pair hcd, hcomp_c])).symm
  have haN : a ∈ N := heN hae
  have hbN : b ∈ N := heN hbe
  have hcN : c ∈ N := (mem_sdiff.mp hc_in).1
  have hdN : d ∈ N := (mem_sdiff.mp hd_in).1
  have hac : a ≠ c := fun h => (mem_sdiff.mp hc_in).2 (h ▸ hae)
  have had : a ≠ d := fun h => (mem_sdiff.mp hd_in).2 (h ▸ hae)
  have hbc : b ≠ c := fun h => (mem_sdiff.mp hc_in).2 (h ▸ hbe)
  have hbd : b ≠ d := fun h => (mem_sdiff.mp hd_in).2 (h ▸ hbe)
  have hmem_A (u v : α) (hu : u ∈ N) (hv : v ∈ N) (huv : u ≠ v) (hne : ({u, v} : Finset α) ≠ e) :
      ({u, v} : Finset α) ∈ A :=
    hall {u, v} (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩, card_pair huv⟩) hne
  have hshat_cross (p q p' q' : α)
      (hp : p ∈ N) (hq : q ∈ N) (hp' : p' ∈ N) (hq' : q' ∈ N)
      (hpq : p ≠ q) (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q') (hp'q' : p' ≠ q')
      (h1 : ({p, q} : Finset α) ∈ A) (h2 : ({p, q'} : Finset α) ∈ A)
      (h3 : ({p', q} : Finset α) ∈ A) (h4 : ({p', q'} : Finset α) ∈ A) :
      ({p, q} : Finset α) ∈ shatteredPairs A := by
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hS => ?_, card_pair hpq⟩
    by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
    · refine ⟨{p, q}, h1, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, _⟩ => h.elim (fun e => e ▸ hpS) (fun e => e ▸ hqS),
             fun hi => let hm : i = p ∨ i = q := (mem_insert.mp (hS hi)).imp id mem_singleton.mp; ⟨hm, hm⟩⟩
    · refine ⟨{p, q'}, h2, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi1, hi2⟩
        rcases hi1 with rfl | rfl
        · exact hpS
        · exfalso; exact hi2.elim hpq.symm hqq'
      · intro hi; have := mem_insert.mp (hS hi)
        rcases this with rfl | hq'i
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact (hqS (mem_singleton.mp hq'i ▸ hi)).elim
    · refine ⟨{p', q}, h3, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi1, hi2⟩
        rcases hi1 with rfl | rfl
        · exfalso; exact hi2.elim hpp' hpq
        · exact hqS
      · intro hi; have := mem_insert.mp (hS hi)
        rcases this with rfl | hqi
        · exact (hpS hi).elim
        · rw [mem_singleton.mp hqi]; exact ⟨Or.inr rfl, Or.inr rfl⟩
    · refine ⟨{p', q'}, h4, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi1, hi2⟩
        exfalso
        rcases hi1 with rfl | rfl
        · exact hi2.elim hpp' hpq'
        · exact hi2.elim hqp' hqq'
      · intro hi
        exfalso; exact (mem_insert.mp (hS hi)).elim (fun e => hpS (e ▸ hi))
          (fun e => hqS (mem_singleton.mp e ▸ hi))
  have hne_e (u v : α) (h : u ∉ e ∨ v ∉ e) : ({u, v} : Finset α) ≠ e := fun he =>
    h.elim (fun h1 => h1 (he ▸ mem_insert_self _ _))
      (fun h2 => h2 (he ▸ mem_insert_of_mem (mem_singleton_self _)))
  have hnc : c ∉ e := (mem_sdiff.mp hc_in).2
  have hnd : d ∉ e := (mem_sdiff.mp hd_in).2
  have hAac : ({a, c} : Finset α) ∈ A := hmem_A a c haN hcN hac (hne_e a c (Or.inr hnc))
  have hAad : ({a, d} : Finset α) ∈ A := hmem_A a d haN hdN had (hne_e a d (Or.inr hnd))
  have hAbc : ({b, c} : Finset α) ∈ A := hmem_A b c hbN hcN hbc (hne_e b c (Or.inr hnc))
  have hAbd : ({b, d} : Finset α) ∈ A := hmem_A b d hbN hdN hbd (hne_e b d (Or.inr hnd))
  have hSac : ({a, c} : Finset α) ∈ shatteredPairs A :=
    hshat_cross a c b d haN hcN hbN hdN hac hab had hbc.symm hcd hbd hAac hAad hAbc hAbd
  have hSad : ({a, d} : Finset α) ∈ shatteredPairs A :=
    hshat_cross a d b c haN hdN hbN hcN had hab hac hbd.symm hcd.symm hbc hAad hAac hAbd hAbc
  have hSbc : ({b, c} : Finset α) ∈ shatteredPairs A :=
    hshat_cross b c a d hbN hcN haN hdN hbc hab.symm hbd hac.symm hcd had hAbc hAbd hAac hAad
  have hSbd : ({b, d} : Finset α) ∈ shatteredPairs A :=
    hshat_cross b d a c hbN hdN haN hcN hbd hab.symm hbc had.symm hcd.symm hac hAbd hAbc hAad hAac
  have hne_sh_e : e ∉ shatteredPairs A := fun hm => by
    obtain ⟨Y, hYA, hYe⟩ := (mem_shatterer.mp (mem_filter.mp hm).1) Subset.rfl
    have hYc : Y.card = 2 := (mem_powersetCard.mp (hAsub hYA)).2
    have hYe' : e ⊆ Y := fun i hi => (mem_inter.mp (hYe.symm ▸ hi)).2
    exact he_nA (eq_of_subset_of_card_le hYe' (by omega) ▸ hYA)
  have hne_sh_cd : ({c, d} : Finset α) ∉ shatteredPairs A := fun hm => by
    obtain ⟨Y, hYA, hY0⟩ := (mem_shatterer.mp (mem_filter.mp hm).1) (empty_subset _)
    have hYN := (mem_powersetCard.mp (hAsub hYA)).1
    have hYc := (mem_powersetCard.mp (hAsub hYA)).2
    have hYe : Y ⊆ e := fun i hi => by
      by_contra hnie
      have hi_cd : i ∈ ({c, d} : Finset α) := hcomp_pair ▸ mem_sdiff.mpr ⟨hYN hi, hnie⟩
      have : i ∈ ({c, d} : Finset α) ∩ Y := mem_inter.mpr ⟨hi_cd, hi⟩
      rw [hY0] at this; exact notMem_empty i this
    exact he_nA (eq_of_subset_of_card_le hYe (by omega) ▸ hYA)
  let S4 : Finset (Finset α) := {{a, c}, {a, d}, {b, c}, {b, d}}
  have hS4_sub : S4 ⊆ shatteredPairs A := by
    intro E hE; simp only [S4, mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption
  have hpair_class : ∀ E ∈ N.powersetCard 2, E = e ∨ E = {c, d} ∨ E ∈ S4 := by
    intro E hEp
    have hN_eq : N = {a, b, c, d} := by
      have hu : e ∪ (N \ e) = N := union_sdiff_of_subset heN
      rw [hcomp_pair, he_pair] at hu
      rw [← hu]
      ext i; simp only [mem_union, mem_insert, mem_singleton]; tauto
    obtain ⟨hEN, hEc⟩ := mem_powersetCard.mp hEp
    have hE4 : E ⊆ ({a, b, c, d} : Finset α) := hN_eq ▸ hEN
    have hmk (x y : α) (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) : E = ({x, y} : Finset α) :=
      (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])).symm
    by_cases haE : a ∈ E <;> by_cases hbE : b ∈ E
    · exact Or.inl ((hmk a b haE hbE hab).trans he_pair.symm)
    · by_cases hcE : c ∈ E
      · exact Or.inr (Or.inr (by rw [hmk a c haE hcE hac]; exact mem_insert_self _ _))
      · have hsub_ad : E ⊆ {a, d} := fun i hi => by
          rcases mem_insert.mp (hE4 hi) with rfl | hi'
          · exact mem_insert_self _ _
          · rcases mem_insert.mp hi' with rfl | hi''
            · exact (hbE hi).elim
            · rcases mem_insert.mp hi'' with rfl | hid
              · exact (hcE hi).elim
              · exact mem_insert_of_mem hid
        have hEad : E = {a, d} := eq_of_subset_of_card_le hsub_ad (by rw [card_pair had, hEc])
        exact Or.inr (Or.inr (by rw [hEad]; exact mem_insert_of_mem (mem_insert_self _ _)))
    · by_cases hcE : c ∈ E
      · exact Or.inr (Or.inr (by rw [hmk b c hbE hcE hbc]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
      · have hsub_bd : E ⊆ {b, d} := fun i hi => by
          rcases mem_insert.mp (hE4 hi) with rfl | hi'
          · exact (haE hi).elim
          · rcases mem_insert.mp hi' with rfl | hi''
            · exact mem_insert_self _ _
            · rcases mem_insert.mp hi'' with rfl | hid
              · exact (hcE hi).elim
              · exact mem_insert_of_mem hid
        have hEbd : E = {b, d} := eq_of_subset_of_card_le hsub_bd (by rw [card_pair hbd, hEc])
        exact Or.inr (Or.inr (by rw [hEbd]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
    · have hsub_cd : E ⊆ {c, d} := fun i hi => by
        have hi4 := hE4 hi
        simp only [mem_insert, mem_singleton] at hi4
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact (haE hi).elim
        · exact (hbE hi).elim
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      exact Or.inr (Or.inl (eq_of_subset_of_card_le hsub_cd (by rw [card_pair hcd, hEc])))
  have hsh_sub_S4 : shatteredPairs A ⊆ S4 := by
    intro E hE
    have hEp : E ∈ N.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨fun i hi => ?_, (mem_filter.mp hE).2⟩
      obtain ⟨Y, hYA, hEY⟩ := (mem_shatterer.mp (mem_filter.mp hE).1).exists_superset
      exact (mem_powersetCard.mp (hAsub hYA)).1 (hEY hi)
    have hEne1 : E ≠ e := fun h => hne_sh_e (h ▸ hE)
    have hEne2 : E ≠ {c, d} := fun h => hne_sh_cd (h ▸ hE)
    rcases hpair_class E hEp with h1 | h2 | h3
    · exact (hEne1 h1).elim
    · exact (hEne2 h2).elim
    · exact h3
  have hsh_eq : shatteredPairs A = S4 := Subset.antisymm hsh_sub_S4 hS4_sub
  have hS4_card : S4.card = 4 := by
    have hne1 : ({a, c} : Finset α) ≠ {a, d} := fun h => by
      have hm : c ∈ ({a, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp [hac.symm, hcd] at hm
    have hne2 : ({a, c} : Finset α) ≠ {b, c} := fun h => by
      have hm : a ∈ ({b, c} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, hac] at hm
    have hne3 : ({a, c} : Finset α) ≠ {b, d} := fun h => by
      have hm : a ∈ ({b, d} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, had] at hm
    have hne4 : ({a, d} : Finset α) ≠ {b, c} := fun h => by
      have hm : a ∈ ({b, c} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, hac] at hm
    have hne5 : ({a, d} : Finset α) ≠ {b, d} := fun h => by
      have hm : a ∈ ({b, d} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, had] at hm
    have hne6 : ({b, c} : Finset α) ≠ {b, d} := fun h => by
      have hm : c ∈ ({b, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp [hbc.symm, hcd] at hm
    simp only [S4]
    rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]),
      card_insert_of_notMem (by simp [hne4, hne5]), card_pair hne6]
  refine ⟨by rw [hsh_eq, hS4_card], ?_, ⟨e, he_p, he_nA, hall⟩⟩
  intro T hTN hTc
  have hT_card3 : (T.powersetCard 2).card = 3 := by rw [card_powersetCard, hTc]; decide
  have hbad_le1 : (T.powersetCard 2 \ S4).card ≤ 1 := by
    by_contra! hgt
    have h2 : 2 ≤ (T.powersetCard 2 \ S4).card := hgt
    have hsub2 : T.powersetCard 2 \ S4 ⊆ {e, ({c, d} : Finset α)} := fun E hE => by
      obtain ⟨hET, hnS4⟩ := mem_sdiff.mp hE
      have hEN : E ∈ N.powersetCard 2 := mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hET).1.trans hTN, (mem_powersetCard.mp hET).2⟩
      rcases hpair_class E hEN with rfl | rfl | h3
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact (hnS4 h3).elim
    have he_ne_cd : e ≠ {c, d} := fun h => hnc (h ▸ mem_insert_self c _)
    have heq2 : T.powersetCard 2 \ S4 = {e, ({c, d} : Finset α)} :=
      eq_of_subset_of_card_le hsub2 (by rw [card_pair he_ne_cd]; exact h2)
    have he_inT : e ⊆ T := (mem_powersetCard.mp (mem_sdiff.mp (heq2.symm ▸ mem_insert_self _ _)).1).1
    have hcd_inT : ({c, d} : Finset α) ⊆ T :=
      (mem_powersetCard.mp (mem_sdiff.mp (heq2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1).1
    have hdisj : Disjoint e ({c, d} : Finset α) := by rw [← hcomp_pair]; exact disjoint_sdiff_self_right
    have h4le : 4 ≤ T.card := by
      have := card_le_card (union_subset he_inT hcd_inT)
      rw [card_union_of_disjoint hdisj, hec, card_pair hcd] at this; exact this
    omega
  rw [hsh_eq]
  have hpart := card_sdiff_add_card_inter (T.powersetCard 2) S4
  rw [inter_comm] at hpart
  omega

private theorem eight_nondeletable [Fintype α] {F : Finset (Finset α)}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 8)
    {w : α} (hw : w ∈ usedPoints F) (hnon : (F.nonMemberSubfamily w).Nonempty) :
    (nbr w F).card + 1 ≤ (F.memberSubfamily w).card := by
  by_contra! hlt
  have hdel : (F.memberSubfamily w).card ≤ (nbr w F).card := Nat.lt_succ_iff.mp hlt
  have hGgap := near_delete hgap hdel
  have hGsub : usedPoints (F.nonMemberSubfamily w) ⊆ (usedPoints F).erase w := omit_used F w
  have hG7 : (usedPoints (F.nonMemberSubfamily w)).card ≤ 7 := by
    have := card_le_card hGsub
    have := card_erase_add_one hw
    omega
  have hcls := seven_gap_one_classify hnon (hac.subfamily (omit_sub F w))
    (subfamily_vc hv (omit_sub F w)) (hl.subfamily (omit_sub F w)) hGgap hG7
  have hnd := nondeletable_of_layer_minus_one_classify hac hv hl hgap hw
    (hcls.imp id fun ⟨r, X, hr, hq, hX, heq⟩ => ⟨r, usedPoints (F.nonMemberSubfamily w), X, hr, hq, hX, heq⟩)
  omega

private theorem eight_kill_four_four [Fintype α] {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hQ8 : (usedPoints F).card = 8)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F) (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hdu4 : (nbr u F).card = 4) (hdv4 : (nbr v F).card = 4)
    (hAu : 5 ≤ (F.memberSubfamily u).card) (hBv : 5 ≤ (F.memberSubfamily v).card) :
    False := by
  let A := F.memberSubfamily u
  let B := F.memberSubfamily v
  let C := (F.nonMemberSubfamily u).nonMemberSubfamily v
  let W := ((usedPoints F).erase u).erase v
  have hW6 : W.card = 6 := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    change W.card + 1 = ((usedPoints F).erase u).card at h2; omega
  have hA_g : A ⊆ (nbr u F).powersetCard 2 := by
    have hd := (dense_four (link_ac hac u) (link_min hl u) (by rw [link_support]; omega)
      (by rw [link_support]; omega)).2
    rwa [link_support] at hd
  have hB_g : B ⊆ (nbr v F).powersetCard 2 := by
    have hd := (dense_four (link_ac hac v) (link_min hl v) (by rw [link_support]; omega)
      (by rw [link_support]; omega)).2
    rwa [link_support] at hd
  have hA_le6 : A.card ≤ 6 := (card_le_card hA_g).trans (by rw [card_powersetCard, hdu4]; decide)
  have hB_le6 : B.card ≤ 6 := (card_le_card hB_g).trans (by rw [card_powersetCard, hdv4]; decide)
  have hbudA : (shatteredPairs A).card + 4 + 4 ≤ A.card + 6 + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
    · omega
    · rw [hdu4, hdv4, show (((usedPoints F).erase u).erase v).card = 6 from hW6] at hsh; exact hsh
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hbudB : (shatteredPairs B).card + 4 + 4 ≤ B.card + 6 + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne.symm hn' with hdel | ⟨_, hsh⟩
    · omega
    · have hW6' : (((usedPoints F).erase v).erase u).card = 6 := by
        rw [erase_right_comm]; exact hW6
      rw [hdv4, hdu4, hW6'] at hsh; exact hsh
  have hA_ne6 : A.card ≠ 6 := fun hA6 => by
    have hAeq : A = (nbr u F).powersetCard 2 :=
      eq_of_subset_of_card_le hA_g (by rw [card_powersetCard, hdu4, hA6]; decide)
    have hsh6 : (shatteredPairs A).card = 6 := by
      have hsub : (nbr u F).powersetCard 2 ⊆ shatteredPairs A := fun E hE => by
        obtain ⟨hEN, hEc⟩ := mem_powersetCard.mp hE
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        have hcomp_c : ((nbr u F) \ E).card = 2 := by rw [card_sdiff_of_subset hEN, hdu4, hEc]
        obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < ((nbr u F) \ E).card)
        have hSc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
          have := card_le_card hSE; omega
        rcases hSc with h0 | h1 | h2
        · have hS0 : S = ∅ := card_eq_zero.mp h0; subst hS0
          exact ⟨{p, q}, hAeq ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr
            ⟨(mem_sdiff.mp hp).1, singleton_subset_iff.mpr (mem_sdiff.mp hq).1⟩, card_pair hpq⟩,
            by ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
               rintro ⟨hiE, rfl | rfl⟩; exact (mem_sdiff.mp hp).2 hiE; exact (mem_sdiff.mp hq).2 hiE⟩
        · obtain ⟨r, rfl⟩ := card_eq_one.mp h1
          have hrE : r ∈ E := hSE (mem_singleton_self r)
          have hrp : r ≠ p := fun e => (mem_sdiff.mp hp).2 (e ▸ hrE)
          exact ⟨{r, p}, hAeq ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr
            ⟨hEN hrE, singleton_subset_iff.mpr (mem_sdiff.mp hp).1⟩, card_pair hrp⟩,
            by ext i; simp only [mem_inter, mem_insert, mem_singleton]
               exact ⟨fun ⟨hiE, o⟩ => o.resolve_right fun e => (mem_sdiff.mp hp).2 (e ▸ hiE),
                      fun e => ⟨e ▸ hrE, Or.inl e⟩⟩⟩
        · have hSEeq : S = E := eq_of_subset_of_card_le hSE (by omega)
          subst hSEeq
          exact ⟨S, hAeq ▸ hE, inter_self S⟩
      have hle : (shatteredPairs A).card ≤ 6 :=
        (card_le_card (show shatteredPairs A ⊆ (nbr u F).powersetCard 2 from fun E hE => by
          obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
          obtain ⟨Y, hYA, hEY⟩ := (mem_shatterer.mp hsh).exists_superset
          exact mem_powersetCard.mpr ⟨hEY.trans (mem_powersetCard.mp (hA_g hYA)).1, hEc⟩)).trans
          (by rw [card_powersetCard, hdu4]; decide)
      have hge : 6 ≤ (shatteredPairs A).card := by
        calc 6 = (nbr u F).card.choose 2 := by rw [hdu4]; decide
          _ = ((nbr u F).powersetCard 2).card := (card_powersetCard _ _).symm
          _ ≤ (shatteredPairs A).card := card_le_card hsub
      omega
    omega
  have hB_ne6 : B.card ≠ 6 := fun hB6 => by
    have hBeq : B = (nbr v F).powersetCard 2 :=
      eq_of_subset_of_card_le hB_g (by rw [card_powersetCard, hdv4, hB6]; decide)
    have hsh6 : (shatteredPairs B).card = 6 := by
      have hsub : (nbr v F).powersetCard 2 ⊆ shatteredPairs B := fun E hE => by
        obtain ⟨hEN, hEc⟩ := mem_powersetCard.mp hE
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        have hcomp_c : ((nbr v F) \ E).card = 2 := by rw [card_sdiff_of_subset hEN, hdv4, hEc]
        obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < ((nbr v F) \ E).card)
        have hSc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
          have := card_le_card hSE; omega
        rcases hSc with h0 | h1 | h2
        · have hS0 : S = ∅ := card_eq_zero.mp h0; subst hS0
          exact ⟨{p, q}, hBeq ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr
            ⟨(mem_sdiff.mp hp).1, singleton_subset_iff.mpr (mem_sdiff.mp hq).1⟩, card_pair hpq⟩,
            by ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
               rintro ⟨hiE, rfl | rfl⟩; exact (mem_sdiff.mp hp).2 hiE; exact (mem_sdiff.mp hq).2 hiE⟩
        · obtain ⟨r, rfl⟩ := card_eq_one.mp h1
          have hrE : r ∈ E := hSE (mem_singleton_self r)
          have hrp : r ≠ p := fun e => (mem_sdiff.mp hp).2 (e ▸ hrE)
          exact ⟨{r, p}, hBeq ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr
            ⟨hEN hrE, singleton_subset_iff.mpr (mem_sdiff.mp hp).1⟩, card_pair hrp⟩,
            by ext i; simp only [mem_inter, mem_insert, mem_singleton]
               exact ⟨fun ⟨hiE, o⟩ => o.resolve_right fun e => (mem_sdiff.mp hp).2 (e ▸ hiE),
                      fun e => ⟨e ▸ hrE, Or.inl e⟩⟩⟩
        · have hSEeq : S = E := eq_of_subset_of_card_le hSE (by omega)
          subst hSEeq
          exact ⟨S, hBeq ▸ hE, inter_self S⟩
      have hle : (shatteredPairs B).card ≤ 6 :=
        (card_le_card (show shatteredPairs B ⊆ (nbr v F).powersetCard 2 from fun E hE => by
          obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
          obtain ⟨Y, hYB, hEY⟩ := (mem_shatterer.mp hsh).exists_superset
          exact mem_powersetCard.mpr ⟨hEY.trans (mem_powersetCard.mp (hB_g hYB)).1, hEc⟩)).trans
          (by rw [card_powersetCard, hdv4]; decide)
      have hge : 6 ≤ (shatteredPairs B).card := by
        calc 6 = (nbr v F).card.choose 2 := by rw [hdv4]; decide
          _ = ((nbr v F).powersetCard 2).card := (card_powersetCard _ _).symm
          _ ≤ (shatteredPairs B).card := card_le_card hsub
      omega
    omega
  change 5 ≤ A.card at hAu
  change 5 ≤ B.card at hBv
  have hA5 : A.card = 5 := by omega
  have hB5 : B.card = 5 := by omega
  obtain ⟨hshA4, hTA, eA, heAp, heAnA, hallA⟩ := graph_five_on_four_shat hdu4 hA_g hA5
  obtain ⟨hshB4, hTB, eB, heBp, heBnB, hallB⟩ := graph_five_on_four_shat hdv4 hB_g hB5
  obtain ⟨hDAC, hDAB, hDBC, hshA_H, hshB_H, hshC_H⟩ := three_way_shat hv hne hn
  -- Relate (shadow 2 (cut u v F)).card to C.card + 3
  have hF_card : F.card = C.card + 10 := by
    have h1 := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily v (F.nonMemberSubfamily u)
    have hBv_eq : ((F.nonMemberSubfamily u).memberSubfamily v).card = B.card := by
      congr 1; ext S; simp only [mem_memberSubfamily, mem_nonMemberSubfamily, B]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun huS =>
        hn (mem_nbr.mpr ⟨hne.symm, insert v S, h1, huS, mem_insert_self _ _⟩)⟩, h2⟩⟩
    change A.card + (F.nonMemberSubfamily u).card = F.card at h1
    change ((F.nonMemberSubfamily u).memberSubfamily v).card + C.card =
      (F.nonMemberSubfamily u).card at h2
    omega
  have hH_le : (shadow 2 (cut u v F)).card ≤ C.card + 3 := by
    -- Every pair in shadow 2 (cut u v F) avoids u and v and lies in shadow 2 F
    have hsub1 : shadow 2 (cut u v F) ⊆ shadow 2 F := fun E hE => by
      obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
      rcases (mem_project.mp hS).2 with h1 | h1
      · rcases (mem_project.mp h1).2 with h2 | h2
        · exact mem_shadow.mpr ⟨hEc, S, h2, hES⟩
        · exact mem_shadow.mpr ⟨hEc, insert u S, h2, hES.trans (subset_insert _ _)⟩
      · rcases (mem_project.mp h1).2 with h2 | h2
        · exact mem_shadow.mpr ⟨hEc, insert v S, h2, hES.trans (subset_insert _ _)⟩
        · exact mem_shadow.mpr ⟨hEc, insert u (insert v S), h2,
            hES.trans ((subset_insert _ _).trans (subset_insert _ _))⟩
    have hsub_u : (nbr u F).image (fun i => ({u, i} : Finset α)) ⊆ shadow 2 F := fun E hE => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      obtain ⟨hiu, S, hS, huS, hiS⟩ := mem_nbr.mp hi
      exact mem_shadow.mpr ⟨card_pair hiu.symm, S, hS,
        insert_subset_iff.mpr ⟨huS, singleton_subset_iff.mpr hiS⟩⟩
    have hsub_v : (nbr v F).image (fun i => ({v, i} : Finset α)) ⊆ shadow 2 F := fun E hE => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      obtain ⟨hiv, S, hS, hvS, hiS⟩ := mem_nbr.mp hi
      exact mem_shadow.mpr ⟨card_pair hiv.symm, S, hS,
        insert_subset_iff.mpr ⟨hvS, singleton_subset_iff.mpr hiS⟩⟩
    have hcu : ((nbr u F).image (fun i => ({u, i} : Finset α))).card = 4 := by
      rw [card_image_of_injOn (fun i hi j _ he => by
        have hiu := (mem_nbr.mp hi).1
        have hm : i ∈ ({u, j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hiu)), hdu4]
    have hcv : ((nbr v F).image (fun i => ({v, i} : Finset α))).card = 4 := by
      rw [card_image_of_injOn (fun i hi j _ he => by
        have hiv := (mem_nbr.mp hi).1
        have hm : i ∈ ({v, j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hiv)), hdv4]
    have hduv : Disjoint ((nbr u F).image (fun i => ({u, i} : Finset α)))
        ((nbr v F).image (fun i => ({v, i} : Finset α))) := disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      obtain ⟨j, hj, he⟩ := mem_image.mp h2
      have hv_in : v ∈ ({u, i} : Finset α) := he ▸ mem_insert_self v _
      have : i = v := (mem_insert.mp hv_in).resolve_left hne.symm |> mem_singleton.mp |> Eq.symm
      exact hn (this ▸ hi)
    have hnotuv (E : Finset α) (hE : E ∈ shadow 2 (cut u v F)) : u ∉ E ∧ v ∉ E := by
      obtain ⟨_, S, hS, hES⟩ := mem_shadow.mp hE
      have hnvS : v ∉ S := (mem_project.mp hS).1
      have hnuS : u ∉ S := by
        rcases (mem_project.mp hS).2 with h1 | h1
        · exact (mem_project.mp h1).1
        · exact fun hu' => (mem_project.mp h1).1 (mem_insert_of_mem hu')
      exact ⟨fun h => hnuS (hES h), fun h => hnvS (hES h)⟩
    have hd1 : Disjoint (shadow 2 (cut u v F))
        ((nbr u F).image (fun i => ({u, i} : Finset α)) ∪
         (nbr v F).image (fun i => ({v, i} : Finset α))) := disjoint_left.mpr fun E h1 h2 => by
      rcases mem_union.mp h2 with h2u | h2v
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h2u; exact (hnotuv _ h1).1 (mem_insert_self _ _)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h2v; exact (hnotuv _ h1).2 (mem_insert_self _ _)
    have hc := card_le_card (union_subset hsub1 (union_subset hsub_u hsub_v))
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hduv, hcu, hcv] at hc
    omega
  -- Check |N_u ∩ N_v| ≤ 2 using hTA, hTB and hDAB
  have hinter_le2 : (nbr u F ∩ nbr v F).card ≤ 2 := by
    by_contra! h3
    obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (show 3 ≤ (nbr u F ∩ nbr v F).card by omega)
    have h1 := hTA T (hTsub.trans inter_subset_left) hTc
    have h2 := hTB T (hTsub.trans inter_subset_right) hTc
    have hd : Disjoint (shatteredPairs A ∩ T.powersetCard 2) (shatteredPairs B ∩ T.powersetCard 2) :=
      hDAB.mono inter_subset_left inter_subset_left
    have hc := card_le_card (union_subset (inter_subset_right (s₁ := shatteredPairs A) (s₂ := T.powersetCard 2))
      (inter_subset_right (s₁ := shatteredPairs B) (s₂ := T.powersetCard 2)))
    rw [card_union_of_disjoint hd, card_powersetCard, hTc, show Nat.choose 3 2 = 3 by decide] at hc
    omega
  have hshA_eq : shadow 2 A = A := by
    ext E; simp only [mem_shadow]
    constructor
    · rintro ⟨hEc, S, hS, hES⟩
      have hSc := (mem_powersetCard.mp (hA_g hS)).2
      rwa [eq_of_subset_of_card_le hES (by omega)]
    · intro hEA; exact ⟨(mem_powersetCard.mp (hA_g hEA)).2, E, hEA, Subset.rfl⟩
  have hshB_eq : shadow 2 B = B := by
    ext E; simp only [mem_shadow]
    constructor
    · rintro ⟨hEc, S, hS, hES⟩
      have hSc := (mem_powersetCard.mp (hB_g hS)).2
      rwa [eq_of_subset_of_card_le hES (by omega)]
    · intro hEB; exact ⟨(mem_powersetCard.mp (hB_g hEB)).2, E, hEB, Subset.rfl⟩
  have hAB_inter_le1 : (A ∩ B).card ≤ 1 := by
    have hsub : A ∩ B ⊆ (nbr u F ∩ nbr v F).powersetCard 2 := fun E hE => by
      obtain ⟨hEA, hEB⟩ := mem_inter.mp hE
      have h1 := mem_powersetCard.mp (hA_g hEA)
      have h2 := mem_powersetCard.mp (hB_g hEB)
      exact mem_powersetCard.mpr ⟨subset_inter h1.1 h2.1, h1.2⟩
    have h1le : ((nbr u F ∩ nbr v F).powersetCard 2).card ≤ 1 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 hinter_le2).trans (by decide)
    exact (card_le_card hsub).trans h1le
  have hAB_ge9 : 9 ≤ (A ∪ B).card := by
    have := card_union_add_card_inter A B; omega
  have hAB_sub_H : A ∪ B ⊆ shadow 2 (cut u v F) := by
    rw [← hshA_eq, ← hshB_eq]; exact union_subset hshA_H hshB_H
  have hC_ge6 : 6 ≤ C.card := by
    have := card_le_card hAB_sub_H; omega
  change shadow 2 C ⊆ shadow 2 (cut u v F) at hshC_H
  by_cases hC7 : 7 ≤ C.card
  · have hC_used : usedPoints C ⊆ W := fun i hi => by
      obtain ⟨S, hSC, hiS⟩ := mem_used.mp hi
      obtain ⟨hSu, hnv⟩ := mem_nonMemberSubfamily.mp hSC
      obtain ⟨hSF, hnu⟩ := mem_nonMemberSubfamily.mp hSu
      exact mem_erase.mpr ⟨fun e => hnv (e ▸ hiS), mem_erase.mpr ⟨fun e => hnu (e ▸ hiS), in_used hSF hiS⟩⟩
    have hCdef := six_seven_shat_deficit_le_four (hac.subfamily ((omit_sub _ _).trans (omit_sub _ _)))
      (subfamily_vc hv ((omit_sub _ _).trans (omit_sub _ _))) hC_used hW6 hC7
    have hsh_sub (M : Finset (Finset α)) : shatteredPairs M ⊆ shadow 2 M := fun E hE => by
      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
      obtain ⟨S, hS, hES⟩ := (mem_shatterer.mp hsh).exists_superset
      exact mem_shadow.mpr ⟨hEc, S, hS, hES⟩
    have hc := card_le_card (union_subset (union_subset ((hsh_sub A).trans hshA_H)
      ((hsh_sub B).trans hshB_H)) ((hsh_sub C).trans hshC_H))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hDAC, hDBC⟩),
      card_union_of_disjoint hDAB, hshA4, hshB4] at hc
    dsimp only [C] at hF_card hH_le hCdef hc hC7
    omega
  · have hC6 : C.card = 6 := by omega
    have hAB_eq_H : A ∪ B = shadow 2 (cut u v F) :=
      eq_of_subset_of_card_le hAB_sub_H (by omega)
    have hAB_card9 : (A ∪ B).card = 9 := by
      have := card_le_card hAB_sub_H; omega
    have hAB_inter1 : (A ∩ B).card = 1 := by
      have := card_union_add_card_inter A B; omega
    have heA_notB : eA ∉ B := fun heAB => by
      have hsub : A ∩ B ⊆ ((nbr u F ∩ nbr v F).powersetCard 2).erase eA := fun E hE =>
        mem_erase.mpr ⟨fun h => heAnA (h ▸ (mem_inter.mp hE).1),
          mem_powersetCard.mpr ⟨subset_inter (mem_powersetCard.mp (hA_g (mem_inter.mp hE).1)).1
            (mem_powersetCard.mp (hB_g (mem_inter.mp hE).2)).1,
            (mem_powersetCard.mp (hA_g (mem_inter.mp hE).1)).2⟩⟩
      have heA_in : eA ∈ (nbr u F ∩ nbr v F).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_inter (mem_powersetCard.mp heAp).1 (mem_powersetCard.mp (hB_g heAB)).1,
          (mem_powersetCard.mp heAp).2⟩
      have hc := card_le_card hsub
      have he := card_erase_add_one heA_in
      have hle1 : ((nbr u F ∩ nbr v F).powersetCard 2).card ≤ 1 := by
        rw [card_powersetCard]; exact (Nat.choose_le_choose 2 hinter_le2).trans (by decide)
      omega
    have heB_notA : eB ∉ A := fun heBA => by
      have hsub : A ∩ B ⊆ ((nbr u F ∩ nbr v F).powersetCard 2).erase eB := fun E hE =>
        mem_erase.mpr ⟨fun h => heBnB (h ▸ (mem_inter.mp hE).2),
          mem_powersetCard.mpr ⟨subset_inter (mem_powersetCard.mp (hA_g (mem_inter.mp hE).1)).1
            (mem_powersetCard.mp (hB_g (mem_inter.mp hE).2)).1,
            (mem_powersetCard.mp (hA_g (mem_inter.mp hE).1)).2⟩⟩
      have heB_in : eB ∈ (nbr u F ∩ nbr v F).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_inter (mem_powersetCard.mp (hA_g heBA)).1 (mem_powersetCard.mp heBp).1,
          (mem_powersetCard.mp heBp).2⟩
      have hc := card_le_card hsub
      have he := card_erase_add_one heB_in
      have hle1 : ((nbr u F ∩ nbr v F).powersetCard 2).card ≤ 1 := by
        rw [card_powersetCard]; exact (Nat.choose_le_choose 2 hinter_le2).trans (by decide)
      omega
    have hC_sub_pair (S : Finset α) (hSC : S ∈ C) :
        (S ⊆ nbr u F ∧ ¬ eA ⊆ S) ∨ (S ⊆ nbr v F ∧ ¬ eB ⊆ S) := by
      have hS_pairs : ∀ {p q}, p ∈ S → q ∈ S → p ≠ q → ({p, q} : Finset α) ∈ A ∪ B :=
        fun hp hq hpq => hAB_eq_H.symm ▸ hshC_H (mem_shadow.mpr
          ⟨card_pair hpq, S, hSC, insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩⟩)
      have hno_cross : S ⊆ nbr u F ∨ S ⊆ nbr v F := by
        by_contra hnot
        simp only [not_or, Finset.not_subset] at hnot
        obtain ⟨⟨p, hpS, hpnu⟩, ⟨q, hqS, hqnv⟩⟩ := hnot
        have hpq : p ≠ q := fun e => by
          subst e
          have hS3 : 3 ≤ S.card := hl S (omit_sub _ _ (omit_sub _ _ hSC))
          obtain ⟨r, hrS, hpr⟩ : ∃ r ∈ S, p ≠ r := by
            obtain ⟨r, hr⟩ := card_pos.mp (by have := card_erase_add_one hpS; omega : 0 < (S.erase p).card)
            exact ⟨r, mem_of_mem_erase hr, (mem_erase.mp hr).1.symm⟩
          rcases mem_union.mp (hS_pairs hpS hrS hpr) with hA' | hB'
          · exact hpnu ((mem_powersetCard.mp (hA_g hA')).1 (mem_insert_self _ _))
          · exact hqnv ((mem_powersetCard.mp (hB_g hB')).1 (mem_insert_self _ _))
        rcases mem_union.mp (hS_pairs hpS hqS hpq) with hA' | hB'
        · exact hpnu ((mem_powersetCard.mp (hA_g hA')).1 (mem_insert_self _ _))
        · exact hqnv ((mem_powersetCard.mp (hB_g hB')).1 (mem_insert_of_mem (mem_singleton_self _)))
      rcases hno_cross with hSu | hSv
      · left; refine ⟨hSu, fun heS => ?_⟩
        have hm : eA ∈ A ∪ B := hAB_eq_H.symm ▸ hshC_H (mem_shadow.mpr ⟨(mem_powersetCard.mp heAp).2, S, hSC, heS⟩)
        exact (mem_union.mp hm).elim heAnA heA_notB
      · right; refine ⟨hSv, fun heS => ?_⟩
        have hm : eB ∈ A ∪ B := hAB_eq_H.symm ▸ hshC_H (mem_shadow.mpr ⟨(mem_powersetCard.mp heBp).2, S, hSC, heS⟩)
        exact (mem_union.mp hm).elim heB_notA heBnB
    have hcount_side (N e : Finset α) (hN4 : N.card = 4) (he : e ∈ N.powersetCard 2) :
        (C.filter fun S => S ⊆ N ∧ ¬ e ⊆ S).card ≤ 2 := by
      have hsub : C.filter (fun S => S ⊆ N ∧ ¬ e ⊆ S) ⊆ e.image (fun p => N.erase p) := by
        intro S hS
        obtain ⟨hSC, hSN, hneS⟩ := mem_filter.mp hS
        have hS3 : 3 ≤ S.card := hl S (omit_sub _ _ (omit_sub _ _ hSC))
        obtain ⟨p, hpe, hpnS⟩ : ∃ p ∈ e, p ∉ S := by
          by_contra! hall; exact hneS hall
        refine mem_image.mpr ⟨p, hpe, ?_⟩
        have hSer : S ⊆ N.erase p := subset_erase.mpr ⟨hSN, hpnS⟩
        have hpN : p ∈ N := (mem_powersetCard.mp he).1 hpe
        have hc : (N.erase p).card = 3 := by have := card_erase_add_one hpN; omega
        exact (eq_of_subset_of_card_le hSer (by omega)).symm
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [(mem_powersetCard.mp he).2]))
    have hcov : C ⊆ (C.filter fun S => S ⊆ nbr u F ∧ ¬ eA ⊆ S) ∪
        (C.filter fun S => S ⊆ nbr v F ∧ ¬ eB ⊆ S) := fun S hS =>
      (hC_sub_pair S hS).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hS, h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hS, h⟩))
    have hc := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hcount_side (nbr u F) eA hdu4 heAp) (hcount_side (nbr v F) eB hdv4 heBp)))
    omega

theorem eight_complete [Fintype α] {F : Finset (Finset α)}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 8) :
    ∀ u ∈ usedPoints F, ∀ v ∈ usedPoints F, u ≠ v → v ∈ nbr u F := by
  by_cases h7 : (usedPoints F).card ≤ 7
  · exact fun u hu v hv' hne => seven_complete hac hv hl hgap h7 u hu v hv' hne.symm
  have hQ8 : (usedPoints F).card = 8 := by omega
  intro u hu v hv' hne
  by_contra hn
  have hnon_u : (F.nonMemberSubfamily u).Nonempty := by
    obtain ⟨S, hSF, hvS⟩ := mem_used.mp hv'
    exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hSF, fun huS => hn (mem_nbr.mpr ⟨hne.symm, S, hSF, huS, hvS⟩)⟩⟩
  have hnon_v : (F.nonMemberSubfamily v).Nonempty := by
    obtain ⟨S, hSF, huS⟩ := mem_used.mp hu
    exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hSF, fun hvS => hn (mem_nbr.mpr ⟨hne.symm, S, hSF, huS, hvS⟩)⟩⟩
  have hAu := eight_nondeletable hac hv hl hgap hsize hu hnon_u
  have hBv := eight_nondeletable hac hv hl hgap hsize hv' hnon_v
  have hdu_ge3 : 3 ≤ (nbr u F).card := near_degree hac hv hl hgap hu hnon_u
  have hdv_ge3 : 3 ≤ (nbr v F).card := near_degree hac hv hl hgap hv' hnon_v
  have hdu_ge4 : 4 ≤ (nbr u F).card := by
    by_contra! hlt
    have := small_ac (link_ac hac u) (by rw [link_support]; omega)
    omega
  have hdv_ge4 : 4 ≤ (nbr v F).card := by
    by_contra! hlt
    have := small_ac (link_ac hac v) (by rw [link_support]; omega)
    omega
  have hW_card : (((usedPoints F).erase u).erase v).card = 6 := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    omega
  have hdu_le6 : (nbr u F).card ≤ 6 := by
    have hsub : nbr u F ⊆ ((usedPoints F).erase u).erase v := fun i hi =>
      mem_erase.mpr ⟨fun e => hn (e ▸ hi), mem_erase.mpr ⟨(mem_nbr.mp hi).1, (mem_filter.mp hi).1⟩⟩
    exact (card_le_card hsub).trans hW_card.le
  have hdv_le6 : (nbr v F).card ≤ 6 := by
    have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
    have hsub : nbr v F ⊆ ((usedPoints F).erase u).erase v := fun i hi =>
      mem_erase.mpr ⟨(mem_nbr.mp hi).1, mem_erase.mpr ⟨fun e => hn' (e ▸ hi), (mem_filter.mp hi).1⟩⟩
    exact (card_le_card hsub).trans hW_card.le
  by_cases hdu4 : (nbr u F).card = 4
  · have hA_g : F.memberSubfamily u ⊆ (nbr u F).powersetCard 2 := by
      have hd := (dense_four (link_ac hac u) (link_min hl u) (by rw [link_support]; omega)
        (by rw [link_support]; omega)).2
      rwa [link_support] at hd
    have hdv_le4 := (eight_nonedge_graph_degree_le_four hac hv hl hgap hu hv' hne hn hsize
      (fun e he => (mem_powersetCard.mp (hA_g he)).2) hAu hBv).1
    exact eight_kill_four_four hac hv hl hgap hQ8 hu hv' hne hn hdu4 (by omega) (by omega) (by omega)
  by_cases hdv4 : (nbr v F).card = 4
  · have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
    have hB_g : F.memberSubfamily v ⊆ (nbr v F).powersetCard 2 := by
      have hd := (dense_four (link_ac hac v) (link_min hl v) (by rw [link_support]; omega)
        (by rw [link_support]; omega)).2
      rwa [link_support] at hd
    have hdu_le4 := (eight_nonedge_graph_degree_le_four hac hv hl hgap hv' hu hne.symm hn' hsize
      (fun e he => (mem_powersetCard.mp (hB_g he)).2) hBv hAu).1
    exact eight_kill_four_four hac hv hl hgap hQ8 hu hv' hne hn (by omega) hdv4 (by omega) (by omega)
  by_cases hdu5 : (nbr u F).card = 5
  · have hbud : (shatteredPairs (F.memberSubfamily u)).card + 5 + (nbr v F).card ≤
        (F.memberSubfamily u).card + 6 + 1 := by
      rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
      · omega
      · rw [hdu5, hW_card] at hsh; exact hsh
    have h5 := (five_shattered_sharp (link_ac hac u) (link_support F u).subset hdu5).2.1 (by omega)
    omega
  by_cases hdv5 : (nbr v F).card = 5
  · have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
    have hbud : (shatteredPairs (F.memberSubfamily v)).card + 5 + (nbr u F).card ≤
        (F.memberSubfamily v).card + 6 + 1 := by
      rcases nonedge_shattered_deficit hac hv hl hgap hne.symm hn' with hdel | ⟨_, hsh⟩
      · omega
      · have hW' : (((usedPoints F).erase v).erase u).card = 6 := by rw [erase_right_comm]; exact hW_card
        rw [hdv5, hW'] at hsh; exact hsh
    have h5 := (five_shattered_sharp (link_ac hac v) (link_support F v).subset hdv5).2.1 (by omega)
    omega
  -- Both endpoints have degree 6
  have hdu6 : (nbr u F).card = 6 := by omega
  have hdv6 : (nbr v F).card = 6 := by omega
  have hbud : (shatteredPairs (F.memberSubfamily u)).card + 6 + 6 ≤
      (F.memberSubfamily u).card + 6 + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
    · omega
    · rw [hdu6, hdv6, hW_card] at hsh; exact hsh
  have hAsub : F.memberSubfamily u ⊆ project u F := fun S hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
  have hAvc : (F.memberSubfamily u).vcDim ≤ 2 := subfamily_vc (project_vc hv u) hAsub
  have h6 := six_seven_shat_deficit_le_four (link_ac hac u) hAvc (link_support F u).subset hdu6 (by omega)
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.six_seven_shat_deficit_le_four
#print axioms VCShadow.Sections.eight_complete
