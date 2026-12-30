import EightClassify
import UniversalDeficit

/-!
# Gap-one pair shadow completeness on at most nine used points

Combining `UniversalDeficit`, `EightClassify`, `NoAttach`, `NearDegreeLaw`, and
`SevenGap.five_shattered_sharp`, we prove `nine_complete`: every VC-2 antichain `F`
with `Large 2 F` (`3 ≤ |A|`), `|shadow 2 F| ≤ |F| + 1`, and `|usedPoints F| ≤ 9`
has complete pair shadow on `usedPoints F`.

Key structural lemmas (several holding on arbitrary ground sets):
1. (`vc1_exists_leaf`) Every VC-1 family of size at least 2 has a shattered
   coordinate `x ∈ shat1 C` with `|C_x| = 1` or `|C_{-x}| = 1`.
2. (`five_near_shat_deficit_le_one`) Any 5-neighbor link `F_u` of a gap-one VC-2
   antichain with `6 ≤ |F_u|` satisfies `|F_u| ≤ |shatteredPairs F_u| + 1`.
3. (`low_shat_handshaking`, `low_shat_leaf`) For any VC-2 antichain `C` with
   `Large 2 C` and `|shatteredPairs C| ≤ 3`, every point satisfies
   `|C_x| ≤ |nbr x C|` (strictly if `|C_x| ≤ 2`), yielding `3 * |C| ≤ 2 * |shadow 2 C|`;
   and whenever `|shat1 C| = |C|` and `d_shat(x) = 0`, `|C_x| = 1` or `|C_{-x}| = 1`.
4. (`nine_complete`) On 9 used points, `nonedge_endpoint_degree_le_sub_four` and
   `five_near_shat_deficit_le_one` reduce any non-deletable nonedge to degree pairs
   `(4, 4)` or `(5, 4)` with `|F_u| ∈ {6, 7}`, all ruled out by the triple-disjoint
   rest-section deficit (`nonedge_rest_deficit_ge_five`) and the low-shattering
   shadow floors above.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

/-- Every VC-1 family of size at least 2 has a coordinate `x ∈ shat1 C`
splitting off a single set (`|C_x| = 1` or `|C_{-x}| = 1`). -/
theorem vc1_exists_leaf [Fintype α] {C : Finset (Finset α)}
    (hv : C.vcDim ≤ 1) (h2 : 2 ≤ C.card) :
    ∃ x ∈ shat1 C, (C.memberSubfamily x).card = 1 ∨ (C.nonMemberSubfamily x).card = 1 := by
  let partA (x : α) : Finset (Finset α) := C.filter fun S => x ∈ S
  let partB (x : α) : Finset (Finset α) := C.filter fun S => x ∉ S
  have hpartA_card (x : α) : (partA x).card = (C.memberSubfamily x).card := by
    refine card_bij (fun S _ => S.erase x) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSC, hxS⟩ := mem_filter.mp hS
      exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxS], notMem_erase x S⟩
    · intro S1 h1 S2 h2 he
      have hx1 := (mem_filter.mp h1).2
      have hx2 := (mem_filter.mp h2).2
      rw [← insert_erase hx1, ← insert_erase hx2, he]
    · intro S hS
      obtain ⟨hSC, hnx⟩ := mem_memberSubfamily.mp hS
      exact ⟨insert x S, mem_filter.mpr ⟨hSC, mem_insert_self _ _⟩, erase_insert hnx⟩
  have hpartB_eq (x : α) : partB x = C.nonMemberSubfamily x := by
    ext S; simp [partB, mem_nonMemberSubfamily]
  have hsh1_ne : (shat1 C).Nonempty := by
    obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp (by omega : 1 < C.card)
    have hex : ∃ y, (y ∈ A ∧ y ∉ B) ∨ (y ∈ B ∧ y ∉ A) := by
      by_contra! hall
      apply hne; ext y
      have := hall y; tauto
    obtain ⟨y, hy⟩ := hex
    refine ⟨y, mem_shat1.mpr fun S hS => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rcases hy with ⟨_, hnyB⟩ | ⟨_, hnyA⟩
      · exact ⟨B, hB, by ext z; simp [hnyB]⟩
      · exact ⟨A, hA, by ext z; simp [hnyA]⟩
    · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      rw [hSy]
      rcases hy with ⟨hyA, _⟩ | ⟨hyB, _⟩
      · exact ⟨A, hA, by ext z; simp [hyA]⟩
      · exact ⟨B, hB, by ext z; simp [hyB]⟩
  let L : Finset (Finset (Finset α)) := (shat1 C).image partA ∪ (shat1 C).image partB
  have hL_ne : L.Nonempty := by
    obtain ⟨x, hx⟩ := hsh1_ne
    exact ⟨partA x, mem_union_left _ (mem_image_of_mem _ hx)⟩
  obtain ⟨P, hPL, hPmin⟩ := exists_min_image L card hL_ne
  have hP_pos : 1 ≤ P.card := by
    rcases mem_union.mp hPL with hA | hB
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      obtain ⟨S, hSC, hEq⟩ := (mem_shat1.mp hx) (Subset.rfl : ({x} : Finset α) ⊆ {x})
      have hxS : x ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
      exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hSC, hxS⟩⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
      obtain ⟨S, hSC, hEq⟩ := (mem_shat1.mp hx) (empty_subset {x})
      have hnxS : x ∉ S := fun hxS => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxS⟩)
      exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hSC, hnxS⟩⟩
  have hP1 : P.card = 1 := by
    by_contra hne1
    have hP2 : 1 < P.card := by omega
    obtain ⟨S1, hS1, S2, hS2, hS12⟩ := one_lt_card.mp hP2
    have hex : ∃ y, (y ∈ S1 ∧ y ∉ S2) ∨ (y ∈ S2 ∧ y ∉ S1) := by
      by_contra! hall; apply hS12; ext y; have := hall y; tauto
    obtain ⟨y, hy⟩ := hex
    have hPsub : P ⊆ C := by
      rcases mem_union.mp hPL with hA | hB
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact filter_subset _ _
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hB; exact filter_subset _ _
    have hy_sh : y ∈ shat1 C := mem_shat1.mpr fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · rcases hy with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact ⟨S2, hPsub hS2, by ext z; simp [h2]⟩
        · exact ⟨S1, hPsub hS1, by ext z; simp [h1]⟩
      · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
        rw [hSy]
        rcases hy with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨S1, hPsub hS1, by ext z; simp [h1]⟩
        · exact ⟨S2, hPsub hS2, by ext z; simp [h2]⟩
    -- Obtain `x ∈ shat1 C` defining `P`, and note `C \ P` is the complementary part.
    have hPc_ne : (C \ P).Nonempty := by
      rcases mem_union.mp hPL with hA | hB
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        obtain ⟨S, hSC, hEq⟩ := (mem_shat1.mp hx) (empty_subset {x})
        have hnxS : x ∉ S := fun hxS => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxS⟩)
        exact ⟨S, mem_sdiff.mpr ⟨hSC, fun hm => hnxS (mem_filter.mp hm).2⟩⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
        obtain ⟨S, hSC, hEq⟩ := (mem_shat1.mp hx) (Subset.rfl : ({x} : Finset α) ⊆ {x})
        have hxS : x ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
        exact ⟨S, mem_sdiff.mpr ⟨hSC, fun hm => (mem_filter.mp hm).2 hxS⟩⟩
    -- Either `C \ P ⊆ partB y` (so `partA y ⊊ P`) or `C \ P ⊆ partA y` (so `partB y ⊊ P`).
    have hsplit : (∀ S ∈ C \ P, y ∉ S) ∨ (∀ S ∈ C \ P, y ∈ S) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨T1, hT1, hyT1⟩, ⟨T2, hT2, hnyT2⟩⟩ := hboth
      have hsh_xy : ∃ x, x ≠ y ∧ C.Shatters {x, y} := by
        rcases mem_union.mp hPL with hA | hB
        · obtain ⟨x, _, hPeq⟩ := mem_image.mp hA
          subst hPeq
          have hxy : x ≠ y := by
            intro he; subst he
            exact (mem_sdiff.mp hT1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT1).1, hyT1⟩)
          refine ⟨x, hxy, fun U hU => ?_⟩
          by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
          · rcases hy with ⟨hy1, _⟩ | ⟨hy2, _⟩
            · refine ⟨S1, (mem_filter.mp hS1).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hx1 := (mem_filter.mp hS1).2
              constructor
              · rintro ⟨rfl | rfl, _⟩; exact hxU; exact hyU
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact ⟨Or.inl rfl, hx1⟩
                · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hy1⟩
            · refine ⟨S2, (mem_filter.mp hS2).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hx2 := (mem_filter.mp hS2).2
              constructor
              · rintro ⟨rfl | rfl, _⟩; exact hxU; exact hyU
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact ⟨Or.inl rfl, hx2⟩
                · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hy2⟩
          · rcases hy with ⟨_, hny2⟩ | ⟨_, hny1⟩
            · refine ⟨S2, (mem_filter.mp hS2).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hx2 := (mem_filter.mp hS2).2
              constructor
              · rintro ⟨rfl | rfl, hz2⟩; exact hxU; exact (hny2 hz2).elim
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact ⟨Or.inl rfl, hx2⟩
                · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
            · refine ⟨S1, (mem_filter.mp hS1).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hx1 := (mem_filter.mp hS1).2
              constructor
              · rintro ⟨rfl | rfl, hz1⟩; exact hxU; exact (hny1 hz1).elim
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact ⟨Or.inl rfl, hx1⟩
                · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
          · have hnxT1 : x ∉ T1 := fun hx1 => (mem_sdiff.mp hT1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT1).1, hx1⟩)
            refine ⟨T1, (mem_sdiff.mp hT1).1, ?_⟩
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz1⟩; exact (hnxT1 hz1).elim; exact hyU
            · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
              · exact (hxU hzU).elim
              · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hyT1⟩
          · have hnxT2 : x ∉ T2 := fun hx2 => (mem_sdiff.mp hT2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT2).1, hx2⟩)
            refine ⟨T2, (mem_sdiff.mp hT2).1, ?_⟩
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz2⟩; exact (hnxT2 hz2).elim; exact (hnyT2 hz2).elim
            · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
              · exact (hxU hzU).elim
              · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
        · obtain ⟨x, _, hPeq⟩ := mem_image.mp hB
          subst hPeq
          have hxy : x ≠ y := by
            intro he; subst he
            exact (mem_sdiff.mp hT2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT2).1, hnyT2⟩)
          refine ⟨x, hxy, fun U hU => ?_⟩
          by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
          · have hxT1 : x ∈ T1 := by
              by_contra hnx; exact (mem_sdiff.mp hT1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT1).1, hnx⟩)
            refine ⟨T1, (mem_sdiff.mp hT1).1, ?_⟩
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, _⟩; exact hxU; exact hyU
            · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
              · exact ⟨Or.inl rfl, hxT1⟩
              · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hyT1⟩
          · have hxT2 : x ∈ T2 := by
              by_contra hnx; exact (mem_sdiff.mp hT2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT2).1, hnx⟩)
            refine ⟨T2, (mem_sdiff.mp hT2).1, ?_⟩
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz2⟩; exact hxU; exact (hnyT2 hz2).elim
            · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
              · exact ⟨Or.inl rfl, hxT2⟩
              · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
          · rcases hy with ⟨hy1, _⟩ | ⟨hy2, _⟩
            · refine ⟨S1, (mem_filter.mp hS1).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hnx1 := (mem_filter.mp hS1).2
              constructor
              · rintro ⟨rfl | rfl, hz1⟩; exact (hnx1 hz1).elim; exact hyU
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact (hxU hzU).elim
                · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hy1⟩
            · refine ⟨S2, (mem_filter.mp hS2).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hnx2 := (mem_filter.mp hS2).2
              constructor
              · rintro ⟨rfl | rfl, hz2⟩; exact (hnx2 hz2).elim; exact hyU
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact (hxU hzU).elim
                · rw [mem_singleton.mp hz']; exact ⟨Or.inr rfl, hy2⟩
          · rcases hy with ⟨_, hny2⟩ | ⟨_, hny1⟩
            · refine ⟨S2, (mem_filter.mp hS2).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hnx2 := (mem_filter.mp hS2).2
              constructor
              · rintro ⟨rfl | rfl, hz2⟩; exact (hnx2 hz2).elim; exact (hny2 hz2).elim
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact (hxU hzU).elim
                · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
            · refine ⟨S1, (mem_filter.mp hS1).1, ?_⟩
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              have hnx1 := (mem_filter.mp hS1).2
              constructor
              · rintro ⟨rfl | rfl, hz1⟩; exact (hnx1 hz1).elim; exact (hny1 hz1).elim
              · intro hzU; rcases mem_insert.mp (hU hzU) with rfl | hz'
                · exact (hxU hzU).elim
                · exact (hyU (mem_singleton.mp hz' ▸ hzU)).elim
      obtain ⟨x, hxy, hsh⟩ := hsh_xy
      have := hsh.card_le_vcDim.trans hv
      rw [card_pair hxy] at this
      omega
    rcases hsplit with hB_all | hA_all
    · have hsubA : partA y ⊆ P := fun S hS => by
        obtain ⟨hSC, hyS⟩ := mem_filter.mp hS
        by_contra hnp; exact hB_all S (mem_sdiff.mpr ⟨hSC, hnp⟩) hyS
      have hssub : partA y ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hsubA, fun he => by
        rcases hy with ⟨_, hny2⟩ | ⟨_, hny1⟩
        · have h2 : S2 ∈ partA y := he.symm ▸ hS2
          exact hny2 (mem_filter.mp h2).2
        · have h1 : S1 ∈ partA y := he.symm ▸ hS1
          exact hny1 (mem_filter.mp h1).2⟩
      have hlt := card_lt_card hssub
      have hge := hPmin (partA y) (mem_union_left _ (mem_image_of_mem _ hy_sh))
      omega
    · have hsubB : partB y ⊆ P := fun S hS => by
        obtain ⟨hSC, hnyS⟩ := mem_filter.mp hS
        by_contra hnp; exact hnyS (hA_all S (mem_sdiff.mpr ⟨hSC, hnp⟩))
      have hssub : partB y ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hsubB, fun he => by
        rcases hy with ⟨hy1, _⟩ | ⟨hy2, _⟩
        · have h1 : S1 ∈ partB y := he.symm ▸ hS1
          exact (mem_filter.mp h1).2 hy1
        · have h2 : S2 ∈ partB y := he.symm ▸ hS2
          exact (mem_filter.mp h2).2 hy2⟩
      have hlt := card_lt_card hssub
      have hge := hPmin (partB y) (mem_union_right _ (mem_image_of_mem _ hy_sh))
      omega
  rcases mem_union.mp hPL with hA | hB
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact ⟨x, hx, Or.inl (by rw [← hpartA_card, hP1])⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
    exact ⟨x, hx, Or.inr (by rw [← hpartB_eq, hP1])⟩

/-- Any 5-neighbor link `F_u` of a gap-one VC-2 antichain with `6 ≤ |F_u|`
satisfies `|F_u| ≤ |shatteredPairs F_u| + 1`. -/
theorem five_near_shat_deficit_le_one [Fintype α] {F : Finset (Finset α)} {u : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hd5 : (nbr u F).card = 5) (h6 : 6 ≤ (F.memberSubfamily u).card) :
    (F.memberSubfamily u).card ≤ (shatteredPairs (F.memberSubfamily u)).card + 1 := by
  set L := F.memberSubfamily u
  have hL_ac : IsAC L := link_ac hac u
  have hL_vc : L.vcDim ≤ 2 := subfamily_vc (project_vc hv u) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
  have hL_l1 : Large 1 L := link_min hl u
  have hL_used : usedPoints L = nbr u F := link_support F u
  by_cases h7 : 7 ≤ L.card
  · have h := vc2_ac_shat_deficit_le_four_on hL_ac hL_vc hL_used.subset (by omega) (by omega)
    omega
  have hL6 : L.card = 6 := by omega
  by_contra! hlt
  have hsh4 : (shatteredPairs L).card ≤ 4 := by omega
  have hsum : ∑ x ∈ nbr u F, (((nbr u F).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card =
      2 * (shatteredPairs L).card := sum_deg_shat hL_used.subset
  have hex_x : ∃ x ∈ nbr u F,
      (((nbr u F).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card ≤ 1 := by
    by_contra! hall
    have hge : 10 ≤ ∑ x ∈ nbr u F, (((nbr u F).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card := by
      calc 10 = ∑ _x ∈ nbr u F, 2 := by rw [sum_const, hd5]; decide
        _ ≤ _ := sum_le_sum fun x hx => hall x hx
    omega
  obtain ⟨x, hxNu, hdx1⟩ := hex_x
  have hpart : (L.memberSubfamily x).card + (L.nonMemberSubfamily x).card = 6 := by
    have := card_memberSubfamily_add_card_nonMemberSubfamily x L; omega
  have hx_pos : 1 ≤ (L.memberSubfamily x).card := by
    obtain ⟨B, hBL, hxB⟩ := mem_used.mp (hL_used.symm ▸ hxNu)
    exact card_pos.mpr ⟨B.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩⟩
  have hnear : (nbr x L).card ≤ (L.nonMemberSubfamily x).card + 1 :=
    near_link_degree_le_omit hac hv hl hgap hxNu
  have hle3 : (L.memberSubfamily x).card ≤ 3 := by
    by_contra! hge4
    have hnbr_le3 : (nbr x L).card ≤ 3 := by omega
    have hsp := ac_sperner (link_ac hL_ac x)
    rw [link_support] at hsp
    have hsp3 := hsp.trans ((Nat.choose_le_choose _ hnbr_le3).trans (Nat.choose_le_middle _ _))
    have hc3 : Nat.choose 3 (3 / 2) = 3 := by decide
    omega
  have hdeg := deg_shat_ge hL_ac hL_used.subset hd5 hxNu
  have hL1 : (L.memberSubfamily x).card = 1 := by omega
  have hL0 : (L.nonMemberSubfamily x).card = 5 := by omega
  set Q4 := (nbr u F).erase x
  have hQ4 : Q4.card = 4 := by
    have h1 := card_erase_add_one hxNu
    change Q4.card + 1 = (nbr u F).card at h1
    omega
  set N := L.nonMemberSubfamily x
  have hN_used : usedPoints N ⊆ Q4 := (omit_used L x).trans (erase_subset_erase x hL_used.subset)
  have hN_l1 : Large 1 N := hL_l1.subfamily (omit_sub L x)
  have hN_ac : IsAC N := hL_ac.subfamily (omit_sub L x)
  have hN_pairs : N ⊆ Q4.powersetCard 2 := by
    have hNU4 : (usedPoints N).card ≤ 4 := hQ4 ▸ card_le_card hN_used
    have hd4 := dense_four hN_ac hN_l1 hNU4 (by omega)
    have hUeq : usedPoints N = Q4 := eq_of_subset_of_card_le hN_used (by omega)
    exact hUeq ▸ hd4.2
  have hmiss1 : (Q4.powersetCard 2 \ N).card = 1 := by
    have := card_sdiff_add_card_eq_card hN_pairs
    rw [card_powersetCard, hQ4, show Nat.choose 4 2 = 6 by decide] at this
    omega
  obtain ⟨e0, he0_eq⟩ := card_eq_one.mp hmiss1
  have he0_mem : e0 ∈ Q4.powersetCard 2 \ N := he0_eq ▸ mem_singleton_self e0
  obtain ⟨he0Q, he0c⟩ := mem_powersetCard.mp (mem_sdiff.mp he0_mem).1
  let e1 := Q4 \ e0
  have he1Q : e1 ⊆ Q4 := sdiff_subset
  have he1c : e1.card = 2 := by rw [card_sdiff_of_subset he0Q, hQ4, he0c]
  have he1_ne : e1 ≠ e0 := fun he => by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < e1.card)
    exact (mem_sdiff.mp ha).2 (he ▸ ha)
  have he1N : e1 ∈ N := by
    by_contra hne
    have : e1 ∈ Q4.powersetCard 2 \ N := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨he1Q, he1c⟩, hne⟩
    rw [he0_eq, mem_singleton] at this
    exact he1_ne this
  obtain ⟨S, hSx_eq⟩ := card_eq_one.mp hL1
  have hS_mem : S ∈ L.memberSubfamily x := hSx_eq ▸ mem_singleton_self S
  obtain ⟨hxSL, hnxS⟩ := mem_memberSubfamily.mp hS_mem
  have hSQ4 : S ⊆ Q4 := fun i hi =>
    mem_erase.mpr ⟨fun he => hnxS (he ▸ hi), hL_used ▸ in_used hxSL (mem_insert_of_mem hi)⟩
  have hdisj : Disjoint S e1 := by
    rw [disjoint_left]
    intro a haS hae1
    have haQ4 : a ∈ Q4 := he1Q hae1
    have hna_e0 : a ∉ e0 := (mem_sdiff.mp hae1).2
    have haNu : a ∈ nbr u F := mem_of_mem_erase haQ4
    have hax : a ≠ x := (mem_erase.mp haQ4).1
    have hnbr_sub : insert x (Q4.erase a) ⊆ nbr a L := by
      intro b hb
      rcases mem_insert.mp hb with hbx | hbQ
      · rw [hbx]
        exact mem_nbr.mpr ⟨hax.symm, insert x S, hxSL, mem_insert_of_mem haS, mem_insert_self _ _⟩
      · obtain ⟨hba, hbQ4⟩ := mem_erase.mp hbQ
        have hab_N : ({a, b} : Finset α) ∈ N := by
          by_contra hnot
          have hm : ({a, b} : Finset α) ∈ Q4.powersetCard 2 \ N := mem_sdiff.mpr
            ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨haQ4, singleton_subset_iff.mpr hbQ4⟩, card_pair hba.symm⟩, hnot⟩
          rw [he0_eq, mem_singleton] at hm
          exact hna_e0 (hm ▸ mem_insert_self _ _)
        exact mem_nbr.mpr ⟨hba, {a, b}, (mem_nonMemberSubfamily.mp hab_N).1,
          mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    have hnbr_ge4 : 4 ≤ (nbr a L).card := by
      have hnxQ : x ∉ Q4.erase a := fun hm => (mem_erase.mp (mem_of_mem_erase hm)).1 rfl
      have h1 := card_le_card hnbr_sub
      rw [card_insert_of_notMem hnxQ] at h1
      have h2 := card_erase_add_one haQ4
      omega
    have hmem_sub : insert ((insert x S).erase a) ((Q4.erase a).image fun b => ({b} : Finset α)) ⊆
        L.memberSubfamily a := by
      intro T hT
      rcases mem_insert.mp hT with rfl | hTimg
      · exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase (mem_insert_of_mem haS)], notMem_erase a _⟩
      · obtain ⟨b, hbQ, rfl⟩ := mem_image.mp hTimg
        obtain ⟨hba, hbQ4⟩ := mem_erase.mp hbQ
        have hab_N : ({a, b} : Finset α) ∈ N := by
          by_contra hnot
          have hm : ({a, b} : Finset α) ∈ Q4.powersetCard 2 \ N := mem_sdiff.mpr
            ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨haQ4, singleton_subset_iff.mpr hbQ4⟩, card_pair hba.symm⟩, hnot⟩
          rw [he0_eq, mem_singleton] at hm
          exact hna_e0 (hm ▸ mem_insert_self _ _)
        exact mem_memberSubfamily.mpr ⟨(mem_nonMemberSubfamily.mp hab_N).1, by simp [hba.symm]⟩
    have hmem_ge4 : 4 ≤ (L.memberSubfamily a).card := by
      have hnin : (insert x S).erase a ∉ (Q4.erase a).image (fun b => ({b} : Finset α)) := by
        intro hm
        obtain ⟨b, hbQ, heq⟩ := mem_image.mp hm
        have hx_in : x ∈ (insert x S).erase a := mem_erase.mpr ⟨hax.symm, mem_insert_self _ _⟩
        rw [← heq, mem_singleton] at hx_in
        exact (mem_erase.mp (mem_of_mem_erase hbQ)).1 hx_in.symm
      have h1 := card_le_card hmem_sub
      rw [card_insert_of_notMem hnin, card_image_of_injective _ singleton_injective] at h1
      have h2 := card_erase_add_one haQ4
      omega
    have hpa := card_memberSubfamily_add_card_nonMemberSubfamily a L
    have hna := near_link_degree_le_omit hac hv hl hgap haNu
    change (nbr a L).card ≤ (L.nonMemberSubfamily a).card + 1 at hna
    omega
  -- Now every element of `N` (all 5 pairs) is shattered by `L`!
  have hN_shat : N ⊆ shatteredPairs L := by
    intro E hEN
    have hEc := (mem_powersetCard.mp (hN_pairs hEN)).2
    refine mem_filter.mpr ⟨mem_shatterer.mpr ?_, hEc⟩
    by_cases hEe1 : E = e1
    · rw [hEe1]
      intro T hTe1
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · refine ⟨insert x S, hxSL, ?_⟩
        ext z; simp only [mem_inter, mem_insert, notMem_empty, iff_false]
        rintro ⟨hz1, rfl | hzS⟩
        · exact (mem_erase.mp (he1Q hz1)).1 rfl
        · exact disjoint_left.mp hdisj hzS hz1
      · by_cases hT1 : T.card = 1
        · obtain ⟨i, rfl⟩ := card_eq_one.mp hT1
          obtain ⟨B, hBN, hEq⟩ := dense_single hN_pairs hQ4 (by omega) he1N (singleton_subset_iff.mp hTe1)
          exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
        · have hTeq : T = e1 := eq_of_subset_of_card_le hTe1 (by have := card_pos.mpr hTne; omega)
          exact ⟨e1, (mem_nonMemberSubfamily.mp he1N).1, by rw [inter_self, hTeq]⟩
    · have hcomp : Q4 \ E ∈ N := by
        by_contra hnot
        have hEQ := (mem_powersetCard.mp (hN_pairs hEN)).1
        have hm : Q4 \ E ∈ Q4.powersetCard 2 \ N := mem_sdiff.mpr
          ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hEQ, hQ4, hEc]⟩, hnot⟩
        rw [he0_eq, mem_singleton] at hm
        have := congrArg (fun Z => Q4 \ Z) hm
        rw [Finset.sdiff_sdiff_eq_self hEQ] at this
        exact hEe1 this
      intro T hTE
      obtain ⟨B, hBN, hEq⟩ := dense_shatters hN_pairs hQ4 (by omega) hEN hcomp hTE
      exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have := card_le_card hN_shat
  omega

/-- Handshaking and link-degree laws for VC-2 antichains with `Large 2` and at most
three shattered pairs (arbitrary ground set). -/
theorem low_shat_handshaking [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh : (shatteredPairs C).card ≤ 3) :
    (∀ x ∈ usedPoints C, (C.memberSubfamily x).card ≤ (nbr x C).card ∧
      ((C.memberSubfamily x).card ≤ 2 → (C.memberSubfamily x).card + 1 ≤ (nbr x C).card)) ∧
    3 * C.card ≤ 2 * (shadow 2 C).card ∧
    (∀ x ∈ usedPoints C, 2 ≤ (nbr x C).card) := by
  have hdeg2 : ∀ x ∈ usedPoints C, 2 ≤ (nbr x C).card := by
    intro x hx
    obtain ⟨A, hAC, hxA⟩ := mem_used.mp hx
    have hA3 : 3 ≤ A.card := hl A hAC
    have hsub : A.erase x ⊆ nbr x C := fun y hy =>
      mem_nbr.mpr ⟨(mem_erase.mp hy).1, A, hAC, hxA, mem_of_mem_erase hy⟩
    have := card_le_card hsub
    have := card_erase_add_one hxA
    omega
  have hlink_le : ∀ x ∈ usedPoints C, (C.memberSubfamily x).card ≤ (nbr x C).card ∧
      ((C.memberSubfamily x).card ≤ 2 → (C.memberSubfamily x).card + 1 ≤ (nbr x C).card) := by
    intro x hx
    have h2 := hdeg2 x hx
    constructor
    · by_contra! hgt
      have hMx_vc : (C.memberSubfamily x).vcDim ≤ 2 := subfamily_vc (project_vc hv x) fun _ hS =>
        mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
      have hdef := vc2_ac_shat_deficit_le_on (link_ac hac x) hMx_vc (link_support C x).subset
        (by omega) hgt
      have hsub : shatteredPairs (C.memberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
        obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
        have hnxE : x ∉ E := fun hxE => by
          obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hshE).exists_superset
          exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hshE hSE
        refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
        rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnxE (h ▸ hzE))⟩,
          fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
      have := card_le_card hsub
      omega
    · intro hle2
      by_cases h1 : (C.memberSubfamily x).card ≤ 1
      · omega
      have h2eq : (C.memberSubfamily x).card = 2 := by omega
      obtain ⟨B1, hB1, B2, hB2, hne⟩ := one_lt_card.mp (by omega : 1 < (C.memberSubfamily x).card)
      have h1ge2 : 2 ≤ B1.card := link_min hl x B1 hB1
      have h2ge2 : 2 ≤ B2.card := link_min hl x B2 hB2
      have hnot_sub : ¬ B1 ⊆ B2 := fun hs => hne (link_ac hac x B1 hB1 B2 hB2 hs)
      obtain ⟨b1, hb1, hnb2⟩ := not_subset.mp hnot_sub
      have hsub : insert b1 B2 ⊆ nbr x C := by
        rw [← link_support]
        exact insert_subset_iff.mpr ⟨in_used hB1 hb1, in_used hB2⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem hnb2] at this
      omega
  have hsum_deg : ∑ x ∈ usedPoints C, (nbr x C).card = 2 * (shadow 2 C).card := by
    calc ∑ x ∈ usedPoints C, (nbr x C).card
        = ∑ x ∈ usedPoints C, ((shadow 2 C).filter fun E => x ∈ E).card := by
          refine sum_congr rfl fun x hx => ?_
          have hinj : Set.InjOn (fun i => ({x, i} : Finset α)) (nbr x C : Set α) := by
            intro i hi j _ he
            have hne := (mem_nbr.mp hi).1
            dsimp only at he
            have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
            exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
          rw [← card_image_of_injOn hinj]
          congr 1; ext E; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨hix, A, hAC, hxA, hiA⟩ := mem_nbr.mp hi
            exact ⟨mem_shadow.mpr ⟨card_pair hix.symm, A, hAC,
              insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hiA⟩⟩, mem_insert_self _ _⟩
          · rintro ⟨hE, hxE⟩
            obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
            obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
              have := card_erase_add_one hxE; omega)
            have him : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
            have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
            exact ⟨i, mem_nbr.mpr ⟨(mem_erase.mp him).1, A, hAC, hEA hxE, hEA (mem_of_mem_erase him)⟩, hEq⟩
      _ = ∑ E ∈ shadow 2 C, ((usedPoints C).filter fun x => x ∈ E).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ E ∈ shadow 2 C, 2 := by
          refine sum_congr rfl fun E hE => ?_
          obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
          rw [filter_mem_eq_inter, inter_eq_right.mpr (hEA.trans (in_used hAC)), hEc]
      _ = 2 * (shadow 2 C).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_mem : ∑ x ∈ usedPoints C, (C.memberSubfamily x).card = ∑ A ∈ C, A.card := by
    calc ∑ x ∈ usedPoints C, (C.memberSubfamily x).card
        = ∑ x ∈ usedPoints C, (C.filter fun A => x ∈ A).card := by
          refine sum_congr rfl fun x _ => ?_
          refine card_bij (fun B _ => insert x B) ?_ ?_ ?_
          · intro B hB; exact mem_filter.mpr ⟨(mem_memberSubfamily.mp hB).1, mem_insert_self _ _⟩
          · intro B1 h1 B2 h2 he
            have := congrArg (·.erase x) he
            simpa [erase_insert (mem_memberSubfamily.mp h1).2, erase_insert (mem_memberSubfamily.mp h2).2] using this
          · intro A hA
            obtain ⟨hAC, hxA⟩ := mem_filter.mp hA
            exact ⟨A.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩, insert_erase hxA⟩
      _ = ∑ A ∈ C, ((usedPoints C).filter fun x => x ∈ A).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ A ∈ C, A.card := by
          refine sum_congr rfl fun A hA => ?_
          rw [filter_mem_eq_inter, inter_eq_right.mpr (in_used hA)]
  have h3le : 3 * C.card ≤ 2 * (shadow 2 C).card := by
    calc 3 * C.card = ∑ _A ∈ C, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ A ∈ C, A.card := sum_le_sum fun A hA => hl A hA
      _ = ∑ x ∈ usedPoints C, (C.memberSubfamily x).card := hsum_mem.symm
      _ ≤ ∑ x ∈ usedPoints C, (nbr x C).card := sum_le_sum fun x hx => (hlink_le x hx).1
      _ = 2 * (shadow 2 C).card := hsum_deg
  exact ⟨hlink_le, h3le, hdeg2⟩

/-- Whenever `|shat1 C| = |C|` and `|shatteredPairs C| ≤ 3`, every coordinate `x ∈ shat1 C`
of shattered-pair degree 0 splits off a single set (`|C_x| = 1` or `|C_{-x}| = 1`). -/
private theorem low_shat_leaf [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hsh : (shatteredPairs C).card ≤ 3)
    (heq : (shat1 C).card = C.card) {x : α} (hx : x ∈ shat1 C)
    (hd0 : (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0) :
    (C.memberSubfamily x).card = 1 ∨ (C.nonMemberSubfamily x).card = 1 := by
  by_contra hboth
  push Not at hboth
  have hM_sub : shat1 (C.memberSubfamily x) ⊆ (shat1 C).erase x := by
    intro y hy
    have hsh1 := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBM, hEq⟩ := hsh1 (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_memberSubfamily.mp hBM).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBM, hEq⟩ := hsh1 hS
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hzy, hz⟩ => ⟨hzy, hz.resolve_left (fun h => hynx (hzy.symm.trans h))⟩,
      fun ⟨hzy, hz⟩ => ⟨hzy, Or.inr hz⟩⟩
  have hN_sub : shat1 (C.nonMemberSubfamily x) ⊆ (shat1 C).erase x := by
    intro y hy
    have hsh1 := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBN, hEq⟩ := hsh1 (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_nonMemberSubfamily.mp hBN).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBN, hEq⟩ := hsh1 hS
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have hdisj : Disjoint (shat1 (C.memberSubfamily x)) (shat1 (C.nonMemberSubfamily x)) := by
    rw [disjoint_left]
    intro y hyM hyN
    have hyE := hM_sub hyM
    have hne : x ≠ y := (mem_erase.mp hyE).1.symm
    have hmem : y ∈ ((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C :=
      mem_filter.mpr ⟨hyE, mem_filter.mpr ⟨mem_shatterer.mpr
        (pair_shatters_of_split hne (mem_shat1.mp hyM) (mem_shat1.mp hyN)), card_pair hne⟩⟩
    have := card_pos.mpr ⟨y, hmem⟩
    omega
  have hs1_sum : (shat1 (C.memberSubfamily x)).card + (shat1 (C.nonMemberSubfamily x)).card ≤ C.card - 1 := by
    have h1 := card_le_card (union_subset hM_sub hN_sub)
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := card_erase_add_one hx
    omega
  have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
  have hMpos : 1 ≤ (C.memberSubfamily x).card := by
    obtain ⟨B, hBC, hEq⟩ := (mem_shat1.mp hx) (Subset.rfl : ({x} : Finset α) ⊆ {x})
    have hxB : x ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
    exact card_pos.mpr ⟨B.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩⟩
  have hNpos : 1 ≤ (C.nonMemberSubfamily x).card := by
    obtain ⟨B, hBC, hEq⟩ := (mem_shat1.mp hx) (empty_subset {x})
    have hnxB : x ∉ B := fun hxB => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxB⟩)
    exact card_pos.mpr ⟨B, mem_nonMemberSubfamily.mpr ⟨hBC, hnxB⟩⟩
  have hM2 : 2 ≤ (C.memberSubfamily x).card := by omega
  have hN2 : 2 ≤ (C.nonMemberSubfamily x).card := by omega
  by_cases hMgt : (shat1 (C.memberSubfamily x)).card + 1 ≤ (C.memberSubfamily x).card
  · have hM_vc : (C.memberSubfamily x).vcDim ≤ 2 := subfamily_vc (project_vc hv x) fun _ hS =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
    have hdef := vc2_ac_shat_deficit_le _ (link_ac hac x) hM_vc rfl hM2 hMgt
    have hsub : shatteredPairs (C.memberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
      obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
      have hnxE : x ∉ E := fun hxE => by
        obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hshE).exists_superset
        exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
      refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
      obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hshE hSE
      refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
      rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnxE (h ▸ hzE))⟩,
        fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
    have := card_le_card hsub
    omega
  · have hNgt : (shat1 (C.nonMemberSubfamily x)).card + 1 ≤ (C.nonMemberSubfamily x).card := by omega
    have hdef := vc2_ac_shat_deficit_le _ (hac.subfamily (omit_sub C x))
      (subfamily_vc hv (omit_sub C x)) rfl hN2 hNgt
    have hsub : shatteredPairs (C.nonMemberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
      obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
      refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
      obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hshE hSE
      exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
    have := card_le_card hsub
    omega

/-- Helper: splitting `shadow 2 C` at `x ∈ usedPoints C` separates pairs containing `x`
from `shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)`. -/
private theorem shadow_two_split_ge {C : Finset (Finset α)} {x : α} :
    (nbr x C).card + (shadow 2 (C.memberSubfamily x)).card ≤ (shadow 2 C).card ∧
    (nbr x C).card + (shadow 2 (C.nonMemberSubfamily x)).card ≤ (shadow 2 C).card := by
  let Xpairs := (nbr x C).image fun i => ({x, i} : Finset α)
  have hX_card : Xpairs.card = (nbr x C).card := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_nbr.mp hi).1
    have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hX_sub : Xpairs ⊆ shadow 2 C := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
    obtain ⟨hix, A, hAC, hxA, hiA⟩ := mem_nbr.mp hi
    exact mem_shadow.mpr ⟨card_pair hix.symm, A, hAC,
      insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hiA⟩⟩
  have hM_sub : shadow 2 (C.memberSubfamily x) ⊆ shadow 2 C := fun E hE => by
    obtain ⟨hEc, B, hBM, hEB⟩ := mem_shadow.mp hE
    exact mem_shadow.mpr ⟨hEc, insert x B, (mem_memberSubfamily.mp hBM).1, hEB.trans (subset_insert x B)⟩
  have hN_sub : shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 C := shadow_mono (omit_sub C x)
  have hdisj_M : Disjoint Xpairs (shadow 2 (C.memberSubfamily x)) := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, B, hBM, hEB⟩ := mem_shadow.mp h2
    exact (mem_memberSubfamily.mp hBM).2 (hEB (mem_insert_self _ _))
  have hdisj_N : Disjoint Xpairs (shadow 2 (C.nonMemberSubfamily x)) := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, B, hBN, hEB⟩ := mem_shadow.mp h2
    exact (mem_nonMemberSubfamily.mp hBN).2 (hEB (mem_insert_self _ _))
  have h1 := card_le_card (union_subset hX_sub hM_sub)
  rw [card_union_of_disjoint hdisj_M, hX_card] at h1
  have h2 := card_le_card (union_subset hX_sub hN_sub)
  rw [card_union_of_disjoint hdisj_N, hX_card] at h2
  exact ⟨h1, h2⟩

/-- Helper: a VC-1 antichain `M` with `Large 1 M` and `|M| = |usedPoints M| = k ≥ 3`
has `|shadow 2 M| = k.choose 2`. -/
private theorem vc1_tight_link_shadow [Fintype α] {M : Finset (Finset α)} {k : ℕ}
    (hac : IsAC M) (hv1 : M.vcDim ≤ 1) (hl1 : Large 1 M)
    (hk : 3 ≤ k) (hMc : M.card = k) (hUc : (usedPoints M).card = k) :
    (shadow 2 M).card = k.choose 2 := by
  have hMne : M.Nonempty := card_pos.mp (by omega)
  have hgap1 : NoGap 1 M := fun S μ h => by have := card_pos.mpr h.1; have := h.2.1; omega
  have hnogap := noGap_shadow (by decide : 1 ≤ 1) hMne hac hv1 hl1 hgap1
  have hsh1 : (shadow 1 M).card = M.card := by rw [singletons]; omega
  obtain ⟨r, Q, hr, hq, hMeq⟩ := hnogap.2.mp hsh1.symm
  have hQU : Q = usedPoints M := by
    ext i; simp only [mem_used, hMeq, mem_powersetCard]
    constructor
    · intro hiQ
      obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((Q.erase i).powersetCard (r - 1)).card by
        rw [card_powersetCard, show (Q.erase i).card = r by have := card_erase_add_one hiQ; omega]
        exact Nat.choose_pos (by omega))
      obtain ⟨hRQ, hRc⟩ := mem_powersetCard.mp hR
      exact ⟨insert i R, ⟨insert_subset_iff.mpr ⟨hiQ, hRQ.trans (erase_subset _ _)⟩, by
        rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRQ h)).1 rfl), hRc]; omega⟩, mem_insert_self _ _⟩
    · rintro ⟨B, ⟨hBQ, _⟩, hiB⟩; exact hBQ hiB
  subst hQU
  have hr2 : 2 ≤ r := by omega
  have hsh_eq : shadow 2 M = (usedPoints M).powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hEc, A, hAM, hEA⟩; exact ⟨hEA.trans (in_used hAM), hEc⟩
    · rintro ⟨hEU, hEc⟩
      have hrem : r - 2 ≤ ((usedPoints M) \ E).card := by
        rw [card_sdiff_of_subset hEU, hUc, hEc]; omega
      obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq hrem
      have hdisj : Disjoint E R := disjoint_left.mpr fun i hiE hiR => (mem_sdiff.mp (hRsub hiR)).2 hiE
      refine ⟨hEc, E ∪ R, ?_, subset_union_left⟩
      rw [hMeq, mem_powersetCard]
      exact ⟨union_subset hEU (hRsub.trans sdiff_subset), by rw [card_union_of_disjoint hdisj, hEc, hRc]; omega⟩
  rw [hsh_eq, card_powersetCard, hUc]

/-- Helper: if `|shatteredPairs C| = 0` then `C.vcDim ≤ 1`. -/
private theorem vc1_of_shat_zero [Fintype α] {C : Finset (Finset α)}
    (h0 : (shatteredPairs C).card = 0) : C.vcDim ≤ 1 := by
  by_contra! hgt
  have h2 : 2 ≤ C.vcDim := by omega
  obtain ⟨E, hE, hEc⟩ := (vc_iff.not.mp (by omega : ¬ C.vcDim ≤ 1)) |> fun h => by
    push Not at h; exact h
  obtain ⟨P, hPE, hPc⟩ := exists_subset_card_eq (by omega : 2 ≤ E.card)
  have hPsh : C.Shatters P := fun S hSP => by
    obtain ⟨B, hBC, hEq⟩ := hE (hSP.trans hPE)
    refine ⟨B, hBC, ?_⟩
    ext z; simp only [mem_inter]
    constructor
    · rintro ⟨hzP, hzB⟩
      have : z ∈ E ∩ B := mem_inter.mpr ⟨hPE hzP, hzB⟩
      rwa [hEq] at this
    · intro hzS; exact ⟨hSP hzS, (mem_inter.mp (hEq.symm ▸ hzS)).2⟩
  have hm : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr hPsh, hPc⟩
  have := card_pos.mpr ⟨P, hm⟩
  omega

/-- Helper: `|shatteredPairs C| ≤ 3`, `Large 2 C`, `|C| = 5`, `|usedPoints C| ≥ 6` implies `9 ≤ |shadow 2 C|`. -/
private theorem handshaking_slack_five [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh : (shatteredPairs C).card ≤ 3) (hC5 : C.card = 5) (hU6 : 6 ≤ (usedPoints C).card) :
    9 ≤ (shadow 2 C).card := by
  obtain ⟨hlink_le, _, hdeg2⟩ := low_shat_handshaking hac hv hl hsh
  by_contra! hle8
  have hsum_deg : ∑ x ∈ usedPoints C, (nbr x C).card = 2 * (shadow 2 C).card := by
    calc ∑ x ∈ usedPoints C, (nbr x C).card
        = ∑ x ∈ usedPoints C, ((shadow 2 C).filter fun E => x ∈ E).card := by
          refine sum_congr rfl fun x _ => ?_
          have hinj : Set.InjOn (fun i => ({x, i} : Finset α)) (nbr x C : Set α) := by
            intro i hi j _ he
            have hne := (mem_nbr.mp hi).1
            dsimp only at he
            have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
            exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
          rw [← card_image_of_injOn hinj]
          congr 1; ext E; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨hix, A, hAC, hxA, hiA⟩ := mem_nbr.mp hi
            exact ⟨mem_shadow.mpr ⟨card_pair hix.symm, A, hAC,
              insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hiA⟩⟩, mem_insert_self _ _⟩
          · rintro ⟨hE, hxE⟩
            obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
            obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
              have := card_erase_add_one hxE; omega)
            have him : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
            have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
            exact ⟨i, mem_nbr.mpr ⟨(mem_erase.mp him).1, A, hAC, hEA hxE, hEA (mem_of_mem_erase him)⟩, hEq⟩
      _ = ∑ E ∈ shadow 2 C, ((usedPoints C).filter fun x => x ∈ E).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ E ∈ shadow 2 C, 2 := by
          refine sum_congr rfl fun E hE => ?_
          obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
          rw [filter_mem_eq_inter, inter_eq_right.mpr (hEA.trans (in_used hAC)), hEc]
      _ = 2 * (shadow 2 C).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_mem : 15 ≤ ∑ x ∈ usedPoints C, (C.memberSubfamily x).card := by
    have heq : ∑ x ∈ usedPoints C, (C.memberSubfamily x).card = ∑ A ∈ C, A.card := by
      calc ∑ x ∈ usedPoints C, (C.memberSubfamily x).card
          = ∑ x ∈ usedPoints C, (C.filter fun A => x ∈ A).card := by
            refine sum_congr rfl fun x _ => ?_
            refine card_bij (fun B _ => insert x B) ?_ ?_ ?_
            · intro B hB; exact mem_filter.mpr ⟨(mem_memberSubfamily.mp hB).1, mem_insert_self _ _⟩
            · intro B1 h1 B2 h2 he
              have := congrArg (·.erase x) he
              simpa [erase_insert (mem_memberSubfamily.mp h1).2, erase_insert (mem_memberSubfamily.mp h2).2] using this
            · intro A hA
              obtain ⟨hAC, hxA⟩ := mem_filter.mp hA
              exact ⟨A.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩, insert_erase hxA⟩
        _ = ∑ A ∈ C, ((usedPoints C).filter fun x => x ∈ A).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
        _ = ∑ A ∈ C, A.card := by
            refine sum_congr rfl fun A hA => ?_
            rw [filter_mem_eq_inter, inter_eq_right.mpr (in_used hA)]
    rw [heq]
    calc 15 = ∑ _A ∈ C, 3 := by rw [sum_const, hC5]; decide
      _ ≤ ∑ A ∈ C, A.card := sum_le_sum fun A hA => hl A hA
  let small := (usedPoints C).filter fun x => (C.memberSubfamily x).card ≤ 2
  let big := (usedPoints C).filter fun x => ¬ (C.memberSubfamily x).card ≤ 2
  have hpartU : small.card + big.card = (usedPoints C).card := card_filter_add_card_filter_not _
  have hdiff : small.card + ∑ x ∈ usedPoints C, (C.memberSubfamily x).card ≤
      ∑ x ∈ usedPoints C, (nbr x C).card := by
    have h1 : ∑ x ∈ small, ((C.memberSubfamily x).card + 1) ≤ ∑ x ∈ small, (nbr x C).card :=
      sum_le_sum fun x hx => (hlink_le x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
    have h2 : ∑ x ∈ big, (C.memberSubfamily x).card ≤ ∑ x ∈ big, (nbr x C).card :=
      sum_le_sum fun x hx => (hlink_le x (mem_filter.mp hx).1).1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
    have hs1 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (C.memberSubfamily x).card)
    have hs2 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (nbr x C).card)
    change ∑ x ∈ small, (C.memberSubfamily x).card + ∑ x ∈ big, (C.memberSubfamily x).card = _ at hs1
    change ∑ x ∈ small, (nbr x C).card + ∑ x ∈ big, (nbr x C).card = _ at hs2
    omega
  have hsmall_le1 : small.card ≤ 1 := by omega
  have hdeg_lb : 2 * small.card + 3 * big.card ≤ ∑ x ∈ usedPoints C, (nbr x C).card := by
    have h1 : 2 * small.card ≤ ∑ x ∈ small, (nbr x C).card := by
      calc 2 * small.card = ∑ _x ∈ small, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => hdeg2 x (mem_filter.mp hx).1
    have h2 : 3 * big.card ≤ ∑ x ∈ big, (nbr x C).card := by
      calc 3 * big.card = ∑ _x ∈ big, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => by
          have hge3 : 3 ≤ (C.memberSubfamily x).card := by have := (mem_filter.mp hx).2; omega
          exact hge3.trans (hlink_le x (mem_filter.mp hx).1).1
    have hs2 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (nbr x C).card)
    change ∑ x ∈ small, (nbr x C).card + ∑ x ∈ big, (nbr x C).card = _ at hs2
    omega
  omega

/-- Helper: `|shatteredPairs C| ≤ 3`, `Large 2 C`, `|C| = 6`, `|usedPoints C| ≥ 7` implies `10 ≤ |shadow 2 C|`. -/
private theorem handshaking_slack_six [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh : (shatteredPairs C).card ≤ 3) (hC6 : C.card = 6) (hU7 : 7 ≤ (usedPoints C).card) :
    10 ≤ (shadow 2 C).card := by
  obtain ⟨hlink_le, _, hdeg2⟩ := low_shat_handshaking hac hv hl hsh
  by_contra! hle9
  have hsum_deg : ∑ x ∈ usedPoints C, (nbr x C).card = 2 * (shadow 2 C).card := by
    calc ∑ x ∈ usedPoints C, (nbr x C).card
        = ∑ x ∈ usedPoints C, ((shadow 2 C).filter fun E => x ∈ E).card := by
          refine sum_congr rfl fun x _ => ?_
          have hinj : Set.InjOn (fun i => ({x, i} : Finset α)) (nbr x C : Set α) := by
            intro i hi j _ he
            have hne := (mem_nbr.mp hi).1
            dsimp only at he
            have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
            exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
          rw [← card_image_of_injOn hinj]
          congr 1; ext E; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨hix, A, hAC, hxA, hiA⟩ := mem_nbr.mp hi
            exact ⟨mem_shadow.mpr ⟨card_pair hix.symm, A, hAC,
              insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hiA⟩⟩, mem_insert_self _ _⟩
          · rintro ⟨hE, hxE⟩
            obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
            obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
              have := card_erase_add_one hxE; omega)
            have him : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
            have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
            exact ⟨i, mem_nbr.mpr ⟨(mem_erase.mp him).1, A, hAC, hEA hxE, hEA (mem_of_mem_erase him)⟩, hEq⟩
      _ = ∑ E ∈ shadow 2 C, ((usedPoints C).filter fun x => x ∈ E).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ E ∈ shadow 2 C, 2 := by
          refine sum_congr rfl fun E hE => ?_
          obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
          rw [filter_mem_eq_inter, inter_eq_right.mpr (hEA.trans (in_used hAC)), hEc]
      _ = 2 * (shadow 2 C).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_mem : 18 ≤ ∑ x ∈ usedPoints C, (C.memberSubfamily x).card := by
    have heq : ∑ x ∈ usedPoints C, (C.memberSubfamily x).card = ∑ A ∈ C, A.card := by
      calc ∑ x ∈ usedPoints C, (C.memberSubfamily x).card
          = ∑ x ∈ usedPoints C, (C.filter fun A => x ∈ A).card := by
            refine sum_congr rfl fun x _ => ?_
            refine card_bij (fun B _ => insert x B) ?_ ?_ ?_
            · intro B hB; exact mem_filter.mpr ⟨(mem_memberSubfamily.mp hB).1, mem_insert_self _ _⟩
            · intro B1 h1 B2 h2 he
              have := congrArg (·.erase x) he
              simpa [erase_insert (mem_memberSubfamily.mp h1).2, erase_insert (mem_memberSubfamily.mp h2).2] using this
            · intro A hA
              obtain ⟨hAC, hxA⟩ := mem_filter.mp hA
              exact ⟨A.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩, insert_erase hxA⟩
        _ = ∑ A ∈ C, ((usedPoints C).filter fun x => x ∈ A).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
        _ = ∑ A ∈ C, A.card := by
            refine sum_congr rfl fun A hA => ?_
            rw [filter_mem_eq_inter, inter_eq_right.mpr (in_used hA)]
    rw [heq]
    calc 18 = ∑ _A ∈ C, 3 := by rw [sum_const, hC6]; decide
      _ ≤ ∑ A ∈ C, A.card := sum_le_sum fun A hA => hl A hA
  let small := (usedPoints C).filter fun x => (C.memberSubfamily x).card ≤ 2
  let big := (usedPoints C).filter fun x => ¬ (C.memberSubfamily x).card ≤ 2
  have hpartU : small.card + big.card = (usedPoints C).card := card_filter_add_card_filter_not _
  have hdiff : small.card + ∑ x ∈ usedPoints C, (C.memberSubfamily x).card ≤
      ∑ x ∈ usedPoints C, (nbr x C).card := by
    have h1 : ∑ x ∈ small, ((C.memberSubfamily x).card + 1) ≤ ∑ x ∈ small, (nbr x C).card :=
      sum_le_sum fun x hx => (hlink_le x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
    have h2 : ∑ x ∈ big, (C.memberSubfamily x).card ≤ ∑ x ∈ big, (nbr x C).card :=
      sum_le_sum fun x hx => (hlink_le x (mem_filter.mp hx).1).1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
    have hs1 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (C.memberSubfamily x).card)
    have hs2 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (nbr x C).card)
    change ∑ x ∈ small, (C.memberSubfamily x).card + ∑ x ∈ big, (C.memberSubfamily x).card = _ at hs1
    change ∑ x ∈ small, (nbr x C).card + ∑ x ∈ big, (nbr x C).card = _ at hs2
    omega
  have hsmall_le0 : small.card = 0 := by omega
  have hdeg_lb : 3 * big.card ≤ ∑ x ∈ usedPoints C, (nbr x C).card := by
    have h2 : 3 * big.card ≤ ∑ x ∈ big, (nbr x C).card := by
      calc 3 * big.card = ∑ _x ∈ big, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => by
          have hge3 : 3 ≤ (C.memberSubfamily x).card := by have := (mem_filter.mp hx).2; omega
          exact hge3.trans (hlink_le x (mem_filter.mp hx).1).1
    have hs2 := sum_filter_add_sum_filter_not (usedPoints C) (fun x => (C.memberSubfamily x).card ≤ 2)
      (fun x => (nbr x C).card)
    change ∑ x ∈ small, (nbr x C).card + ∑ x ∈ big, (nbr x C).card = _ at hs2
    omega
  omega

/-- Shadow lower bounds for small low-shattering VC-2 antichains with `Large 2`. -/
private theorem low_shat_shadow_five_zero [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC5 : C.card = 5) (h0 : (shatteredPairs C).card = 0) :
    9 ≤ (shadow 2 C).card := by
  by_cases hU6 : 6 ≤ (usedPoints C).card
  · exact handshaking_slack_five hac hv hl (by omega) hC5 hU6
  have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero h0
  have hs1_ge5 : 5 ≤ (shat1 C).card := by
    by_contra! hlt
    have hdef := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega)
    omega
  have hs1_leU : (shat1 C).card ≤ (usedPoints C).card := card_le_card (shat1_subset_used C)
  have hU5 : (usedPoints C).card = 5 := by omega
  have hs1_eq : (shat1 C).card = 5 := by omega
  have hUeq : shat1 C = usedPoints C := eq_of_subset_of_card_le (shat1_subset_used C) (by omega)
  have hall_leaf : ∀ x ∈ usedPoints C, (C.memberSubfamily x).card = 1 ∨ (C.memberSubfamily x).card = 4 := by
    intro x hx
    have hx1 : x ∈ shat1 C := hUeq.symm ▸ hx
    have hd0 : (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := card_pos.mpr ⟨_, (mem_filter.mp hi).2⟩; omega)
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases low_shat_leaf hac hv (by omega) (by omega) hx1 hd0 with h1 | h4
    · exact Or.inl h1
    · exact Or.inr (by omega)
  have hex4 : ∃ x ∈ usedPoints C, (C.memberSubfamily x).card = 4 := by
    by_contra! hno
    have hsum : ∑ x ∈ usedPoints C, (C.memberSubfamily x).card ≤ 5 := by
      calc ∑ x ∈ usedPoints C, (C.memberSubfamily x).card
          ≤ ∑ _x ∈ usedPoints C, 1 := sum_le_sum fun x hx => by
            rcases hall_leaf x hx with h1 | h4; exact h1.le; exact (hno x hx h4).elim
        _ = 5 := by rw [sum_const, hU5]; decide
    have hsum_ge15 : 15 ≤ ∑ x ∈ usedPoints C, (C.memberSubfamily x).card := by
      have heq : ∑ x ∈ usedPoints C, (C.memberSubfamily x).card = ∑ A ∈ C, A.card := by
        calc ∑ x ∈ usedPoints C, (C.memberSubfamily x).card
            = ∑ x ∈ usedPoints C, (C.filter fun A => x ∈ A).card := by
              refine sum_congr rfl fun x _ => ?_
              refine card_bij (fun B _ => insert x B) ?_ ?_ ?_
              · intro B hB; exact mem_filter.mpr ⟨(mem_memberSubfamily.mp hB).1, mem_insert_self _ _⟩
              · intro B1 h1 B2 h2 he
                have := congrArg (·.erase x) he
                simpa [erase_insert (mem_memberSubfamily.mp h1).2, erase_insert (mem_memberSubfamily.mp h2).2] using this
              · intro A hA
                obtain ⟨hAC, hxA⟩ := mem_filter.mp hA
                exact ⟨A.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩, insert_erase hxA⟩
          _ = ∑ A ∈ C, ((usedPoints C).filter fun x => x ∈ A).card :=
              sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
          _ = ∑ A ∈ C, A.card := by
              refine sum_congr rfl fun A hA => ?_
              rw [filter_mem_eq_inter, inter_eq_right.mpr (in_used hA)]
      rw [heq]
      calc 15 = ∑ _A ∈ C, 3 := by rw [sum_const, hC5]; decide
        _ ≤ ∑ A ∈ C, A.card := sum_le_sum fun A hA => hl A hA
    omega
  obtain ⟨x, hxU, hMx4⟩ := hex4
  have hMx_vc1 : (C.memberSubfamily x).vcDim ≤ 1 := subfamily_vc (project_vc hv1 x) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
  have hnbr_le4 : (nbr x C).card ≤ 4 := by
    have hsub : nbr x C ⊆ (usedPoints C).erase x := fun y hy => by
      obtain ⟨hyx, A, hAC, _, hyA⟩ := mem_nbr.mp hy
      exact mem_erase.mpr ⟨hyx, in_used hAC hyA⟩
    have := card_le_card hsub
    have := card_erase_add_one hxU
    omega
  have hnbr_ge4 : 4 ≤ (nbr x C).card := by
    have := (low_shat_handshaking hac hv hl (by omega)).1 x hxU
    omega
  have hUc4 : (usedPoints (C.memberSubfamily x)).card = 4 := by rw [link_support]; omega
  have hshM := vc1_tight_link_shadow (link_ac hac x) hMx_vc1 (link_min hl x) (by decide) hMx4 hUc4
  have hsp := (shadow_two_split_ge (C := C) (x := x)).1
  have hch4 : Nat.choose 4 2 = 6 := by decide
  omega

private theorem low_shat_shadow_six_le_one [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC6 : C.card = 6) (hsh1 : (shatteredPairs C).card ≤ 1) :
    10 ≤ (shadow 2 C).card ∧ ((shatteredPairs C).card = 0 → 11 ≤ (shadow 2 C).card) := by
  have h10 : 10 ≤ (shadow 2 C).card := by
    by_cases hU7 : 7 ≤ (usedPoints C).card
    · exact handshaking_slack_six hac hv hl (by omega) hC6 hU7
    have hs1_ge6 : 6 ≤ (shat1 C).card := by
      by_contra! hlt
      have hdef := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega)
      omega
    have hs1_leU : (shat1 C).card ≤ (usedPoints C).card := card_le_card (shat1_subset_used C)
    have hs1_eq6 : (shat1 C).card = 6 := by omega
    have hex0 : ∃ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hpos
      have hge6 : 6 ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card := by
        calc 6 = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, hs1_eq6]; decide
          _ ≤ _ := sum_le_sum fun x hx => Nat.pos_of_ne_zero (hpos x hx)
      have hsum : ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card =
          2 * (shatteredPairs C).card := by
        have hsub : usedPoints C ⊆ usedPoints C := Subset.rfl
        have hUeq : shat1 C = usedPoints C := eq_of_subset_of_card_le (shat1_subset_used C) (by omega)
        rw [hUeq]; exact sum_deg_shat hsub
      omega
    obtain ⟨x, hx1, hd0⟩ := hex0
    have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases low_shat_leaf hac hv (by omega) (by omega) hx1 hd0 with hM1 | hN1
    · have hN5 : (C.nonMemberSubfamily x).card = 5 := by omega
      have hshN : (shatteredPairs (C.nonMemberSubfamily x)).card ≤ 1 := by
        have hsub : shatteredPairs (C.nonMemberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
          obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
          refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
          obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hshE hSE
          exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
        exact (card_le_card hsub).trans hsh1
      have h3N := (low_shat_handshaking (hac.subfamily (omit_sub C x))
        (subfamily_vc hv (omit_sub C x)) (hl.subfamily (omit_sub C x)) (by omega)).2.1
      have hdx2 := (low_shat_handshaking hac hv hl (by omega)).2.2 x hxU
      have hsp := (shadow_two_split_ge (C := C) (x := x)).2
      omega
    · have hM5 : (C.memberSubfamily x).card = 5 := by omega
      have hdx5 := ((low_shat_handshaking hac hv hl (by omega)).1 x hxU).1
      have hM_vc : (C.memberSubfamily x).vcDim ≤ 2 := subfamily_vc (project_vc hv x) fun _ hS =>
        mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
      have hshM := shadow_two_ge_card_of_large_one (link_ac hac x) hM_vc (link_min hl x)
      have hsp := (shadow_two_split_ge (C := C) (x := x)).1
      omega
  refine ⟨h10, fun h0 => ?_⟩
  have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero h0
  obtain ⟨x, hx1, hM1 | hN1⟩ := vc1_exists_leaf hv1 (by omega)
  · have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
    have hN5 : (C.nonMemberSubfamily x).card = 5 := by omega
    have hN0 : (shatteredPairs (C.nonMemberSubfamily x)).card = 0 := by
      have hsub : shatteredPairs (C.nonMemberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
        obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
        refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
        obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hshE hSE
        exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
      have := card_le_card hsub; omega
    have hshN := low_shat_shadow_five_zero (hac.subfamily (omit_sub C x))
      (subfamily_vc hv (omit_sub C x)) (hl.subfamily (omit_sub C x)) hN5 hN0
    have hdx2 := (low_shat_handshaking hac hv hl (by omega)).2.2 x hxU
    have hsp := (shadow_two_split_ge (C := C) (x := x)).2
    omega
  · have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
    have hM5 : (C.memberSubfamily x).card = 5 := by omega
    have hdx5 := ((low_shat_handshaking hac hv hl (by omega)).1 x hxU).1
    have hM_vc1 : (C.memberSubfamily x).vcDim ≤ 1 := subfamily_vc (project_vc hv1 x) fun _ hS =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
    have hM_vc2 : (C.memberSubfamily x).vcDim ≤ 2 := hM_vc1.trans (by decide)
    have hsp := (shadow_two_split_ge (C := C) (x := x)).1
    by_cases hdx6 : 6 ≤ (nbr x C).card
    · have hshM := shadow_two_ge_card_of_large_one (link_ac hac x) hM_vc2 (link_min hl x)
      omega
    · have hUc5 : (usedPoints (C.memberSubfamily x)).card = 5 := by rw [link_support]; omega
      have hshM := vc1_tight_link_shadow (link_ac hac x) hM_vc1 (link_min hl x) (by decide) hM5 hUc5
      have hch5 : Nat.choose 5 2 = 10 := by decide
      omega

private theorem low_shat_shadow_seven [Fintype α] {C : Finset (Finset α)} {W : Finset α}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsW : usedPoints C ⊆ W) (hW7 : W.card = 7) (hC7 : C.card = 7) :
    ((shatteredPairs C).card ≤ 2 → 11 ≤ (shadow 2 C).card) ∧
    ((shatteredPairs C).card ≤ 1 → 12 ≤ (shadow 2 C).card) ∧
    ((shatteredPairs C).card = 0 → 13 ≤ (shadow 2 C).card) := by
  refine ⟨fun h2 => ?_, fun h1 => ?_, fun h0 => ?_⟩
  · have h3 := (low_shat_handshaking hac hv hl (by omega)).2.1
    omega
  · have hs1_ge7 : 7 ≤ (shat1 C).card := by
      by_contra! hlt
      have hdef := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega)
      omega
    have hs1_leW : (shat1 C).card ≤ 7 := hW7 ▸ card_le_card ((shat1_subset_used C).trans hsW)
    have hs1_eq7 : (shat1 C).card = 7 := by omega
    have hUeq : shat1 C = usedPoints C := eq_of_subset_of_card_le (shat1_subset_used C)
      (by have := card_le_card hsW; omega)
    have hex0 : ∃ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hpos
      have hge7 : 7 ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card := by
        calc 7 = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, hs1_eq7]; decide
          _ ≤ _ := sum_le_sum fun x hx => Nat.pos_of_ne_zero (hpos x hx)
      have hsum : ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card =
          2 * (shatteredPairs C).card := by
        rw [hUeq]; exact sum_deg_shat Subset.rfl
      omega
    obtain ⟨x, hx1, hd0⟩ := hex0
    have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases low_shat_leaf hac hv (by omega) (by omega) hx1 hd0 with hM1 | hN1
    · have hN6 : (C.nonMemberSubfamily x).card = 6 := by omega
      have hshN : (shatteredPairs (C.nonMemberSubfamily x)).card ≤ 1 := by
        have hsub : shatteredPairs (C.nonMemberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
          obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
          refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
          obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hshE hSE
          exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
        exact (card_le_card hsub).trans h1
      have h10 := (low_shat_shadow_six_le_one (hac.subfamily (omit_sub C x))
        (subfamily_vc hv (omit_sub C x)) (hl.subfamily (omit_sub C x)) hN6 hshN).1
      have hdx2 := (low_shat_handshaking hac hv hl (by omega)).2.2 x hxU
      have hsp := (shadow_two_split_ge (C := C) (x := x)).2
      omega
    · have hM6 : (C.memberSubfamily x).card = 6 := by omega
      have hdx6 := ((low_shat_handshaking hac hv hl (by omega)).1 x hxU).1
      have hM_vc : (C.memberSubfamily x).vcDim ≤ 2 := subfamily_vc (project_vc hv x) fun _ hS =>
        mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
      have hshM := shadow_two_ge_card_of_large_one (link_ac hac x) hM_vc (link_min hl x)
      have hsp := (shadow_two_split_ge (C := C) (x := x)).1
      omega
  · have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero h0
    obtain ⟨x, hx1, hM1 | hN1⟩ := vc1_exists_leaf hv1 (by omega)
    · have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
      have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
      have hN6 : (C.nonMemberSubfamily x).card = 6 := by omega
      have hN0 : (shatteredPairs (C.nonMemberSubfamily x)).card = 0 := by
        have hsub : shatteredPairs (C.nonMemberSubfamily x) ⊆ shatteredPairs C := fun E hE => by
          obtain ⟨hshE, hEc⟩ := mem_filter.mp hE
          refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
          obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hshE hSE
          exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
        have := card_le_card hsub; omega
      have h11 := (low_shat_shadow_six_le_one (hac.subfamily (omit_sub C x))
        (subfamily_vc hv (omit_sub C x)) (hl.subfamily (omit_sub C x)) hN6 (by omega)).2 hN0
      have hdx2 := (low_shat_handshaking hac hv hl (by omega)).2.2 x hxU
      have hsp := (shadow_two_split_ge (C := C) (x := x)).2
      omega
    · have hxU : x ∈ usedPoints C := shat1_subset_used C hx1
      have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x C
      have hM6 : (C.memberSubfamily x).card = 6 := by omega
      have hdx6 := ((low_shat_handshaking hac hv hl (by omega)).1 x hxU).1
      have hdx_le6 : (nbr x C).card ≤ 6 := by
        have hsub : nbr x C ⊆ W.erase x := fun y hy => by
          obtain ⟨hyx, A, hAC, _, hyA⟩ := mem_nbr.mp hy
          exact mem_erase.mpr ⟨hyx, hsW (in_used hAC hyA)⟩
        have := card_le_card hsub
        have := card_erase_add_one (hsW hxU)
        omega
      have hM_vc1 : (C.memberSubfamily x).vcDim ≤ 1 := subfamily_vc (project_vc hv1 x) fun _ hS =>
        mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
      have hUc6 : (usedPoints (C.memberSubfamily x)).card = 6 := by rw [link_support]; omega
      have hshM := vc1_tight_link_shadow (link_ac hac x) hM_vc1 (link_min hl x) (by decide) hM6 hUc6
      have hch6 : Nat.choose 6 2 = 15 := by decide
      have hsp := (shadow_two_split_ge (C := C) (x := x)).1
      omega

/-- Gap-one pair shadow completeness on at most nine used points:
every VC-2 antichain `F` with `Large 2 F`, `|shadow 2 F| ≤ |F| + 1`, and
`|(usedPoints F)| ≤ 9` has complete pair shadow on `usedPoints F`. -/
theorem nine_complete [Fintype α] {F : Finset (Finset α)}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 9) :
    ∀ u ∈ usedPoints F, ∀ v ∈ usedPoints F, u ≠ v → v ∈ nbr u F := by
  by_cases h8 : (usedPoints F).card ≤ 8
  · exact eight_complete hac hv hl hgap h8
  have hQ9 : (usedPoints F).card = 9 := by omega
  intro u hu v hv' hne
  by_contra hn
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hnon_del : ∀ (a b : α), a ∈ usedPoints F → b ∈ usedPoints F → a ≠ b → b ∉ nbr a F →
      (nbr a F).card + 1 ≤ (F.memberSubfamily a).card := by
    intro a b ha hb hab hnab
    by_contra! hdel
    have hdel' : (F.memberSubfamily a).card ≤ (nbr a F).card := Nat.lt_succ_iff.mp hdel
    have hGne : (F.nonMemberSubfamily a).Nonempty := by
      obtain ⟨S, hSF, hbS⟩ := mem_used.mp hb
      exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hSF, fun haS =>
        hnab (mem_nbr.mpr ⟨hab.symm, S, hSF, haS, hbS⟩)⟩⟩
    have hGgap : (shadow 2 (F.nonMemberSubfamily a)).card ≤ (F.nonMemberSubfamily a).card + 1 :=
      near_delete hgap hdel'
    have hGu8 : (usedPoints (F.nonMemberSubfamily a)).card ≤ 8 := by
      have h1 := card_le_card (omit_used F a)
      have h2 := card_erase_add_one ha
      omega
    have hcls := eight_gap_one_classify hGne (hac.subfamily (omit_sub F a))
      (subfamily_vc hv (omit_sub F a)) (hl.subfamily (omit_sub F a)) hGgap hGu8
    have hcls' : Layer 2 (F.nonMemberSubfamily a) ∨
        ∃ (r : ℕ) (Q X : Finset α), 3 ≤ r ∧ Q.card = r + 2 ∧ X ∈ Q.powersetCard r ∧
          F.nonMemberSubfamily a = Q.powersetCard r \ {X} :=
      hcls.imp id fun ⟨r, X, hr, hq, hX, he⟩ => ⟨r, usedPoints (F.nonMemberSubfamily a), X, hr, hq, hX, he⟩
    have hge := nondeletable_of_layer_minus_one_classify hac hv hl hgap ha hcls'
    omega
  have hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card := hnon_del u v hu hv' hne hn
  have hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card := hnon_del v u hv' hu hne.symm hn'
  have hdu4 : 4 ≤ (nbr u F).card := by
    by_contra! h3
    have hsm := small_link (link_ac hac u) (link_min hl u) (by rw [link_support]; omega)
    rw [link_support] at hsm
    omega
  have hdv4 : 4 ≤ (nbr v F).card := by
    by_contra! h3
    have hsm := small_link (link_ac hac v) (link_min hl v) (by rw [link_support]; omega)
    rw [link_support] at hsm
    omega
  obtain ⟨hdv5, hdu5, hAu2_imp⟩ := nonedge_endpoint_degree_le_sub_four hac hv hl hgap hu hv' hne hn hAu hBv
  obtain ⟨_, _, hBv2_imp⟩ := nonedge_endpoint_degree_le_sub_four hac hv hl hgap hv' hu hne.symm hn' hBv hAu
  set W := ((usedPoints F).erase u).erase v
  have hW_card : W.card = 7 := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    change W.card + 1 = ((usedPoints F).erase u).card at h2
    omega
  set A := F.memberSubfamily u
  set B := F.memberSubfamily v
  set C := (F.nonMemberSubfamily u).nonMemberSubfamily v
  have hC_ac : IsAC C := (hac.subfamily (omit_sub F u)).subfamily (omit_sub _ v)
  have hC_vc : C.vcDim ≤ 2 := subfamily_vc (subfamily_vc hv (omit_sub F u)) (omit_sub _ v)
  have hC_l2 : Large 2 C := (hl.subfamily (omit_sub F u)).subfamily (omit_sub _ v)
  have hC_W : usedPoints C ⊆ W := (omit_used _ v).trans (erase_subset_erase v (omit_used F u))
  have hC_cut : C ⊆ cut u v F := fun S hS => by
    obtain ⟨hGu, hnv⟩ := mem_nonMemberSubfamily.mp hS
    obtain ⟨hSF, hnu⟩ := mem_nonMemberSubfamily.mp hGu
    exact mem_project.mpr ⟨hnv, Or.inl (mem_project.mpr ⟨hnu, Or.inl hSF⟩)⟩
  have hF_part : A.card + B.card + C.card = F.card := by
    have hG_part : (F.nonMemberSubfamily u).memberSubfamily v = B := by
      ext S; simp only [B, mem_memberSubfamily, mem_nonMemberSubfamily]
      constructor
      · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
      · rintro ⟨hSF, hnv⟩
        refine ⟨⟨hSF, fun hu => ?_⟩, hnv⟩
        rcases mem_insert.mp hu with rfl | huS
        · exact hne rfl
        · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS, mem_insert_self _ _⟩)
    have h1 := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily v (F.nonMemberSubfamily u)
    rw [hG_part] at h2
    change A.card + (F.nonMemberSubfamily u).card = F.card at h1
    change B.card + C.card = (F.nonMemberSubfamily u).card at h2
    omega
  have hshC_le : (shadow 2 C).card + (nbr u F).card + (nbr v F).card ≤ A.card + B.card + C.card + 1 := by
    have hcnt := nonedge_pair_count hne hn
    have hmono := card_le_card (shadow_mono (d := 2) hC_cut)
    omega
  obtain ⟨hC_def5, _, hC_or⟩ := nonedge_rest_deficit_ge_five hac hv hl hgap hu hv' hne hn hAu hBv
  have hC_le7 : C.card ≤ 7 := by
    have hs1_le7 : (shat1 C).card ≤ 7 := hW_card ▸ card_le_card ((shat1_subset_used C).trans hC_W)
    rcases hC_or with hle | h8
    · change C.card ≤ (shat1 C).card at hle; omega
    · change 8 ≤ (shat1 C).card at h8; omega
  have htri := nonedge_triple_disjoint_deficit hv hgap hne hn
  change (nbr u F).card + (nbr v F).card + (shatteredPairs A).card + (shatteredPairs B).card +
    (shatteredPairs C).card ≤ A.card + B.card + C.card + 1 at htri
  -- Helper for any endpoint of degree 4: `|L| ∈ {5, 6}` and `2*|L| ≤ |shat L| + 6`.
  have hdeg4_props : ∀ (w : α), (nbr w F).card = 4 → (nbr w F).card + 1 ≤ (F.memberSubfamily w).card →
      (F.memberSubfamily w).card ≤ 6 ∧
      (5 = (F.memberSubfamily w).card → 4 ≤ (shatteredPairs (F.memberSubfamily w)).card) ∧
      (6 = (F.memberSubfamily w).card → 6 ≤ (shatteredPairs (F.memberSubfamily w)).card) := by
    intro w hdw4 hLw5
    have hsp := ac_sperner (link_ac hac w)
    rw [link_support, hdw4] at hsp
    have hch4 : Nat.choose 4 (4 / 2) = 6 := by decide
    have hLw6 : (F.memberSubfamily w).card ≤ 6 := by omega
    have hLw_vc : (F.memberSubfamily w).vcDim ≤ 2 := subfamily_vc (project_vc hv w) fun _ hS =>
      mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩
    refine ⟨hLw6, fun h5 => ?_, fun h6 => ?_⟩
    · have h3 := vc2_ac_shat_deficit_le_on (link_ac hac w) hLw_vc (link_support F w).subset (by omega) hLw5
      omega
    · have h4 := vc2_ac_shat_deficit_le_four_on (link_ac hac w) hLw_vc (link_support F w).subset (by omega) (by omega)
      omega
  -- Helper ruling out `(5, 4)` (used for both `(u, v)` and `(v, u)`).
  have hkill54 : ∀ (x y : α), x ∈ usedPoints F → y ∈ usedPoints F → x ≠ y → y ∉ nbr x F →
      (nbr x F).card = 5 → (nbr y F).card = 4 →
      (nbr x F).card + 1 ≤ (F.memberSubfamily x).card →
      (nbr y F).card + 1 ≤ (F.memberSubfamily y).card → False := by
    intro x y hx hy hxy hny hdx5 hdy4 hAx hBy
    have hAx_def := five_near_shat_deficit_le_one hac hv hl hgap hdx5 (by omega)
    have hAx_le7 : (F.memberSubfamily x).card ≤ 7 := by
      by_contra! hge8
      have hsh0 := (five_shattered_sharp (link_ac hac x) (link_support F x).subset hdx5).2.2 hge8
      rcases nonedge_shattered_deficit hac hv hl hgap hxy hny with hdel | ⟨_, hbud⟩
      · omega
      · have hWxy : (((usedPoints F).erase x).erase y).card = 7 := by
          have h1 := card_erase_add_one hx
          have h2 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hy⟩)
          omega
        omega
    have hBy5 : (F.memberSubfamily y).card = 5 := by
      have hBy2 := (nonedge_endpoint_degree_le_sub_four hac hv hl hgap hy hx hxy.symm
        (fun h => hny (nbr_symm.mp h)) hBy hAx).2.2
      omega
    have hBy_sh : 4 ≤ (shatteredPairs (F.memberSubfamily y)).card :=
      (hdeg4_props y hdy4 hBy).2.1 hBy5.symm
    let Cxy := (F.nonMemberSubfamily x).nonMemberSubfamily y
    have htri_xy := nonedge_triple_disjoint_deficit hv hgap hxy hny
    change (nbr x F).card + (nbr y F).card + (shatteredPairs (F.memberSubfamily x)).card +
      (shatteredPairs (F.memberSubfamily y)).card + (shatteredPairs Cxy).card ≤
      (F.memberSubfamily x).card + (F.memberSubfamily y).card + Cxy.card + 1 at htri_xy
    have hCxy_def6 : (shatteredPairs Cxy).card + 6 ≤ Cxy.card := by omega
    have hCxy_W : usedPoints Cxy ⊆ ((usedPoints F).erase x).erase y :=
      (omit_used _ y).trans (erase_subset_erase y (omit_used F x))
    have hWxy : (((usedPoints F).erase x).erase y).card = 7 := by
      have h1 := card_erase_add_one hx
      have h2 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hy⟩)
      omega
    have hCxy_le7 : Cxy.card ≤ 7 := by
      have hor := (nonedge_rest_deficit_ge_five hac hv hl hgap hx hy hxy hny hAx hBy).2.2
      have hs1_le7 : (shat1 Cxy).card ≤ 7 := hWxy ▸ card_le_card ((shat1_subset_used Cxy).trans hCxy_W)
      rcases hor with hle | h8
      · change Cxy.card ≤ (shat1 Cxy).card at hle; omega
      · change 8 ≤ (shat1 Cxy).card at h8; omega
    have hCxy_cut : Cxy ⊆ cut x y F := fun S hS => by
      obtain ⟨hGx, hny'⟩ := mem_nonMemberSubfamily.mp hS
      obtain ⟨hSF, hnx'⟩ := mem_nonMemberSubfamily.mp hGx
      exact mem_project.mpr ⟨hny', Or.inl (mem_project.mpr ⟨hnx', Or.inl hSF⟩)⟩
    have hFxy_part : (F.memberSubfamily x).card + (F.memberSubfamily y).card + Cxy.card = F.card := by
      have hGp : (F.nonMemberSubfamily x).memberSubfamily y = F.memberSubfamily y := by
        ext S; simp only [mem_memberSubfamily, mem_nonMemberSubfamily]
        constructor
        · rintro ⟨⟨hSF, _⟩, hny'⟩; exact ⟨hSF, hny'⟩
        · rintro ⟨hSF, hny'⟩
          refine ⟨⟨hSF, fun hx' => ?_⟩, hny'⟩
          rcases mem_insert.mp hx' with rfl | hxS
          · exact hxy rfl
          · exact hny (mem_nbr.mpr ⟨hxy.symm, insert y S, hSF, mem_insert_of_mem hxS, mem_insert_self _ _⟩)
      have h1 := card_memberSubfamily_add_card_nonMemberSubfamily x F
      have h2 := card_memberSubfamily_add_card_nonMemberSubfamily y (F.nonMemberSubfamily x)
      rw [hGp] at h2
      change (F.memberSubfamily y).card + Cxy.card = (F.nonMemberSubfamily x).card at h2
      omega
    have hshCxy_le : (shadow 2 Cxy).card + 9 ≤ (F.memberSubfamily x).card + 5 + Cxy.card + 1 := by
      have hcnt := nonedge_pair_count hxy hny
      have hmono := card_le_card (shadow_mono (d := 2) hCxy_cut)
      omega
    have hCxy_ac : IsAC Cxy := (hac.subfamily (omit_sub F x)).subfamily (omit_sub _ y)
    have hCxy_vc : Cxy.vcDim ≤ 2 := subfamily_vc (subfamily_vc hv (omit_sub F x)) (omit_sub _ y)
    have hCxy_l2 : Large 2 Cxy := (hl.subfamily (omit_sub F x)).subfamily (omit_sub _ y)
    by_cases hC6 : Cxy.card = 6
    · have h0 : (shatteredPairs Cxy).card = 0 := by omega
      have h11 := (low_shat_shadow_six_le_one hCxy_ac hCxy_vc hCxy_l2 hC6 (by omega)).2 h0
      omega
    · have hC7 : Cxy.card = 7 := by omega
      have h12 := (low_shat_shadow_seven hCxy_ac hCxy_vc hCxy_l2 hCxy_W hWxy hC7).2.1 (by omega)
      omega
  -- Now dispatch the 4 degree pairs in `{4, 5} × {4, 5}`:
  by_cases hdu_eq5 : (nbr u F).card = 5
  · by_cases hdv_eq5 : (nbr v F).card = 5
    · -- `(5, 5)`: killed immediately by `five_near_shat_deficit_le_one` + `nonedge_shattered_deficit`!
      have hAu6 : 6 ≤ (F.memberSubfamily u).card := by change 6 ≤ A.card; omega
      have hdef := five_near_shat_deficit_le_one hac hv hl hgap hdu_eq5 hAu6
      change A.card ≤ (shatteredPairs A).card + 1 at hdef
      rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hbud⟩
      · change B.card ≤ (nbr v F).card at hdel; omega
      · change (shatteredPairs A).card + (nbr u F).card + (nbr v F).card ≤ A.card + W.card + 1 at hbud
        omega
    · exact hkill54 u v hu hv' hne hn hdu_eq5 (by omega) hAu hBv
  · by_cases hdv_eq5 : (nbr v F).card = 5
    · exact hkill54 v u hv' hu hne.symm hn' hdv_eq5 (by omega) hBv hAu
    · -- `(4, 4)`:
      have hdu4_eq : (nbr u F).card = 4 := by omega
      have hdv4_eq : (nbr v F).card = 4 := by omega
      obtain ⟨hA_le6, hA5_sh, hA6_sh⟩ := hdeg4_props u hdu4_eq hAu
      obtain ⟨hB_le6, hB5_sh, hB6_sh⟩ := hdeg4_props v hdv4_eq hBv
      have hA_ge5 : 5 ≤ A.card := by omega
      have hB_ge5 : 5 ≤ B.card := by omega
      have hA_le6' : A.card ≤ 6 := hA_le6
      have hB_le6' : B.card ≤ 6 := hB_le6
      have hC_ge5 : 5 ≤ C.card := by change (shatteredPairs C).card + 5 ≤ C.card at hC_def5; omega
      by_cases hA5 : A.card = 5
      · have hAsh : 4 ≤ (shatteredPairs A).card := hA5_sh hA5.symm
        by_cases hB5 : B.card = 5
        · have hBsh : 4 ≤ (shatteredPairs B).card := hB5_sh hB5.symm
          by_cases hC5 : C.card = 5
          · have h9 := low_shat_shadow_five_zero hC_ac hC_vc hC_l2 hC5 (by omega)
            omega
          · by_cases hC6 : C.card = 6
            · have h10 := (low_shat_shadow_six_le_one hC_ac hC_vc hC_l2 hC6 (by omega)).1
              omega
            · have hC7 : C.card = 7 := by omega
              have h11 := (low_shat_shadow_seven hC_ac hC_vc hC_l2 hC_W hW_card hC7).1 (by omega)
              omega
        · have hB6 : B.card = 6 := by omega
          have hBsh : 6 ≤ (shatteredPairs B).card := hB6_sh hB6.symm
          by_cases hC6 : C.card = 6
          · have h11 := (low_shat_shadow_six_le_one hC_ac hC_vc hC_l2 hC6 (by omega)).2 (by omega)
            omega
          · have hC7 : C.card = 7 := by omega
            have h12 := (low_shat_shadow_seven hC_ac hC_vc hC_l2 hC_W hW_card hC7).2.1 (by omega)
            omega
      · have hA6 : A.card = 6 := by omega
        have hAsh : 6 ≤ (shatteredPairs A).card := hA6_sh hA6.symm
        by_cases hB5 : B.card = 5
        · have hBsh : 4 ≤ (shatteredPairs B).card := hB5_sh hB5.symm
          by_cases hC6 : C.card = 6
          · have h11 := (low_shat_shadow_six_le_one hC_ac hC_vc hC_l2 hC6 (by omega)).2 (by omega)
            omega
          · have hC7 : C.card = 7 := by omega
            have h12 := (low_shat_shadow_seven hC_ac hC_vc hC_l2 hC_W hW_card hC7).2.1 (by omega)
            omega
        · have hB6 : B.card = 6 := by omega
          have hBsh : 6 ≤ (shatteredPairs B).card := hB6_sh hB6.symm
          have hC7 : C.card = 7 := by omega
          have h13 := (low_shat_shadow_seven hC_ac hC_vc hC_l2 hC_W hW_card hC7).2.2 (by omega)
          omega

end VCShadow.Sections
#print axioms VCShadow.Sections.vc1_exists_leaf
#print axioms VCShadow.Sections.five_near_shat_deficit_le_one
#print axioms VCShadow.Sections.low_shat_handshaking
#print axioms VCShadow.Sections.nine_complete
