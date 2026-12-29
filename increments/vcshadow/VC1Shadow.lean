import NineGap

/-!
# Exact shadow-two floor for all VC-1 antichains of arbitrary support

Proves the sharp universal shadow-two lower bound for VC-dimension at most one
antichains on **arbitrary** finite ground sets:

1. (`vc1_nonempty_sets_card_le_used`) Every VC-1 antichain `L` of nonempty sets
   satisfies `L.card ≤ (usedPoints L).card`.
2. (`vc1_large1_card_three_max`, `vc1_large1_used_add_shadow`) Every VC-1
   antichain `M` with `Large 1 M` (`2 ≤ |A|`) and `4 ≤ M.card` satisfies either
   `2 * M.card + 2 ≤ (usedPoints M).card + (shadow 2 M).card`, or equality
   `2 * M.card + 1 = (usedPoints M).card + (shadow 2 M).card` with triangle-free
   pair shadow `shadow 2 M`.
3. (`vc1_large2_four_max`) Every VC-1 antichain `C` with `Large 2 C` (`3 ≤ |A|`)
   and `C.card = 4` either satisfies `8 ≤ (shadow 2 C).card` or equals
   `Q.powersetCard 3` for a 4-set `Q` (which cannot be properly extended to a
   larger VC-1 antichain).
4. (`vc1_large2_shadow_ge_double`) For **every** VC-1 antichain `C` with
   `Large 2 C` on an arbitrary finite ground set:
   - `2 * C.card ≤ (shadow 2 C).card + 2`, and
   - `C.card ≠ 4 → 2 * C.card ≤ (shadow 2 C).card`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_v1 {A : Finset (Finset α)} {d : ℕ} (hv : A.vcDim ≤ d) (x : α) :
    (A.memberSubfamily x).vcDim ≤ d :=
  subfamily_vc (project_vc hv x) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩

private theorem member_used_sub_erase (A : Finset (Finset α)) (x : α) :
    usedPoints (A.memberSubfamily x) ⊆ (usedPoints A).erase x := fun i hi => by
  obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
  obtain ⟨hxSA, hnxS⟩ := mem_memberSubfamily.mp hS
  exact mem_erase.mpr ⟨fun e => hnxS (e ▸ hiS), in_used hxSA (mem_insert_of_mem hiS)⟩

/-- Helper: in any family `C`, the pairs in `shadow 2 C` containing `x` are in bijection
with `usedPoints (C.memberSubfamily x)`, and are disjoint from `shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)`. -/
private theorem shadow_two_split_card (C : Finset (Finset α)) (x : α) :
    (usedPoints (C.memberSubfamily x)).card +
      (shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)).card ≤
      (shadow 2 C).card := by
  let stars := (usedPoints (C.memberSubfamily x)).image fun y => ({x, y} : Finset α)
  have hstars_sub : stars ⊆ shadow 2 C := fun E hE => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hE
    obtain ⟨S, hS, hyS⟩ := mem_used.mp hy
    obtain ⟨hxSC, hnxS⟩ := mem_memberSubfamily.mp hS
    have hxy : x ≠ y := fun e => hnxS (e ▸ hyS)
    exact mem_shadow.mpr ⟨card_pair hxy, insert x S, hxSC,
      insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyS)⟩⟩
  have hstars_card : stars.card = (usedPoints (C.memberSubfamily x)).card :=
    card_image_of_injOn fun y1 hy1 y2 _ he => by
      have hnx1 : x ≠ y1 := fun e => by
        obtain ⟨S, hS, hyS⟩ := mem_used.mp hy1
        exact (mem_memberSubfamily.mp hS).2 (e ▸ hyS)
      have h1 : y1 ∈ ({x, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp h1).resolve_left hnx1.symm)
  have hrest_sub : shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 C :=
    union_subset
      (fun E hE => by
        obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
        exact mem_shadow.mpr ⟨hEc, insert x S, (mem_memberSubfamily.mp hS).1,
          hES.trans (subset_insert x S)⟩)
      (shadow_mono (omit_sub C x))
  have hdisj : Disjoint stars (shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)) :=
    disjoint_left.mpr fun E hE1 hE2 => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp hE1
      rcases mem_union.mp hE2 with hM | hN
      · obtain ⟨_, S, hS, hES⟩ := mem_shadow.mp hM
        exact (mem_memberSubfamily.mp hS).2 (hES (mem_insert_self _ _))
      · obtain ⟨_, A, hA, hEA⟩ := mem_shadow.mp hN
        exact (mem_nonMemberSubfamily.mp hA).2 (hEA (mem_insert_self _ _))
  have hu := card_le_card (union_subset hstars_sub hrest_sub)
  rwa [card_union_of_disjoint hdisj, hstars_card] at hu

/-- Every VC-1 antichain of nonempty sets has at most as many sets as used points. -/
theorem vc1_nonempty_sets_card_le_used [Fintype α] :
    ∀ n : ℕ, ∀ {L : Finset (Finset α)},
      IsAC L → L.vcDim ≤ 1 → (∀ S ∈ L, 1 ≤ S.card) → L.card = n →
      L.card ≤ (usedPoints L).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hac hv hne hLn
    by_cases h0 : n = 0
    · omega
    by_cases h1 : n = 1
    · obtain ⟨A, rfl⟩ := card_eq_one.mp (by omega : L.card = 1)
      have hA1 : 1 ≤ A.card := hne A (mem_singleton_self A)
      have hsub : A ⊆ usedPoints {A} := in_used (mem_singleton_self A)
      have := card_le_card hsub
      rw [card_singleton]
      omega
    · have h2 : 2 ≤ L.card := by omega
      obtain ⟨x, hx, hleaf⟩ := vc1_exists_leaf hv h2
      have hxU : x ∈ usedPoints L := shat1_subset_used L hx
      have hpart : (L.memberSubfamily x).card + (L.nonMemberSubfamily x).card = L.card :=
        card_memberSubfamily_add_card_nonMemberSubfamily x L
      have her : ((usedPoints L).erase x).card + 1 = (usedPoints L).card := card_erase_add_one hxU
      by_cases hM1 : (L.memberSubfamily x).card = 1
      · set N := L.nonMemberSubfamily x
        have hN_card : N.card = n - 1 := by omega
        have hIH := ih (n - 1) (by omega) (L := N) (hac.subfamily (omit_sub L x))
          (subfamily_vc hv (omit_sub L x)) (fun S hS => hne S (omit_sub L x hS)) hN_card
        have hNU := card_le_card (omit_used L x)
        change (usedPoints N).card ≤ ((usedPoints L).erase x).card at hNU
        omega
      · have hN1 : (L.nonMemberSubfamily x).card = 1 := hleaf.resolve_left hM1
        set M := L.memberSubfamily x
        have hM_card : M.card = n - 1 := by omega
        have hM2 : 2 ≤ M.card := by omega
        have hM_ne : ∀ S ∈ M, 1 ≤ S.card := by
          intro S hS
          by_contra! h0S
          have hSe : S = ∅ := card_eq_zero.mp (by omega)
          have hxL : ({x} : Finset α) ∈ L := by
            have := (mem_memberSubfamily.mp hS).1
            rwa [hSe, insert_empty_eq] at this
          have hMsub : M ⊆ {∅} := fun T hT => by
            obtain ⟨hxTL, hnxT⟩ := mem_memberSubfamily.mp hT
            have heq := hac {x} hxL (insert x T) hxTL (singleton_subset_iff.mpr (mem_insert_self _ _))
            have hTe : T = ∅ := by
              have h' := congrArg (·.erase x) heq
              simpa [erase_insert hnxT] using h'.symm
            exact mem_singleton.mpr hTe
          have := (card_le_card hMsub).trans_eq (card_singleton ∅)
          omega
        have hIH := ih (n - 1) (by omega) (L := M) (link_ac hac x) (member_vc_v1 hv x) hM_ne hM_card
        have hMU := card_le_card (member_used_sub_erase L x)
        change (usedPoints M).card ≤ ((usedPoints L).erase x).card at hMU
        omega

/-- Helper: a VC-1 antichain `M` with `Large 1 M` (`2 ≤ |A|`) and `|M| = 3 = |usedPoints M|`
equals `(usedPoints M).powersetCard 2` and cannot be properly extended to a VC-1 antichain. -/
theorem vc1_large1_card_three_max [Fintype α] {M : Finset (Finset α)}
    (hac : IsAC M) (hl : Large 1 M) (hM3 : M.card = 3) (hU3 : (usedPoints M).card = 3) :
    M = (usedPoints M).powersetCard 2 ∧
    ∀ A : Finset α, A ∉ M → IsAC (insert A M) → (insert A M).vcDim ≤ 1 → False := by
  set Q := usedPoints M
  have hMsub : M ⊆ Q.powersetCard 2 := fun S hS => by
    have hSQ : S ⊆ Q := in_used hS
    have hS2 : 2 ≤ S.card := hl S hS
    have hSle : S.card ≤ 3 := hU3 ▸ card_le_card hSQ
    by_cases hS3 : S.card = 3
    · have hSQeq : S = Q := eq_of_subset_of_card_le hSQ (by omega)
      have hM1 : M ⊆ {S} := fun T hT => mem_singleton.mpr (hac T hT S hS (hSQeq ▸ in_used hT))
      have := (card_le_card hM1).trans_eq (card_singleton S)
      omega
    · exact mem_powersetCard.mpr ⟨hSQ, by omega⟩
  have hMeq : M = Q.powersetCard 2 := eq_of_subset_of_card_le hMsub (by
    rw [card_powersetCard, hU3, show Nat.choose 3 2 = 3 by decide, hM3])
  refine ⟨hMeq, fun A hAnM hac' hv' => ?_⟩
  by_cases hge2 : 2 ≤ (A ∩ Q).card
  · obtain ⟨E, hEp⟩ := exists_subset_card_eq hge2
    have hEM : E ∈ M := hMeq.symm ▸ mem_powersetCard.mpr ⟨hEp.1.trans inter_subset_right, hEp.2⟩
    have hEA : E ⊆ A := hEp.1.trans inter_subset_left
    have heq := hac' E (mem_insert_of_mem hEM) A (mem_insert_self _ _) hEA
    exact hAnM (heq ▸ hEM)
  · have hQdiff : 2 ≤ (Q \ A).card := by
      have := card_sdiff_add_card_inter Q A
      rw [inter_comm] at this
      omega
    obtain ⟨E, hEp⟩ := exists_subset_card_eq hQdiff
    obtain ⟨hEQA, hEc2⟩ := hEp
    have hEQ : E ⊆ Q := hEQA.trans sdiff_subset
    have hE_sh : (insert A M).Shatters E := fun S hSE => by
      by_cases hS0 : S.card = 0
      · have hSe : S = ∅ := card_eq_zero.mp hS0
        refine ⟨A, mem_insert_self _ _, ?_⟩
        rw [hSe]; ext i; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hiE hiA; exact (mem_sdiff.mp (hEQA hiE)).2 hiA
      · by_cases hS2 : S.card = 2
        · have hSEeq : S = E := eq_of_subset_of_card_le hSE (by omega)
          have hEM : E ∈ M := hMeq.symm ▸ mem_powersetCard.mpr ⟨hEQ, hEc2⟩
          exact ⟨E, mem_insert_of_mem hEM, by rw [hSEeq, inter_self]⟩
        · have hS1 : S.card = 1 := by have := card_le_card hSE; omega
          obtain ⟨q, hqEq⟩ := card_eq_one.mp (show (Q \ E).card = 1 by
            rw [card_sdiff_of_subset hEQ, hU3, hEc2])
          have hqQE : q ∈ Q \ E := hqEq ▸ mem_singleton_self q
          obtain ⟨hqQ, hnqE⟩ := mem_sdiff.mp hqQE
          have hSM : insert q S ∈ M := hMeq.symm ▸ mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hqQ, hSE.trans hEQ⟩,
              by rw [card_insert_of_notMem (fun h => hnqE (hSE h)), hS1]⟩
          refine ⟨insert q S, mem_insert_of_mem hSM, ?_⟩
          ext i; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hiE, hi⟩ => hi.resolve_left (fun e => hnqE (e ▸ hiE)),
            fun hiS => ⟨hSE hiS, Or.inr hiS⟩⟩
    have := hE_sh.card_le_vcDim.trans hv'
    omega

/-- Helper: a VC-1 antichain `M` with `Large 1 M` (`2 ≤ |A|`) and `4 ≤ M.card` satisfies
either `2*|M| + 2 ≤ |usedPoints M| + |shadow 2 M|`, or `2*|M| + 1 = |usedPoints M| + |shadow 2 M|`
with triangle-free `shadow 2 M`. -/
theorem vc1_large1_used_add_shadow [Fintype α] :
    ∀ n : ℕ, 4 ≤ n → ∀ {M : Finset (Finset α)},
      IsAC M → M.vcDim ≤ 1 → Large 1 M → M.card = n →
      2 * M.card + 2 ≤ (usedPoints M).card + (shadow 2 M).card ∨
        (2 * M.card + 1 = (usedPoints M).card + (shadow 2 M).card ∧
          ∀ T : Finset α, 3 ≤ T.card → ¬ T.powersetCard 2 ⊆ shadow 2 M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn4 M hac hv hl hMn
    obtain ⟨x, hx, hleaf⟩ := vc1_exists_leaf hv (by omega : 2 ≤ M.card)
    have hxU : x ∈ usedPoints M := shat1_subset_used M hx
    have hpart : (M.memberSubfamily x).card + (M.nonMemberSubfamily x).card = M.card :=
      card_memberSubfamily_add_card_nonMemberSubfamily x M
    have her : ((usedPoints M).erase x).card + 1 = (usedPoints M).card := card_erase_add_one hxU
    have hsh_split := shadow_two_split_card M x
    by_cases hM1 : (M.memberSubfamily x).card = 1
    · set N := M.nonMemberSubfamily x
      obtain ⟨S, hS_eq⟩ := card_eq_one.mp hM1
      have hSm : S ∈ M.memberSubfamily x := hS_eq ▸ mem_singleton_self S
      obtain ⟨hxSM, hnxS⟩ := mem_memberSubfamily.mp hSm
      have hS1 : 1 ≤ S.card := by
        have := hl (insert x S) hxSM
        rw [card_insert_of_notMem hnxS] at this; omega
      have hUS_eq : usedPoints (M.memberSubfamily x) = S := by
        rw [hS_eq]; ext i; simp [mem_used]
      have hNU_le : (usedPoints N).card + 1 ≤ (usedPoints M).card := by
        have h := card_le_card (omit_used M x)
        change (usedPoints N).card ≤ ((usedPoints M).erase x).card at h
        omega
      have hNsh_le : S.card + (shadow 2 N).card ≤ (shadow 2 M).card := by
        have hsub : shadow 2 N ⊆ shadow 2 (M.memberSubfamily x) ∪ shadow 2 N := subset_union_right
        have := card_le_card hsub
        rw [hUS_eq] at hsh_split
        omega
      have hN_ac : IsAC N := hac.subfamily (omit_sub M x)
      have hN_vc : N.vcDim ≤ 1 := subfamily_vc hv (omit_sub M x)
      have hN_l1 : Large 1 N := hl.subfamily (omit_sub M x)
      have hN_card : N.card = n - 1 := by omega
      have hM_eq_ins : M = insert (insert x S) N := by
        ext A; simp only [N, mem_insert, mem_nonMemberSubfamily]
        constructor
        · intro hAM
          by_cases hxA : x ∈ A
          · left
            have hAer : A.erase x ∈ M.memberSubfamily x :=
              mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩
            rw [hS_eq, mem_singleton] at hAer
            rw [← insert_erase hxA, hAer]
          · exact Or.inr ⟨hAM, hxA⟩
        · rintro (rfl | ⟨hAM, _⟩); exact hxSM; exact hAM
      -- Helper for triangle-free step when `S.card = 1`
      have htf_step : S.card = 1 → (∀ T : Finset α, 3 ≤ T.card → ¬ T.powersetCard 2 ⊆ shadow 2 N) →
          ∀ T : Finset α, 3 ≤ T.card → ¬ T.powersetCard 2 ⊆ shadow 2 M := by
        intro hS1eq hNtf T hT3 hTsub
        by_cases hxT : x ∈ T
        · have hTe2 : 2 ≤ (T.erase x).card := by have := card_erase_add_one hxT; omega
          obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (T.erase x).card)
          have hpair_in : ∀ y ∈ T.erase x, y ∈ S := fun y hy => by
            have hyx : y ≠ x := (mem_erase.mp hy).1
            have hp : ({x, y} : Finset α) ∈ shadow 2 M := hTsub (mem_powersetCard.mpr
              ⟨insert_subset_iff.mpr ⟨hxT, singleton_subset_iff.mpr (mem_of_mem_erase hy)⟩,
                card_pair hyx.symm⟩)
            obtain ⟨_, A, hAM, hxyA⟩ := mem_shadow.mp hp
            rw [hM_eq_ins, mem_insert] at hAM
            rcases hAM with rfl | hAN
            · exact (mem_insert.mp (hxyA (mem_insert_of_mem (mem_singleton_self _)))).resolve_left hyx
            · exact ((mem_nonMemberSubfamily.mp hAN).2 (hxyA (mem_insert_self _ _))).elim
          have h2S : 2 ≤ S.card := by
            have := card_le_card (insert_subset_iff.mpr ⟨hpair_in y1 hy1,
              singleton_subset_iff.mpr (hpair_in y2 hy2)⟩)
            rw [card_pair hy12] at this; exact this
          omega
        · refine hNtf T hT3 fun E hE => ?_
          obtain ⟨hET, hEc⟩ := mem_powersetCard.mp hE
          have hEM := hTsub hE
          obtain ⟨_, A, hAM, hEA⟩ := mem_shadow.mp hEM
          rw [hM_eq_ins, mem_insert] at hAM
          rcases hAM with rfl | hAN
          · have hEsubS : E ⊆ S := fun i hi =>
              (mem_insert.mp (hEA hi)).resolve_left (fun e => hxT (e ▸ hET hi))
            have := card_le_card hEsubS; omega
          · exact mem_shadow.mpr ⟨hEc, A, hAN, hEA⟩
      by_cases hn4_eq : n = 4
      · have hN3 : N.card = 3 := by omega
        have hNU_ge3 : 3 ≤ (usedPoints N).card := by
          have := vc1_nonempty_sets_card_le_used 3 hN_ac hN_vc (fun A hA => by have := hN_l1 A hA; omega) hN3
          omega
        have hNsh_ge3 : 3 ≤ (shadow 2 N).card := by
          have := shadow_two_ge_card_of_large_one hN_ac (hN_vc.trans (by decide : 1 ≤ 2)) hN_l1
          omega
        by_cases hNU3 : (usedPoints N).card = 3
        · exfalso
          have hmax := (vc1_large1_card_three_max hN_ac hN_l1 hN3 hNU3).2
          have hAnN : insert x S ∉ N := fun hm => (mem_nonMemberSubfamily.mp hm).2 (mem_insert_self _ _)
          exact hmax (insert x S) hAnN (hM_eq_ins ▸ hac) (hM_eq_ins ▸ hv)
        · have hNU4 : 4 ≤ (usedPoints N).card := by omega
          by_cases hbig : 2 * M.card + 2 ≤ (usedPoints M).card + (shadow 2 M).card
          · exact Or.inl hbig
          · right
            have hS1eq : S.card = 1 := by omega
            have hNU4eq : (usedPoints N).card = 4 := by omega
            have hNsh3eq : (shadow 2 N).card = 3 := by omega
            refine ⟨by omega, htf_step hS1eq fun T hT3 hTsub => ?_⟩
            -- `T` has ≥ 3 points and all its 2-subsets (≥ 3 pairs) lie in `shadow 2 N` (size 3),
            -- so `T.card = 3` and `shadow 2 N = T.powersetCard 2`, forcing `usedPoints N ⊆ T`, contradicting `|usedPoints N| = 4`!
            have hTsh_ge3 : 3 ≤ (T.powersetCard 2).card := by
              rw [card_powersetCard]
              exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hT3)
            have hTeq : T.powersetCard 2 = shadow 2 N := eq_of_subset_of_card_le hTsub (by omega)
            have hT3eq : T.card = 3 := by
              by_contra hne3
              have hT4 : 4 ≤ T.card := by omega
              have h6 : 6 ≤ (T.powersetCard 2).card := by
                rw [card_powersetCard]
                exact (show 6 = Nat.choose 4 2 by decide).trans_le (Nat.choose_le_choose 2 hT4)
              rw [hTeq] at h6
              omega
            have hNUsubT : usedPoints N ⊆ T := fun i hi => by
              obtain ⟨A, hAN, hiA⟩ := mem_used.mp hi
              have hA2 := hN_l1 A hAN
              obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (A.erase i).card by
                have := card_erase_add_one hiA; omega)
              have hij : ({i, j} : Finset α) ∈ shadow 2 N := mem_shadow.mpr
                ⟨card_pair (mem_erase.mp hj).1.symm, A, hAN,
                  insert_subset_iff.mpr ⟨hiA, singleton_subset_iff.mpr (mem_of_mem_erase hj)⟩⟩
              rw [← hTeq, mem_powersetCard] at hij
              exact hij.1 (mem_insert_self _ _)
            have := card_le_card hNUsubT
            omega
      · have hN4 : 4 ≤ n - 1 := by omega
        rcases ih (n - 1) (by omega) hN4 hN_ac hN_vc hN_l1 hN_card with hIH | ⟨hIH_eq, hNtf⟩
        · exact Or.inl (by omega)
        · by_cases hbig : 2 * M.card + 2 ≤ (usedPoints M).card + (shadow 2 M).card
          · exact Or.inl hbig
          · right
            have hS1eq : S.card = 1 := by omega
            exact ⟨by omega, htf_step hS1eq hNtf⟩
    · -- Case 2: `(M.nonMemberSubfamily x).card = 1`, `L = M.memberSubfamily x` (`|L| = n - 1 ≥ 3`).
      have hN1 : (M.nonMemberSubfamily x).card = 1 := hleaf.resolve_left hM1
      set L := M.memberSubfamily x
      obtain ⟨B, hBeq⟩ := card_eq_one.mp hN1
      have hBm : B ∈ M.nonMemberSubfamily x := hBeq ▸ mem_singleton_self B
      obtain ⟨hBM, hnxB⟩ := mem_nonMemberSubfamily.mp hBm
      have hB2 : 2 ≤ B.card := hl B hBM
      have hL_card : L.card = n - 1 := by omega
      have hL_ne : ∀ S ∈ L, 1 ≤ S.card := fun S hS => by
        have := hl (insert x S) (mem_memberSubfamily.mp hS).1
        rw [card_insert_of_notMem (mem_memberSubfamily.mp hS).2] at this; omega
      have hLU_ge : L.card ≤ (usedPoints L).card :=
        vc1_nonempty_sets_card_le_used (n - 1) (link_ac hac x) (member_vc_v1 hv x) hL_ne hL_card
      have hLU_sub : usedPoints L ⊆ (usedPoints M).erase x := member_used_sub_erase M x
      have hMU_ge : (usedPoints L).card + 1 ≤ (usedPoints M).card := by
        have := card_le_card hLU_sub; omega
      have hBsh_eq : shadow 2 (M.nonMemberSubfamily x) = B.powersetCard 2 := by
        rw [hBeq]; ext E; simp only [mem_shadow, mem_singleton, mem_powersetCard]
        exact ⟨fun ⟨hEc, A, hAB, hEA⟩ => ⟨hAB ▸ hEA, hEc⟩, fun ⟨hEB, hEc⟩ => ⟨hEc, B, rfl, hEB⟩⟩
      rw [hBsh_eq] at hsh_split
      have hBsh_pos : 1 ≤ (B.powersetCard 2).card := by
        rw [card_powersetCard]; exact Nat.choose_pos hB2
      by_cases hLU_gt : L.card + 1 ≤ (usedPoints L).card
      · left
        have := card_le_card (subset_union_right : B.powersetCard 2 ⊆ shadow 2 L ∪ B.powersetCard 2)
        omega
      by_cases hrest3 : 3 ≤ (shadow 2 L ∪ B.powersetCard 2).card
      · left; omega
      -- Now `(usedPoints L).card = L.card` (`≥ 3`) and `(shadow 2 L ∪ B.powersetCard 2).card ≤ 2`.
      have hLU_eq : (usedPoints L).card = L.card := by omega
      have hB2eq : B.card = 2 := by
        by_contra hne2
        have hB3 : 3 ≤ B.card := by omega
        have h3 : 3 ≤ (B.powersetCard 2).card := by
          rw [card_powersetCard]
          exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hB3)
        have := card_le_card (subset_union_right : B.powersetCard 2 ⊆ shadow 2 L ∪ B.powersetCard 2)
        omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hB2eq
      have hB_pow : ({a, b} : Finset α).powersetCard 2 = {{a, b}} := by
        ext E; simp only [mem_powersetCard, mem_singleton]
        exact ⟨fun ⟨hsub, hc⟩ => eq_of_subset_of_card_le hsub (by rw [card_pair hab, hc]),
          by rintro rfl; exact ⟨Subset.rfl, card_pair hab⟩⟩
      by_cases hsubB : ({a, b} : Finset α) ⊆ usedPoints L
      · -- Both `a, b ∈ usedPoints L`: prove `(shadow 2 L ∪ {{a, b}}).card ≥ 3`, contradicting `hrest3`!
        exfalso
        have haU : a ∈ usedPoints L := hsubB (mem_insert_self _ _)
        have hbU : b ∈ usedPoints L := hsubB (mem_insert_of_mem (mem_singleton_self _))
        have hno_both : ∀ S ∈ L, ¬ ({a, b} ⊆ S) := fun S hS habS => by
          have heq := hac {a, b} hBM (insert x S) (mem_memberSubfamily.mp hS).1
            (habS.trans (subset_insert x S))
          exact hnxB (heq ▸ mem_insert_self _ _)
        obtain ⟨S1, hS1L, haS1⟩ := mem_used.mp haU
        have hnbS1 : b ∉ S1 := fun hb1 => hno_both S1 hS1L (insert_subset_iff.mpr ⟨haS1, singleton_subset_iff.mpr hb1⟩)
        obtain ⟨S2, hS2L, hbS2⟩ := mem_used.mp hbU
        have hnaS2 : a ∉ S2 := fun ha2 => hno_both S2 hS2L (insert_subset_iff.mpr ⟨ha2, singleton_subset_iff.mpr hbS2⟩)
        have hS12 : S1 ≠ S2 := fun h => hnaS2 (h ▸ haS1)
        -- Every `S ∈ L` must hit `{a, b}`, else `{a, b}` is shattered by `M`!
        have hhit : ∀ S ∈ L, a ∈ S ∨ b ∈ S := by
          intro S hSL
          by_contra hnhit
          push Not at hnhit
          have hsh : M.Shatters {a, b} := fun T hT => by
            by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
            · refine ⟨{a, b}, hBM, ?_⟩
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨hi, _⟩ => by rcases hi with rfl | rfl; exact haT; exact hbT,
                fun hiT => by
                  have hia := hT hiT
                  simp only [mem_insert, mem_singleton] at hia
                  exact ⟨hia, hia⟩⟩
            · refine ⟨insert x S1, (mem_memberSubfamily.mp hS1L).1, ?_⟩
              have hxa : x ≠ a := fun e => hnxB (e ▸ mem_insert_self _ _)
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hi⟩
                · exact haT
                · exfalso; rcases hi with rfl | hb1
                  · exact hnxB (mem_insert_of_mem (mem_singleton_self _))
                  · exact hnbS1 hb1
              · intro hiT
                have hiab := hT hiT
                rcases mem_insert.mp hiab with rfl | hi'
                · exact ⟨Or.inl rfl, Or.inr haS1⟩
                · exact (hbT (mem_singleton.mp hi' ▸ hiT)).elim
            · refine ⟨insert x S2, (mem_memberSubfamily.mp hS2L).1, ?_⟩
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hi⟩
                · exfalso; rcases hi with rfl | ha2
                  · exact hnxB (mem_insert_self _ _)
                  · exact hnaS2 ha2
                · exact hbT
              · intro hiT
                have hiab := hT hiT
                rcases mem_insert.mp hiab with rfl | hi'
                · exact (haT hiT).elim
                · exact ⟨Or.inr (mem_singleton.mp hi'), Or.inr (mem_singleton.mp hi' ▸ hbS2)⟩
            · refine ⟨insert x S, (mem_memberSubfamily.mp hSL).1, ?_⟩
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hi⟩
                · exfalso; rcases hi with rfl | haS
                  · exact hnxB (mem_insert_self _ _)
                  · exact hnhit.1 haS
                · exfalso; rcases hi with rfl | hbS
                  · exact hnxB (mem_insert_of_mem (mem_singleton_self _))
                  · exact hnhit.2 hbS
              · intro hiT
                rcases mem_insert.mp (hT hiT) with rfl | hi'
                · exact (haT hiT).elim
                · exact (hbT (mem_singleton.mp hi' ▸ hiT)).elim
          have := hsh.card_le_vcDim.trans hv
          rw [card_pair hab] at this
          omega
        -- Since `|L| ≥ 3`, pick `S3 ∈ L \ {S1, S2}`; `S3` shares `a` with `S1` or `b` with `S2`,
        -- forcing two distinct pairs in `shadow 2 L` avoiding `{a, b}`!
        obtain ⟨S3, hS3m⟩ := card_pos.mp (show 0 < (L \ {S1, S2}).card by
          have := card_sdiff_add_card_eq_card (insert_subset_iff.mpr ⟨hS1L, singleton_subset_iff.mpr hS2L⟩)
          rw [card_pair hS12] at this; omega)
        obtain ⟨hS3L, hS3ne⟩ := mem_sdiff.mp hS3m
        have hS31 : S3 ≠ S1 := fun e => hS3ne (e ▸ mem_insert_self _ _)
        have hS32 : S3 ≠ S2 := fun e => hS3ne (e ▸ mem_insert_of_mem (mem_singleton_self _))
        have htwo_pairs : ∀ (u v : α) (U1 U2 : Finset α), u ≠ v →
            ({u, v} : Finset α) ∈ ({a, b} : Finset α).powersetCard 2 →
            U1 ∈ L → U2 ∈ L → U1 ≠ U2 → u ∈ U1 → u ∈ U2 → v ∉ U1 → v ∉ U2 →
            3 ≤ (shadow 2 L ∪ ({a, b} : Finset α).powersetCard 2).card := by
          intro u v U1 U2 huv huv_mem hU1 hU2 hU12 hu1 hu2 hnv1 hnv2
          have hL_ac := link_ac hac x
          obtain ⟨c1, hc1⟩ := (nonempty_of_ne_empty fun he => by
            have hsub : U1 ⊆ U2 := fun i hi => by
              by_contra hni2; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni2⟩)
            exact hU12 (hL_ac U1 hU1 U2 hU2 hsub))
          obtain ⟨c2, hc2⟩ := (nonempty_of_ne_empty fun he => by
            have hsub : U2 ⊆ U1 := fun i hi => by
              by_contra hni1; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni1⟩)
            exact hU12.symm (hL_ac U2 hU2 U1 hU1 hsub))
          obtain ⟨hc1U1, hnc1U2⟩ := mem_sdiff.mp hc1
          obtain ⟨hc2U2, hnc2U1⟩ := mem_sdiff.mp hc2
          have hc1u : c1 ≠ u := fun e => hnc1U2 (e ▸ hu2)
          have hc2u : c2 ≠ u := fun e => hnc2U1 (e ▸ hu1)
          have hc12 : c1 ≠ c2 := fun e => hnc1U2 (e ▸ hc2U2)
          have hp1 : ({u, c1} : Finset α) ∈ shadow 2 L := mem_shadow.mpr
            ⟨card_pair hc1u.symm, U1, hU1, insert_subset_iff.mpr ⟨hu1, singleton_subset_iff.mpr hc1U1⟩⟩
          have hp2 : ({u, c2} : Finset α) ∈ shadow 2 L := mem_shadow.mpr
            ⟨card_pair hc2u.symm, U2, hU2, insert_subset_iff.mpr ⟨hu2, singleton_subset_iff.mpr hc2U2⟩⟩
          have hp12 : ({u, c1} : Finset α) ≠ {u, c2} := fun he => by
            have : c1 ∈ ({u, c2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
            exact hc12 (mem_singleton.mp ((mem_insert.mp this).resolve_left hc1u))
          have hne_ab1 : ({u, c1} : Finset α) ≠ {u, v} := fun he => by
            have : v ∈ ({u, c1} : Finset α) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with rfl | hv'
            · exact huv rfl
            · exact hnv1 (mem_singleton.mp hv' ▸ hc1U1)
          have hne_ab2 : ({u, c2} : Finset α) ≠ {u, v} := fun he => by
            have : v ∈ ({u, c2} : Finset α) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp this with rfl | hv'
            · exact huv rfl
            · exact hnv2 (mem_singleton.mp hv' ▸ hc2U2)
          have h3sub : ({({u, c1} : Finset α), {u, c2}, {u, v}} : Finset (Finset α)) ⊆
              shadow 2 L ∪ ({a, b} : Finset α).powersetCard 2 :=
            insert_subset_iff.mpr ⟨mem_union_left _ hp1,
              insert_subset_iff.mpr ⟨mem_union_left _ hp2,
                singleton_subset_iff.mpr (mem_union_right _ huv_mem)⟩⟩
          have hc3 : ({({u, c1} : Finset α), {u, c2}, {u, v}} : Finset (Finset α)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hp12, hne_ab1]), card_pair hne_ab2]
          exact hc3 ▸ card_le_card h3sub
        rcases hhit S3 hS3L with haS3 | hbS3
        · have hnbS3 : b ∉ S3 := fun hb3 => hno_both S3 hS3L (insert_subset_iff.mpr ⟨haS3, singleton_subset_iff.mpr hb3⟩)
          have := htwo_pairs a b S1 S3 hab (mem_powersetCard.mpr ⟨Subset.rfl, card_pair hab⟩)
            hS1L hS3L hS31.symm haS1 haS3 hnbS1 hnbS3
          omega
        · have hnaS3 : a ∉ S3 := fun ha3 => hno_both S3 hS3L (insert_subset_iff.mpr ⟨ha3, singleton_subset_iff.mpr hbS3⟩)
          have hba_mem : ({b, a} : Finset α) ∈ ({a, b} : Finset α).powersetCard 2 :=
            mem_powersetCard.mpr ⟨by intro z hz; simp at hz ⊢; tauto, card_pair hab.symm⟩
          have := htwo_pairs b a S2 S3 hab.symm hba_mem hS2L hS3L hS32.symm hbS2 hbS3 hnaS2 hnaS3
          omega
      · -- At least one of `a, b` is NOT in `usedPoints L`, so `|usedPoints M| ≥ |usedPoints L| + 2`!
        have hex_out : ∃ z ∈ ({a, b} : Finset α), z ∉ usedPoints L := by
          by_contra! hall; exact hsubB hall
        obtain ⟨z, hzB, hnzL⟩ := hex_out
        have hzM : z ∈ usedPoints M := in_used hBM hzB
        have hzx : z ≠ x := fun e => hnxB (e ▸ hzB)
        have hMU_ge2 : (usedPoints L).card + 2 ≤ (usedPoints M).card := by
          have hsub : insert z (usedPoints L) ⊆ (usedPoints M).erase x :=
            insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hzx, hzM⟩, hLU_sub⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hnzL] at hc
          omega
        by_cases hbig : 2 * M.card + 2 ≤ (usedPoints M).card + (shadow 2 M).card
        · exact Or.inl hbig
        · right
          -- Must have `shadow 2 L = ∅` (so `shadow 2 L ∪ {{a,b}}` has card 1) and `|usedPoints M| = L.card + 2`!
          have hshL_0 : (shadow 2 L ∪ ({a, b} : Finset α).powersetCard 2).card = 1 := by
            have := card_le_card (subset_union_right : ({a, b} : Finset α).powersetCard 2 ⊆
              shadow 2 L ∪ ({a, b} : Finset α).powersetCard 2)
            omega
          have hshL_sub : shadow 2 L ⊆ {{a, b}} := by
            rw [hB_pow] at hshL_0
            have heq : ({{a, b}} : Finset (Finset α)) = shadow 2 L ∪ {{a, b}} :=
              eq_of_subset_of_card_le subset_union_right (by rw [card_singleton]; omega)
            exact subset_union_left.trans heq.symm.subset
          have hshL_empty : shadow 2 L = ∅ := by
            by_contra hne
            obtain ⟨E, hEL⟩ := nonempty_iff_ne_empty.mpr hne
            have hEab : E = {a, b} := mem_singleton.mp (hshL_sub hEL)
            obtain ⟨_, S, hSL, hES⟩ := mem_shadow.mp hEL
            exact hnzL (in_used hSL (hES (hEab.symm ▸ hzB)))
          refine ⟨by omega, fun T hT3 hTsub => ?_⟩
          -- Every pair in `shadow 2 M` either contains `x` (with other endpoint in `usedPoints L`) or equals `{a, b}`!
          have hpair_mem : ∀ E ∈ shadow 2 M, E = {a, b} ∨ (x ∈ E ∧ ∃ y ∈ usedPoints L, E = {x, y}) := by
            intro E hEM
            obtain ⟨hEc, A, hAM, hEA⟩ := mem_shadow.mp hEM
            by_cases hxA : x ∈ A
            · have hSL : A.erase x ∈ L := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩
              by_cases hxE : x ∈ E
              · right
                obtain ⟨y, hyEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
                  have := card_erase_add_one hxE; omega)
                have hy_mem : y ∈ E.erase x := hyEq ▸ mem_singleton_self y
                have hyA : y ∈ A.erase x := mem_erase.mpr ⟨(mem_erase.mp hy_mem).1, hEA (mem_of_mem_erase hy_mem)⟩
                exact ⟨hxE, y, in_used hSL hyA, by rw [← insert_erase hxE, hyEq]⟩
              · exfalso
                have hES : E ⊆ A.erase x := fun i hi => mem_erase.mpr ⟨fun e => hxE (e ▸ hi), hEA hi⟩
                have hEsh : E ∈ shadow 2 L := mem_shadow.mpr ⟨hEc, A.erase x, hSL, hES⟩
                rw [hshL_empty] at hEsh; exact notMem_empty _ hEsh
            · have hAN : A ∈ M.nonMemberSubfamily x := mem_nonMemberSubfamily.mpr ⟨hAM, hxA⟩
              rw [hBeq, mem_singleton] at hAN
              left; exact eq_of_subset_of_card_le (hAN ▸ hEA) (by rw [card_pair hab, hEc])
          -- Now `T` (`|T| ≥ 3`) has `T.powersetCard 2 ⊆ shadow 2 M`.
          have hTe_ge2 : 2 ≤ (T.erase x).card := by
            by_cases hxT : x ∈ T
            · have := card_erase_add_one hxT; omega
            · rw [erase_eq_of_notMem hxT]; omega
          obtain ⟨u, hu, v, hv', huv⟩ := one_lt_card.mp (by omega : 1 < (T.erase x).card)
          have huv_mem : ({u, v} : Finset α) ∈ shadow 2 M := hTsub (mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨mem_of_mem_erase hu, singleton_subset_iff.mpr (mem_of_mem_erase hv')⟩,
              card_pair huv⟩)
          have huv_eq : ({u, v} : Finset α) = {a, b} := by
            rcases hpair_mem _ huv_mem with h | ⟨hxuv, _⟩
            · exact h
            · rcases mem_insert.mp hxuv with rfl | h'
              · exact ((mem_erase.mp hu).1 rfl).elim
              · exact ((mem_erase.mp hv').1 (mem_singleton.mp h').symm).elim
          have hzT : z ∈ T := by
            have : z ∈ ({u, v} : Finset α) := huv_eq.symm ▸ hzB
            rcases mem_insert.mp this with rfl | h'
            · exact mem_of_mem_erase hu
            · exact mem_of_mem_erase (mem_singleton.mp h' ▸ hv')
          obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (T \ {u, v}).card by
            have hsubuv : ({u, v} : Finset α) ⊆ T :=
              insert_subset_iff.mpr ⟨mem_of_mem_erase hu, singleton_subset_iff.mpr (mem_of_mem_erase hv')⟩
            rw [card_sdiff_of_subset hsubuv, card_pair huv]; omega)
          obtain ⟨hwT, hnwuv⟩ := mem_sdiff.mp hw
          have hzw : z ≠ w := fun e => hnwuv (e ▸ (huv_eq.symm ▸ hzB))
          have hzw_mem : ({z, w} : Finset α) ∈ shadow 2 M := hTsub (mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hzT, singleton_subset_iff.mpr hwT⟩, card_pair hzw⟩)
          rcases hpair_mem _ hzw_mem with h | ⟨hxzw, y, hyL, hEq⟩
          · have hwab : w ∈ ({a, b} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            exact hnwuv (huv_eq.symm ▸ hwab)
          · have hzy : z = y := by
              have hz_in : z ∈ ({x, y} : Finset α) := hEq ▸ mem_insert_self _ _
              exact mem_singleton.mp ((mem_insert.mp hz_in).resolve_left hzx)
            exact hnzL (hzy ▸ hyL)

/-- A 4-set VC-1 antichain with `Large 2 C` either has `8 ≤ |shadow 2 C|` or equals
`Q.powersetCard 3` (`|Q| = 4`), which cannot be properly extended to a VC-1 antichain. -/
theorem vc1_large2_four_max [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 1) (hl : Large 2 C) (hC4 : C.card = 4) :
    8 ≤ (shadow 2 C).card ∨
      (∃ Q : Finset α, Q.card = 4 ∧ C = Q.powersetCard 3 ∧
        ∀ A : Finset α, A ∉ C → IsAC (insert A C) → (insert A C).vcDim ≤ 1 → False) := by
  obtain ⟨x, hx, hleaf⟩ := vc1_exists_leaf hv (by omega : 2 ≤ C.card)
  have hpart : (C.memberSubfamily x).card + (C.nonMemberSubfamily x).card = 4 := by
    have := card_memberSubfamily_add_card_nonMemberSubfamily x C; omega
  have hsh_split := shadow_two_split_card C x
  -- Base helper: any 2-set `Large 2` antichain has `5 ≤ |shadow 2|`, any 3-set VC-1 `Large 2` antichain has `6 ≤ |shadow 2|`.
  have h2_ge5 : ∀ (D : Finset (Finset α)), IsAC D → Large 2 D → D.card = 2 → 5 ≤ (shadow 2 D).card := by
    intro D hDac hDl hD2
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hD2
    have hA3 : 3 ≤ A.card := hDl A (mem_insert_self _ _)
    have hB3 : 3 ≤ B.card := hDl B (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
      have hsub : B ⊆ A := fun i hi => by
        by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
      exact hAB.symm (hDac B (mem_insert_of_mem (mem_singleton_self _)) A (mem_insert_self _ _) hsub))
    obtain ⟨hbB, hnbA⟩ := mem_sdiff.mp hb
    have hA_sh : A.powersetCard 2 ⊆ shadow 2 {A, B} := fun E hE =>
      mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, mem_insert_self _ _, (mem_powersetCard.mp hE).1⟩
    let bstars := (B.erase b).image fun i => ({b, i} : Finset α)
    have hbstars_sub : bstars ⊆ shadow 2 {A, B} := fun E hE => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      exact mem_shadow.mpr ⟨card_pair (mem_erase.mp hi).1.symm, B, mem_insert_of_mem (mem_singleton_self _),
        insert_subset_iff.mpr ⟨hbB, singleton_subset_iff.mpr (mem_of_mem_erase hi)⟩⟩
    have hdisj : Disjoint (A.powersetCard 2) bstars := disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h2
      exact hnbA ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
    have hA_c : 3 ≤ (A.powersetCard 2).card := by
      rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hA3)
    have hB_c : 2 ≤ bstars.card := by
      rw [card_image_of_injOn fun i1 hi1 i2 _ he => by
        have h1 : i1 ∈ ({b, i2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi1).1)]
      have := card_erase_add_one hbB; omega
    have hu := card_le_card (union_subset hA_sh hbstars_sub)
    rw [card_union_of_disjoint hdisj] at hu; omega
  have h3_ge6 : ∀ (D : Finset (Finset α)), IsAC D → D.vcDim ≤ 1 → Large 2 D → D.card = 3 →
      6 ≤ (shadow 2 D).card := by
    intro D hDac hDvc hDl hD3
    obtain ⟨y, _, hyl⟩ := vc1_exists_leaf hDvc (by omega : 2 ≤ D.card)
    have hsp := shadow_two_split_card D y
    have hp := card_memberSubfamily_add_card_nonMemberSubfamily y D
    by_cases hM1 : (D.memberSubfamily y).card = 1
    · obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
      have hSm : S ∈ D.memberSubfamily y := hSeq ▸ mem_singleton_self S
      have hS2 : 2 ≤ S.card := by
        have := hDl _ (mem_memberSubfamily.mp hSm).1
        rw [card_insert_of_notMem (mem_memberSubfamily.mp hSm).2] at this; omega
      have hUS : usedPoints (D.memberSubfamily y) = S := by rw [hSeq]; ext i; simp [mem_used]
      have hN5 := h2_ge5 (D.nonMemberSubfamily y) (hDac.subfamily (omit_sub D y))
        (hDl.subfamily (omit_sub D y)) (by omega)
      have := card_le_card (subset_union_right :
        shadow 2 (D.nonMemberSubfamily y) ⊆ shadow 2 (D.memberSubfamily y) ∪ shadow 2 (D.nonMemberSubfamily y))
      rw [hUS] at hsp; omega
    · have hN1 : (D.nonMemberSubfamily y).card = 1 := hyl.resolve_left hM1
      obtain ⟨B, hBeq⟩ := card_eq_one.mp hN1
      have hBm : B ∈ D.nonMemberSubfamily y := hBeq ▸ mem_singleton_self B
      have hB3 : 3 ≤ B.card := hDl B (mem_nonMemberSubfamily.mp hBm).1
      have hBsh : 3 ≤ (shadow 2 (D.nonMemberSubfamily y)).card := by
        have hsub : B.powersetCard 2 ⊆ shadow 2 (D.nonMemberSubfamily y) := fun E hE =>
          mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, B, hBm, (mem_powersetCard.mp hE).1⟩
        have h3 : 3 ≤ (B.powersetCard 2).card := by
          rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hB3)
        exact h3.trans (card_le_card hsub)
      -- Two incomparable ≥ 2-sets in `D.memberSubfamily y` use at least 3 points!
      have hM2 : (D.memberSubfamily y).card = 2 := by omega
      obtain ⟨S1, S2, hS12, hMeq⟩ := card_eq_two.mp hM2
      have hS1_ge2 : 2 ≤ S1.card := link_min hDl y S1 (hMeq.symm ▸ mem_insert_self _ _)
      obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
        have hsub : S2 ⊆ S1 := fun i hi => by
          by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
        exact hS12.symm (link_ac hDac y S2 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          S1 (hMeq.symm ▸ mem_insert_self _ _) hsub))
      obtain ⟨hbS2, hnbS1⟩ := mem_sdiff.mp hb
      have hU3 : 3 ≤ (usedPoints (D.memberSubfamily y)).card := by
        have hsub : insert b S1 ⊆ usedPoints (D.memberSubfamily y) :=
          insert_subset_iff.mpr ⟨in_used (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hbS2,
            in_used (hMeq.symm ▸ mem_insert_self _ _)⟩
        have := card_le_card hsub; rw [card_insert_of_notMem hnbS1] at this; omega
      have := card_le_card (subset_union_right :
        shadow 2 (D.nonMemberSubfamily y) ⊆ shadow 2 (D.memberSubfamily y) ∪ shadow 2 (D.nonMemberSubfamily y))
      omega
  by_cases hM1 : (C.memberSubfamily x).card = 1
  · left
    obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
    have hSm : S ∈ C.memberSubfamily x := hSeq ▸ mem_singleton_self S
    have hS2 : 2 ≤ S.card := by
      have := hl _ (mem_memberSubfamily.mp hSm).1
      rw [card_insert_of_notMem (mem_memberSubfamily.mp hSm).2] at this; omega
    have hUS : usedPoints (C.memberSubfamily x) = S := by rw [hSeq]; ext i; simp [mem_used]
    have hN6 := h3_ge6 (C.nonMemberSubfamily x) (hac.subfamily (omit_sub C x))
      (subfamily_vc hv (omit_sub C x)) (hl.subfamily (omit_sub C x)) (by omega)
    have := card_le_card (subset_union_right :
      shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x))
    rw [hUS] at hsh_split; omega
  · have hN1 : (C.nonMemberSubfamily x).card = 1 := hleaf.resolve_left hM1
    set M := C.memberSubfamily x
    obtain ⟨B, hBeq⟩ := card_eq_one.mp hN1
    have hBm : B ∈ C.nonMemberSubfamily x := hBeq ▸ mem_singleton_self B
    obtain ⟨hBC, hnxB⟩ := mem_nonMemberSubfamily.mp hBm
    have hB3 : 3 ≤ B.card := hl B hBC
    have hM3 : M.card = 3 := by omega
    have hM_ac : IsAC M := link_ac hac x
    have hM_vc : M.vcDim ≤ 1 := member_vc_v1 hv x
    have hM_l1 : Large 1 M := link_min hl x
    have hBsh_eq : shadow 2 (C.nonMemberSubfamily x) = B.powersetCard 2 := by
      rw [hBeq]; ext E; simp only [mem_shadow, mem_singleton, mem_powersetCard]
      exact ⟨fun ⟨hEc, A, hAB, hEA⟩ => ⟨hAB ▸ hEA, hEc⟩, fun ⟨hEB, hEc⟩ => ⟨hEc, B, rfl, hEB⟩⟩
    rw [hBsh_eq] at hsh_split
    have hMU_ge3 : 3 ≤ (usedPoints M).card := by
      have := vc1_nonempty_sets_card_le_used 3 hM_ac hM_vc (fun S hS => by have := hM_l1 S hS; omega) hM3
      omega
    have hMsh_ge3 : 3 ≤ (shadow 2 M).card := by
      have := shadow_two_ge_card_of_large_one hM_ac (hM_vc.trans (by decide : 1 ≤ 2)) hM_l1; omega
    by_cases h8 : 8 ≤ (shadow 2 C).card
    · exact Or.inl h8
    · by_cases hMU3 : (usedPoints M).card = 3
      · have hMeq := (vc1_large1_card_three_max hM_ac hM_l1 hM3 hMU3).1
        have hMsh_eq : shadow 2 M = (usedPoints M).powersetCard 2 := by
          ext E; simp only [mem_shadow, mem_powersetCard]
          constructor
          · rintro ⟨hEc, S, hSM, hES⟩
            rw [hMeq, mem_powersetCard] at hSM
            exact ⟨hES.trans hSM.1, hEc⟩
          · rintro ⟨hEU, hEc⟩
            exact ⟨hEc, E, hMeq.symm ▸ mem_powersetCard.mpr ⟨hEU, hEc⟩, Subset.rfl⟩
        by_cases hBU : B = usedPoints M
        · right
          set Q := insert x (usedPoints M)
          have hnxU : x ∉ usedPoints M := fun hm => (mem_erase.mp (member_used_sub_erase C x hm)).1 rfl
          have hQ4 : Q.card = 4 := by rw [card_insert_of_notMem hnxU, hMU3]
          have hCeq : C = Q.powersetCard 3 := by
            have hCsub : C ⊆ Q.powersetCard 3 := fun A hA => by
              by_cases hxA : x ∈ A
              · have hAM : A.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxA], notMem_erase x A⟩
                rw [hMeq, mem_powersetCard] at hAM
                refine mem_powersetCard.mpr ⟨fun i hi => ?_, by have := card_erase_add_one hxA; omega⟩
                by_cases hix : i = x
                · exact hix ▸ mem_insert_self _ _
                · exact mem_insert_of_mem (hAM.1 (mem_erase.mpr ⟨hix, hi⟩))
              · have hAN : A ∈ C.nonMemberSubfamily x := mem_nonMemberSubfamily.mpr ⟨hA, hxA⟩
                rw [hBeq, mem_singleton] at hAN
                rw [hAN, hBU]
                exact mem_powersetCard.mpr ⟨subset_insert _ _, hMU3⟩
            exact eq_of_subset_of_card_le hCsub (by
              rw [card_powersetCard, hQ4, show Nat.choose 4 3 = 4 by decide, hC4])
          refine ⟨Q, hQ4, hCeq, fun A hAnC hac' hv' => ?_⟩
          by_cases hge3 : 3 ≤ (A ∩ Q).card
          · obtain ⟨T, hTp⟩ := exists_subset_card_eq hge3
            have hTC : T ∈ C := hCeq.symm ▸ mem_powersetCard.mpr ⟨hTp.1.trans inter_subset_right, hTp.2⟩
            have heq := hac' T (mem_insert_of_mem hTC) A (mem_insert_self _ _) (hTp.1.trans inter_subset_left)
            exact hAnC (heq ▸ hTC)
          · have hQdiff : 2 ≤ (Q \ A).card := by
              have := card_sdiff_add_card_inter Q A; rw [inter_comm] at this; omega
            obtain ⟨E, hEQA, hEc2⟩ := exists_subset_card_eq hQdiff
            have hEQ : E ⊆ Q := hEQA.trans sdiff_subset
            have hQE2 : (Q \ E).card = 2 := by rw [card_sdiff_of_subset hEQ, hQ4, hEc2]
            obtain ⟨q1, q2, hq12, hQEeq⟩ := card_eq_two.mp hQE2
            have hq1m : q1 ∈ Q \ E := hQEeq.symm ▸ mem_insert_self _ _
            have hq2m : q2 ∈ Q \ E := hQEeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            have hE_sh : (insert A C).Shatters E := fun S hSE => by
              by_cases hS0 : S.card = 0
              · refine ⟨A, mem_insert_self _ _, ?_⟩
                rw [card_eq_zero.mp hS0]; ext i; simp only [mem_inter, notMem_empty, iff_false, not_and]
                intro hiE hiA; exact (mem_sdiff.mp (hEQA hiE)).2 hiA
              · by_cases hS2 : S.card = 2
                · have hSEeq : S = E := eq_of_subset_of_card_le hSE (by omega)
                  have hCmem : insert q1 E ∈ C := hCeq.symm ▸ mem_powersetCard.mpr
                    ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hq1m).1, hEQ⟩,
                      by rw [card_insert_of_notMem (mem_sdiff.mp hq1m).2, hEc2]⟩
                  refine ⟨insert q1 E, mem_insert_of_mem hCmem, ?_⟩
                  rw [hSEeq]; ext i; simp only [mem_inter, mem_insert]
                  exact ⟨fun ⟨hiE, _⟩ => hiE, fun hiE => ⟨hiE, Or.inr hiE⟩⟩
                · have hS1 : S.card = 1 := by have := card_le_card hSE; omega
                  have hCmem : insert q1 (insert q2 S) ∈ C := hCeq.symm ▸ mem_powersetCard.mpr
                    ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hq1m).1,
                      insert_subset_iff.mpr ⟨(mem_sdiff.mp hq2m).1, hSE.trans hEQ⟩⟩,
                      by rw [card_insert_of_notMem (by
                          have hnq1S : q1 ∉ S := fun h => (mem_sdiff.mp hq1m).2 (hSE h)
                          simp [hq12, hnq1S]),
                        card_insert_of_notMem (fun h => (mem_sdiff.mp hq2m).2 (hSE h)), hS1]⟩
                  refine ⟨insert q1 (insert q2 S), mem_insert_of_mem hCmem, ?_⟩
                  ext i; simp only [mem_inter, mem_insert]
                  exact ⟨fun ⟨hiE, hi⟩ => hi.resolve_left (fun e => (mem_sdiff.mp hq1m).2 (e ▸ hiE))
                      |>.resolve_left (fun e => (mem_sdiff.mp hq2m).2 (e ▸ hiE)),
                    fun hiS => ⟨hSE hiS, Or.inr (Or.inr hiS)⟩⟩
            have := hE_sh.card_le_vcDim.trans hv'
            rw [hEc2] at this; omega
        · exfalso
          -- `B ≠ usedPoints M` and `|B| ≥ 3 = |usedPoints M|`, so `∃ b ∈ B \ usedPoints M`, adding ≥ 2 new pairs!
          obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
            have hsub : B ⊆ usedPoints M := fun i hi => by
              by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
            exact hBU (eq_of_subset_of_card_le hsub (by omega)))
          obtain ⟨hbB, hnbU⟩ := mem_sdiff.mp hb
          let bstars := (B.erase b).image fun i => ({b, i} : Finset α)
          have hbstars_sub : bstars ⊆ B.powersetCard 2 := fun E hE => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
            exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hbB, singleton_subset_iff.mpr (mem_of_mem_erase hi)⟩,
              card_pair (mem_erase.mp hi).1.symm⟩
          have hdisj : Disjoint (shadow 2 M) bstars := disjoint_left.mpr fun E h1 h2 => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp h2
            rw [hMsh_eq, mem_powersetCard] at h1
            exact hnbU (h1.1 (mem_insert_self _ _))
          have hbc : 2 ≤ bstars.card := by
            rw [card_image_of_injOn fun i1 hi1 i2 _ he => by
              have h1 : i1 ∈ ({b, i2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
              exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi1).1)]
            have := card_erase_add_one hbB; omega
          have hu : (shadow 2 M ∪ bstars).card ≤ (shadow 2 M ∪ B.powersetCard 2).card :=
            card_le_card (union_subset subset_union_left (hbstars_sub.trans subset_union_right))
          rw [card_union_of_disjoint hdisj] at hu; omega
      · exfalso
        -- `(usedPoints M).card ≥ 4`; if `(shadow 2 M ∪ B.powersetCard 2).card ≤ 3`, then
        -- `|shadow 2 M| = 3`, `|usedPoints M| = 4`, and `B.powersetCard 2 = shadow 2 M`, forcing `usedPoints M ⊆ B` (size 3) — impossible!
        have hMU4 : 4 ≤ (usedPoints M).card := by omega
        have hU_le3 : (shadow 2 M ∪ B.powersetCard 2).card ≤ 3 := by omega
        have hB3_pow : 3 ≤ (B.powersetCard 2).card := by
          rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hB3)
        have hB_eq_sh : B.powersetCard 2 = shadow 2 M := by
          have hle1 := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ B.powersetCard 2)
          have hle2 := card_le_card (subset_union_right : B.powersetCard 2 ⊆ shadow 2 M ∪ B.powersetCard 2)
          have h1 : shadow 2 M = shadow 2 M ∪ B.powersetCard 2 :=
            eq_of_subset_of_card_le subset_union_left (by omega)
          have h2 : B.powersetCard 2 = shadow 2 M ∪ B.powersetCard 2 :=
            eq_of_subset_of_card_le subset_union_right (by omega)
          exact h2.trans h1.symm
        have hB3eq : B.card = 3 := by
          by_contra hne3
          have hB4 : 4 ≤ B.card := by omega
          have h6 : 6 ≤ (B.powersetCard 2).card := by
            rw [card_powersetCard]; exact (show 6 = Nat.choose 4 2 by decide).trans_le (Nat.choose_le_choose 2 hB4)
          have := card_le_card (subset_union_right : B.powersetCard 2 ⊆ shadow 2 M ∪ B.powersetCard 2)
          omega
        have hMUsubB : usedPoints M ⊆ B := fun i hi => by
          obtain ⟨S, hSM, hiS⟩ := mem_used.mp hi
          have hS2 := hM_l1 S hSM
          obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (S.erase i).card by have := card_erase_add_one hiS; omega)
          have hij : ({i, j} : Finset α) ∈ shadow 2 M := mem_shadow.mpr
            ⟨card_pair (mem_erase.mp hj).1.symm, S, hSM,
              insert_subset_iff.mpr ⟨hiS, singleton_subset_iff.mpr (mem_of_mem_erase hj)⟩⟩
          rw [← hB_eq_sh, mem_powersetCard] at hij
          exact hij.1 (mem_insert_self _ _)
        have := card_le_card hMUsubB; omega

/-- Universal sharp shadow-two lower bound for ALL VC-1 antichains with `Large 2 C`:
`2 * C.card ≤ (shadow 2 C).card + 2`, and `2 * C.card ≤ (shadow 2 C).card` whenever `C.card ≠ 4`. -/
theorem vc1_large2_shadow_ge_double [Fintype α] :
    ∀ n : ℕ, ∀ {C : Finset (Finset α)},
      IsAC C → C.vcDim ≤ 1 → Large 2 C → C.card = n →
      2 * C.card ≤ (shadow 2 C).card + 2 ∧ (C.card ≠ 4 → 2 * C.card ≤ (shadow 2 C).card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hac hv hl hCn
    by_cases h0 : n = 0
    · omega
    by_cases h1 : n = 1
    · obtain ⟨A, rfl⟩ := card_eq_one.mp (by omega : C.card = 1)
      have hA3 : 3 ≤ A.card := hl A (mem_singleton_self A)
      have hsub : A.powersetCard 2 ⊆ shadow 2 {A} := fun E hE =>
        mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, mem_singleton_self A, (mem_powersetCard.mp hE).1⟩
      have h3 : 3 ≤ (A.powersetCard 2).card := by
        rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hA3)
      have := card_le_card hsub; rw [card_singleton]; omega
    by_cases h2 : n = 2
    · obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp (by omega : C.card = 2)
      have hA3 : 3 ≤ A.card := hl A (mem_insert_self _ _)
      have hB3 : 3 ≤ B.card := hl B (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
        have hsub : B ⊆ A := fun i hi => by
          by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
        exact hAB.symm (hac B (mem_insert_of_mem (mem_singleton_self _)) A (mem_insert_self _ _) hsub))
      obtain ⟨hbB, hnbA⟩ := mem_sdiff.mp hb
      have hA_sh : A.powersetCard 2 ⊆ shadow 2 {A, B} := fun E hE =>
        mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, mem_insert_self _ _, (mem_powersetCard.mp hE).1⟩
      let bstars := (B.erase b).image fun i => ({b, i} : Finset α)
      have hbstars_sub : bstars ⊆ shadow 2 {A, B} := fun E hE => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
        exact mem_shadow.mpr ⟨card_pair (mem_erase.mp hi).1.symm, B, mem_insert_of_mem (mem_singleton_self _),
          insert_subset_iff.mpr ⟨hbB, singleton_subset_iff.mpr (mem_of_mem_erase hi)⟩⟩
      have hdisj : Disjoint (A.powersetCard 2) bstars := disjoint_left.mpr fun E h1 h2 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        exact hnbA ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
      have hA_c : 3 ≤ (A.powersetCard 2).card := by
        rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hA3)
      have hB_c : 2 ≤ bstars.card := by
        rw [card_image_of_injOn fun i1 hi1 i2 _ he => by
          have h1 : i1 ∈ ({b, i2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi1).1)]
        have := card_erase_add_one hbB; omega
      have hu := card_le_card (union_subset hA_sh hbstars_sub)
      rw [card_union_of_disjoint hdisj] at hu; rw [card_pair hAB]; omega
    by_cases h3 : n = 3
    · obtain ⟨x, _, hleaf⟩ := vc1_exists_leaf hv (by omega : 2 ≤ C.card)
      have hsp := shadow_two_split_card C x
      have hp := card_memberSubfamily_add_card_nonMemberSubfamily x C
      by_cases hM1 : (C.memberSubfamily x).card = 1
      · obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
        have hSm : S ∈ C.memberSubfamily x := hSeq ▸ mem_singleton_self S
        have hS2 : 2 ≤ S.card := by
          have := hl _ (mem_memberSubfamily.mp hSm).1
          rw [card_insert_of_notMem (mem_memberSubfamily.mp hSm).2] at this; omega
        have hUS : usedPoints (C.memberSubfamily x) = S := by rw [hSeq]; ext i; simp [mem_used]
        have hN4 := (ih 2 (by omega) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x))
          (hl.subfamily (omit_sub C x)) (by omega)).2 (by omega)
        have := card_le_card (subset_union_right :
          shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x))
        rw [hUS] at hsp; omega
      · have hN1 : (C.nonMemberSubfamily x).card = 1 := hleaf.resolve_left hM1
        obtain ⟨B, hBeq⟩ := card_eq_one.mp hN1
        have hBm : B ∈ C.nonMemberSubfamily x := hBeq ▸ mem_singleton_self B
        have hB3 : 3 ≤ B.card := hl B (mem_nonMemberSubfamily.mp hBm).1
        have hBsh : 3 ≤ (shadow 2 (C.nonMemberSubfamily x)).card := by
          have hsub : B.powersetCard 2 ⊆ shadow 2 (C.nonMemberSubfamily x) := fun E hE =>
            mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, B, hBm, (mem_powersetCard.mp hE).1⟩
          have h3c : 3 ≤ (B.powersetCard 2).card := by
            rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hB3)
          exact h3c.trans (card_le_card hsub)
        have hM2 : (C.memberSubfamily x).card = 2 := by omega
        obtain ⟨S1, S2, hS12, hMeq⟩ := card_eq_two.mp hM2
        have hS1_ge2 : 2 ≤ S1.card := link_min hl x S1 (hMeq.symm ▸ mem_insert_self _ _)
        obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
          have hsub : S2 ⊆ S1 := fun i hi => by
            by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
          exact hS12.symm (link_ac hac x S2 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
            S1 (hMeq.symm ▸ mem_insert_self _ _) hsub))
        obtain ⟨hbS2, hnbS1⟩ := mem_sdiff.mp hb
        have hU3 : 3 ≤ (usedPoints (C.memberSubfamily x)).card := by
          have hsub : insert b S1 ⊆ usedPoints (C.memberSubfamily x) :=
            insert_subset_iff.mpr ⟨in_used (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)) hbS2,
              in_used (hMeq.symm ▸ mem_insert_self _ _)⟩
          have := card_le_card hsub; rw [card_insert_of_notMem hnbS1] at this; omega
        have := card_le_card (subset_union_right :
          shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x))
        omega
    by_cases h4 : n = 4
    · rcases vc1_large2_four_max hac hv hl (by omega) with h8 | ⟨Q, hQ4, hCeq, _⟩
      · exact ⟨by omega, fun h => (h (by omega)).elim⟩
      · have h6 : 6 ≤ (shadow 2 C).card := by
          have hsub : Q.powersetCard 2 ⊆ shadow 2 C := fun E hE => by
            obtain ⟨hEQ, hEc2⟩ := mem_powersetCard.mp hE
            obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (Q \ E).card by rw [card_sdiff_of_subset hEQ, hQ4, hEc2]; omega)
            obtain ⟨hqQ, hnqE⟩ := mem_sdiff.mp hq
            exact mem_shadow.mpr ⟨hEc2, insert q E, hCeq.symm ▸ mem_powersetCard.mpr
              ⟨insert_subset_iff.mpr ⟨hqQ, hEQ⟩, by rw [card_insert_of_notMem hnqE, hEc2]⟩, subset_insert _ _⟩
          have h6c : (Q.powersetCard 2).card = 6 := by rw [card_powersetCard, hQ4]; decide
          exact h6c ▸ card_le_card hsub
        exact ⟨by omega, fun h => (h (by omega)).elim⟩
    · -- Inductive step `5 ≤ n`: prove `2 * C.card ≤ (shadow 2 C).card`!
      have hn5 : 5 ≤ n := by omega
      have hmain : 2 * C.card ≤ (shadow 2 C).card := by
        obtain ⟨x, _, hleaf⟩ := vc1_exists_leaf hv (by omega : 2 ≤ C.card)
        have hsp := shadow_two_split_card C x
        have hp := card_memberSubfamily_add_card_nonMemberSubfamily x C
        by_cases hM1 : (C.memberSubfamily x).card = 1
        · obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
          have hSm : S ∈ C.memberSubfamily x := hSeq ▸ mem_singleton_self S
          obtain ⟨hxSC, hnxS⟩ := mem_memberSubfamily.mp hSm
          have hS2 : 2 ≤ S.card := by
            have := hl (insert x S) hxSC
            rw [card_insert_of_notMem hnxS] at this; omega
          have hUS : usedPoints (C.memberSubfamily x) = S := by rw [hSeq]; ext i; simp [mem_used]
          set N := C.nonMemberSubfamily x
          have hN_ac : IsAC N := hac.subfamily (omit_sub C x)
          have hN_vc : N.vcDim ≤ 1 := subfamily_vc hv (omit_sub C x)
          have hN_l2 : Large 2 N := hl.subfamily (omit_sub C x)
          have hN_card : N.card = n - 1 := by omega
          have hN_sh : 2 * N.card ≤ (shadow 2 N).card := by
            by_cases hn5_eq : n = 5
            · rcases vc1_large2_four_max hN_ac hN_vc hN_l2 (by omega) with h8 | ⟨_, _, _, hmax⟩
              · omega
              · exfalso
                have hAnN : insert x S ∉ N := fun hm => (mem_nonMemberSubfamily.mp hm).2 (mem_insert_self _ _)
                have hins_sub : insert (insert x S) N ⊆ C := insert_subset_iff.mpr ⟨hxSC, omit_sub C x⟩
                exact hmax (insert x S) hAnN (hac.subfamily hins_sub) (subfamily_vc hv hins_sub)
            · exact (ih (n - 1) (by omega) hN_ac hN_vc hN_l2 hN_card).2 (by omega)
          have := card_le_card (subset_union_right :
            shadow 2 N ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 N)
          rw [hUS] at hsp; omega
        · have hN1 : (C.nonMemberSubfamily x).card = 1 := hleaf.resolve_left hM1
          set M := C.memberSubfamily x
          obtain ⟨B, hBeq⟩ := card_eq_one.mp hN1
          have hBm : B ∈ C.nonMemberSubfamily x := hBeq ▸ mem_singleton_self B
          have hB3 : 3 ≤ B.card := hl B (mem_nonMemberSubfamily.mp hBm).1
          have hBsh_eq : shadow 2 (C.nonMemberSubfamily x) = B.powersetCard 2 := by
            rw [hBeq]; ext E; simp only [mem_shadow, mem_singleton, mem_powersetCard]
            exact ⟨fun ⟨hEc, A, hAB, hEA⟩ => ⟨hAB ▸ hEA, hEc⟩, fun ⟨hEB, hEc⟩ => ⟨hEc, B, rfl, hEB⟩⟩
          rw [hBsh_eq] at hsp
          have hM_card : M.card = n - 1 := by omega
          rcases vc1_large1_used_add_shadow (n - 1) (by omega) (M := M) (link_ac hac x) (member_vc_v1 hv x)
              (link_min hl x) hM_card with hge | ⟨heq, htf⟩
          · have := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ B.powersetCard 2)
            omega
          · have hnot : ¬ B.powersetCard 2 ⊆ shadow 2 M := htf B hB3
            obtain ⟨E, hEB, hEnM⟩ : ∃ E ∈ B.powersetCard 2, E ∉ shadow 2 M := by
              by_contra! hall; exact hnot hall
            have hsub : insert E (shadow 2 M) ⊆ shadow 2 M ∪ B.powersetCard 2 :=
              insert_subset_iff.mpr ⟨mem_union_right _ hEB, subset_union_left⟩
            have hc := card_le_card hsub
            rw [card_insert_of_notMem hEnM] at hc
            omega
      exact ⟨by omega, fun _ => hmain⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.vc1_nonempty_sets_card_le_used
#print axioms VCShadow.Sections.vc1_large1_used_add_shadow
#print axioms VCShadow.Sections.vc1_large2_four_max
#print axioms VCShadow.Sections.vc1_large2_shadow_ge_double
