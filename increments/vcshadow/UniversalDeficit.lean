import LinkBudget
import FiveShatter

/-!
# Universal shattered-pair deficits and nonedge bounds for VC-2 antichains

All theorems in this file hold on arbitrary ground set sizes `n` with no
graph-link restriction.

1. (`vc2_ac_shat_deficit_le`) For **every** finite VC-2 antichain `A`, writing
   `shat1 A = {y ∈ usedPoints A | A.Shatters {y}}`, if `2 ≤ A.card` and
   `(shat1 A).card + 1 ≤ A.card`, then
   `A.card + 3 ≤ (shat1 A).card + (shatteredPairs A).card`.
2. (`vc2_ac_shat_deficit_le_four`) If moreover `(shat1 A).card + 2 ≤ A.card`,
   then `A.card + 4 ≤ (shat1 A).card + (shatteredPairs A).card`.
3. (`nonedge_endpoint_degree_le_sub_four`, `nonedge_endpoint_degree_le_sub_five`)
   For **every** gap-one VC-2 antichain `F` (`Large 2 F`, `|shadow 2 F| ≤ |F| + 1`)
   on arbitrary `n = (usedPoints F).card` points and any nonedge `u ≁ v` whose
   endpoints are non-deletable (`|nbr u F| + 1 ≤ |F_u|` and `|nbr v F| + 1 ≤ |F_v|`),
   we have `|nbr u F| + 4 ≤ n` and `|nbr v F| + 4 ≤ n` (with no graph assumption
   on the links), and `|nbr v F| + 5 ≤ n` whenever `|nbr u F| + 2 ≤ |F_u|`.
4. (`nonedge_triple_disjoint_deficit`, `nonedge_rest_deficit_ge_five`,
   `nonedge_rest_small_or_s1_ge_eight`) Writing `A = F.memberSubfamily u`,
   `B = F.memberSubfamily v`, and `C = (F.nonMemberSubfamily u).nonMemberSubfamily v`,
   the shattered pair sets of `A`, `B`, `C` are pairwise disjoint subsets of
   `shadow 2 (cut u v F)`. Consequently, at every non-deletable nonedge of a
   gap-one VC-2 antichain on arbitrary support size `n`,
   `(shatteredPairs C).card + 5 ≤ C.card` (and `+ 6` if `|nbr u F| + 2 ≤ |F_u|`,
   `+ 7` if both), forcing either `C.card ≤ (shat1 C).card` or `8 ≤ (shat1 C).card`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

/-- Coordinates shattered as singletons by `A`. -/
def shat1 (A : Finset (Finset α)) : Finset α :=
  (usedPoints A).filter fun y => A.Shatters {y}

theorem mem_shat1 {A : Finset (Finset α)} {y : α} :
    y ∈ shat1 A ↔ A.Shatters {y} := by
  unfold shat1
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨B, hB, hEq⟩ := h (Subset.rfl : ({y} : Finset α) ⊆ {y})
  have hyB : y ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
  exact in_used hB hyB

private theorem member_vc {A : Finset (Finset α)} {d : ℕ} (hv : A.vcDim ≤ d) (x : α) :
    (A.memberSubfamily x).vcDim ≤ d :=
  subfamily_vc (project_vc hv x) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩

theorem shat1_subset_used (A : Finset (Finset α)) : shat1 A ⊆ usedPoints A :=
  filter_subset _ _

theorem pair_subset_shat1 {A : Finset (Finset α)} {E : Finset α}
    (hE : E ∈ shatteredPairs A) : E ⊆ shat1 A := by
  intro y hyE
  rw [mem_shat1]
  have hsh := mem_shatterer.mp (mem_filter.mp hE).1
  intro S hSy
  obtain ⟨B, hBA, hBE⟩ := hsh (hSy.trans (singleton_subset_iff.mpr hyE))
  refine ⟨B, hBA, ?_⟩
  ext z; simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨rfl, hzB⟩
    have : z ∈ E ∩ B := mem_inter.mpr ⟨hyE, hzB⟩
    rwa [hBE] at this
  · intro hzS
    have hzB : z ∈ B := (mem_inter.mp (hBE.symm ▸ hzS)).2
    exact ⟨mem_singleton.mp (hSy hzS), hzB⟩

theorem pajor_vc2 [Fintype α] {A : Finset (Finset α)} (hv : A.vcDim ≤ 2) :
    A.card ≤ 1 + (shat1 A).card + (shatteredPairs A).card := by
  have hsub : A.shatterer ⊆ insert ∅ ((shat1 A).image fun y => ({y} : Finset α)) ∪ shatteredPairs A := by
    intro S hS
    have hsh := mem_shatterer.mp hS
    have hc := hsh.card_le_vcDim.trans hv
    by_cases h2 : S.card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hS, h2⟩)
    · apply mem_union_left
      by_cases h1 : S.card = 1
      · obtain ⟨y, rfl⟩ := card_eq_one.mp h1
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_shat1.mpr hsh))
      · have h0 : S.card = 0 := by omega
        exact mem_insert.mpr (Or.inl (card_eq_zero.mp h0))
  have h1 := (card_le_card_shatterer A).trans (card_le_card hsub)
  have h2 := card_union_le (insert ∅ ((shat1 A).image fun y => ({y} : Finset α))) (shatteredPairs A)
  have h3 := card_insert_le (∅ : Finset α) ((shat1 A).image fun y => ({y} : Finset α))
  have h4 := card_image_le (s := shat1 A) (f := fun y => ({y} : Finset α))
  omega

private theorem agree_off_shat1 {A : Finset (Finset α)} {B C : Finset α}
    (hB : B ∈ A) (hC : C ∈ A) {y : α} (hny : y ∉ shat1 A) :
    y ∈ B ↔ y ∈ C := by
  constructor
  · intro hyB
    by_contra hnyC
    apply hny
    rw [mem_shat1]
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨C, hC, by ext z; simp [hnyC]⟩
    · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hne)
      rw [hSy]
      exact ⟨B, hB, by ext z; simp [hyB]⟩
  · intro hyC
    by_contra hnyB
    apply hny
    rw [mem_shat1]
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨B, hB, by ext z; simp [hnyB]⟩
    · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hne)
      rw [hSy]
      exact ⟨C, hC, by ext z; simp [hyC]⟩

private theorem restrict_shat1_props {A : Finset (Finset α)} (hac : IsAC A) :
    let S1 := shat1 A
    let A' := A.image fun B => B ∩ S1
    A'.card = A.card ∧ IsAC A' ∧ (∀ B ∈ A', B ⊆ S1) ∧
    (shatteredPairs A').card ≤ (shatteredPairs A).card := by
  intro S1 A'
  have hsub_iff : ∀ B ∈ A, ∀ C ∈ A, B ∩ S1 ⊆ C ∩ S1 → B ⊆ C := by
    intro B hB C hC hsub y hyB
    by_cases hyS : y ∈ S1
    · exact (mem_inter.mp (hsub (mem_inter.mpr ⟨hyB, hyS⟩))).1
    · exact (agree_off_shat1 hB hC hyS).mp hyB
  have hinj : Set.InjOn (fun B => B ∩ S1) (A : Set (Finset α)) := by
    intro B hB C hC heq
    exact Subset.antisymm (hsub_iff B hB C hC heq.subset) (hsub_iff C hC B hB heq.symm.subset)
  have hcard : A'.card = A.card := card_image_of_injOn hinj
  have hac' : IsAC A' := by
    intro X hX Y hY hXY
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hY
    rw [hac B hB C hC (hsub_iff B hB C hC hXY)]
  have hsubS1 : ∀ B ∈ A', B ⊆ S1 := by
    intro B hB
    obtain ⟨X, _, rfl⟩ := mem_image.mp hB
    exact inter_subset_right
  have hsh_sub : shatteredPairs A' ⊆ shatteredPairs A := by
    intro E hE
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hES1 : E ⊆ S1 := by
      obtain ⟨X, hX, hEX⟩ := (mem_shatterer.mp hsh).exists_superset
      exact hEX.trans (hsubS1 X hX)
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun T hTE => ?_, hEc⟩
    obtain ⟨X, hX, hEq⟩ := mem_shatterer.mp hsh hTE
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    refine ⟨B, hB, ?_⟩
    rw [← hEq]
    ext z; simp only [mem_inter]
    exact ⟨fun ⟨hzE, hzB⟩ => ⟨hzE, ⟨hzB, hES1 hzE⟩⟩, fun ⟨hzE, ⟨hzB, _⟩⟩ => ⟨hzE, hzB⟩⟩
  exact ⟨hcard, hac', hsubS1, card_le_card hsh_sub⟩

private theorem four_ac_no_singleton {A : Finset (Finset α)} {Q : Finset α}
    (hac : IsAC A) (hsub : ∀ B ∈ A, B ⊆ Q) (hQ : Q.card = 4) (h5 : 5 ≤ A.card) :
    ∀ B ∈ A, B.card ≠ 1 := by
  intro B hB hB1
  obtain ⟨a, rfl⟩ := card_eq_one.mp hB1
  have haQ : a ∈ Q := hsub {a} hB (mem_singleton_self a)
  let A1 := A.erase {a}
  have hA1_used : usedPoints A1 ⊆ Q.erase a := by
    intro i hi
    obtain ⟨C, hC, hiC⟩ := mem_used.mp hi
    obtain ⟨hne, hCA⟩ := mem_erase.mp hC
    refine mem_erase.mpr ⟨fun he => ?_, hsub C hCA hiC⟩
    have hsubC : ({a} : Finset α) ⊆ C := singleton_subset_iff.mpr (he ▸ hiC)
    exact hne (hac {a} hB C hCA hsubC).symm
  have hsp := (ac_sperner (hac.subfamily (erase_subset _ _))).trans
    ((Nat.choose_le_choose _ (card_le_card hA1_used)).trans (Nat.choose_le_middle _ _))
  have hQa : (Q.erase a).card = 3 := by have := card_erase_add_one haQ; omega
  rw [hQa] at hsp
  have h1 : Nat.choose 3 (3 / 2) = 3 := by decide
  change A1.card ≤ Nat.choose 3 (3 / 2) at hsp
  have h2 := card_erase_add_one hB
  change A1.card + 1 = A.card at h2
  omega

private theorem four_ac_shat_ge {A : Finset (Finset α)} {Q : Finset α}
    (hac : IsAC A) (hsub : ∀ B ∈ A, B ⊆ Q) (hQ : Q.card = 4) (h5 : 5 ≤ A.card) :
    2 * A.card ≤ (shatteredPairs A).card + 6 := by
  have hA_pairs : A ⊆ Q.powersetCard 2 := by
    intro B hB
    have hBQ := hsub B hB
    have hBc_le : B.card ≤ 4 := hQ ▸ card_le_card hBQ
    have hne0 : B.card ≠ 0 := by
      intro h0
      have hBe : B = ∅ := card_eq_zero.mp h0
      have hsub1 : A ⊆ {B} := fun C hC => mem_singleton.mpr (hac B hB C hC (hBe ▸ empty_subset C)).symm
      have := (card_le_card hsub1).trans_eq (card_singleton B)
      omega
    have hne4 : B.card ≠ 4 := by
      intro h4
      have hBQeq : B = Q := eq_of_subset_of_card_le hBQ (by omega)
      have hsub1 : A ⊆ {B} := fun C hC => mem_singleton.mpr (hac C hC B hB (hBQeq ▸ hsub C hC))
      have := (card_le_card hsub1).trans_eq (card_singleton B)
      omega
    have hne1 : B.card ≠ 1 := four_ac_no_singleton hac hsub hQ h5 B hB
    have hne3 : B.card ≠ 3 := by
      intro h3
      let Ac := A.image fun X => Q \ X
      have hinj : Set.InjOn (fun X => Q \ X) (A : Set (Finset α)) := by
        intro X hX Y hY heq
        have h := congrArg (fun Z => Q \ Z) heq
        dsimp only at h
        rwa [Finset.sdiff_sdiff_eq_self (hsub X hX), Finset.sdiff_sdiff_eq_self (hsub Y hY)] at h
      have hac_c : IsAC Ac := by
        intro X hX Y hY hXY
        obtain ⟨X0, hX0, rfl⟩ := mem_image.mp hX
        obtain ⟨Y0, hY0, rfl⟩ := mem_image.mp hY
        have hYX : Y0 ⊆ X0 := by
          intro i hiY
          by_contra hniX
          have hiQY : i ∈ Q \ Y0 := hXY (mem_sdiff.mpr ⟨hsub Y0 hY0 hiY, hniX⟩)
          exact (mem_sdiff.mp hiQY).2 hiY
        rw [hac Y0 hY0 X0 hX0 hYX]
      have hsub_c : ∀ X ∈ Ac, X ⊆ Q := by
        intro X hX; obtain ⟨_, _, rfl⟩ := mem_image.mp hX; exact sdiff_subset
      have hcard_c : Ac.card = A.card := card_image_of_injOn hinj
      exact four_ac_no_singleton hac_c hsub_c hQ (by omega) (Q \ B) (mem_image_of_mem _ hB)
        (by rw [card_sdiff_of_subset hBQ, hQ, h3])
    exact mem_powersetCard.mpr ⟨hBQ, by omega⟩
  let good := A.filter fun E => Q \ E ∈ A
  let bad := A.filter fun E => Q \ E ∉ A
  have hpart : good.card + bad.card = A.card := card_filter_add_card_filter_not _
  have hgood_sub : good ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hEA, hcomp⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨mem_shatterer.mpr (dense_shatters hA_pairs hQ h5 hEA hcomp),
      (mem_powersetCard.mp (hA_pairs hEA)).2⟩
  have hbad_img : bad.image (fun E => Q \ E) ⊆ Q.powersetCard 2 \ A := fun S hS => by
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hS
    obtain ⟨hEA, hnc⟩ := mem_filter.mp hE
    obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp (hA_pairs hEA)
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hEQ, hQ, hEc]⟩, hnc⟩
  have hinj_bad : Set.InjOn (fun E => Q \ E) (bad : Set (Finset α)) := by
    intro X hX Y hY heq
    have hXQ := (mem_powersetCard.mp (hA_pairs (mem_filter.mp hX).1)).1
    have hYQ := (mem_powersetCard.mp (hA_pairs (mem_filter.mp hY).1)).1
    have h := congrArg (fun Z => Q \ Z) heq
    dsimp only at h
    rwa [Finset.sdiff_sdiff_eq_self hXQ, Finset.sdiff_sdiff_eq_self hYQ] at h
  have hbad_le : bad.card ≤ (Q.powersetCard 2 \ A).card := by
    rw [← card_image_of_injOn hinj_bad]; exact card_le_card hbad_img
  have hdiff := card_sdiff_add_card_eq_card hA_pairs
  rw [card_powersetCard, hQ, show Nat.choose 4 2 = 6 by decide] at hdiff
  have hgood_le := card_le_card hgood_sub
  omega

private theorem sum_deg_shat1 (A : Finset (Finset α)) :
    ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card =
      2 * (shatteredPairs A).card := by
  let S1 := shat1 A
  have hsub : ∀ E ∈ shatteredPairs A, E ⊆ S1 := fun E hE => pair_subset_shat1 hE
  calc ∑ x ∈ S1, ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
      = ∑ x ∈ S1, ((shatteredPairs A).filter fun E => x ∈ E).card := by
        refine sum_congr rfl fun x _ => ?_
        have hi : Set.InjOn (fun i => ({x, i} : Finset α))
            ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A) := by
          intro i hi j _ he
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          dsimp only at he
          have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        rw [← card_image_of_injOn hi]
        congr 1; ext E; simp only [mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨i, ⟨⟨_, _⟩, hE⟩, rfl⟩; exact ⟨hE, mem_insert_self _ _⟩
        · rintro ⟨hE, hxE⟩
          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE; have := (mem_filter.mp hE).2; omega)
          have hmem : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
          have hix : i ≠ x := (mem_erase.mp hmem).1
          have hiE : i ∈ E := mem_of_mem_erase hmem
          have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
          exact ⟨i, ⟨⟨hix, hsub E hE hiE⟩, hEq ▸ hE⟩, hEq⟩
    _ = ∑ E ∈ shatteredPairs A, (S1.filter fun x => x ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ E ∈ shatteredPairs A, 2 := by
        refine sum_congr rfl fun E hE => ?_
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub E hE), (mem_filter.mp hE).2]
    _ = 2 * (shatteredPairs A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem split_shat1_and_pairs {A : Finset (Finset α)} (hv : A.vcDim ≤ 2)
    {x : α} (hx : x ∈ shat1 A) :
    let M := A.memberSubfamily x
    let N := A.nonMemberSubfamily x
    let S1 := shat1 A
    let dx := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
    shat1 M ⊆ S1.erase x ∧ shat1 N ⊆ S1.erase x ∧
    (shat1 M).card + (shat1 N).card ≤ (S1.erase x).card + dx ∧
    (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs A).card ∧
    M.card + N.card = A.card ∧ 1 ≤ M.card ∧ 1 ≤ N.card := by
  intro M N S1 dx
  have hM_sub : shat1 M ⊆ S1.erase x := by
    intro y hy
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBM, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      have hyB : y ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
      exact (mem_memberSubfamily.mp hBM).2 hyB
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBM, hEq⟩ := hsh hS
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hzy, hz⟩ => ⟨hzy, hz.resolve_left (fun h => hynx (hzy.symm.trans h))⟩,
      fun ⟨hzy, hz⟩ => ⟨hzy, Or.inr hz⟩⟩
  have hN_sub : shat1 N ⊆ S1.erase x := by
    intro y hy
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBN, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      have hyB : y ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
      exact (mem_nonMemberSubfamily.mp hBN).2 hyB
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBN, hEq⟩ := hsh hS
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have hinter_sub : shat1 M ∩ shat1 N ⊆ (S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A := by
    intro y hy
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hyE := hM_sub hyM
    have hne : x ≠ y := (mem_erase.mp hyE).1.symm
    exact mem_filter.mpr ⟨hyE, mem_filter.mpr ⟨mem_shatterer.mpr
      (pair_shatters_of_split hne (mem_shat1.mp hyM) (mem_shat1.mp hyN)), card_pair hne⟩⟩
  have hs1_sum : (shat1 M).card + (shat1 N).card ≤ (S1.erase x).card + dx := by
    have hu := card_union_add_card_inter (shat1 M) (shat1 N)
    have h1 := card_le_card (union_subset hM_sub hN_sub)
    have h2 := card_le_card hinter_sub
    omega
  have hshM_sub : shatteredPairs M ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hnxE : x ∉ E := fun hxE => by
      have hxM := pair_subset_shat1 hE hxE
      exact (mem_erase.mp (hM_sub hxM)).1 rfl
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnxE (h ▸ hzE))⟩,
      fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
  have hshN_sub : shatteredPairs N ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  let Dx := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).image
    fun i => ({x, i} : Finset α)
  have hDx_card : Dx.card = dx := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_erase.mp (mem_filter.mp hi).1).1
    have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hDx_sub : Dx ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
  have hdisj_MN : Disjoint (shatteredPairs M) (shatteredPairs N) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1) (mem_shatterer.mp (mem_filter.mp h2).1)
  have hdisj_MD : Disjoint (shatteredPairs M) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    exact (mem_erase.mp (hM_sub (pair_subset_shat1 h1 (mem_insert_self _ _)))).1 rfl
  have hdisj_ND : Disjoint (shatteredPairs N) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    exact (mem_erase.mp (hN_sub (pair_subset_shat1 h1 (mem_insert_self _ _)))).1 rfl
  have hsh_sum : (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs A).card := by
    have h1 := card_le_card (union_subset (union_subset hshM_sub hshN_sub) hDx_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_MD, hdisj_ND⟩),
      card_union_of_disjoint hdisj_MN, hDx_card] at h1
    exact h1
  have hpart : M.card + N.card = A.card := card_memberSubfamily_add_card_nonMemberSubfamily x A
  have hM_pos : 1 ≤ M.card := by
    obtain ⟨B, hBA, hEq⟩ := (mem_shat1.mp hx) (Subset.rfl : ({x} : Finset α) ⊆ {x})
    have hxB : x ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
    exact card_pos.mpr ⟨B.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩⟩
  have hN_pos : 1 ≤ N.card := by
    obtain ⟨B, hBA, hEq⟩ := (mem_shat1.mp hx) (empty_subset {x})
    have hnxB : x ∉ B := fun hxB => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxB⟩)
    exact card_pos.mpr ⟨B, mem_nonMemberSubfamily.mpr ⟨hBA, hnxB⟩⟩
  exact ⟨hM_sub, hN_sub, hs1_sum, hsh_sum, hpart, hM_pos, hN_pos⟩

/-- Universal shattered-pair deficit for every VC-2 antichain on arbitrary ground sets:
whenever `2 ≤ |A|` and `|shat1 A| + 1 ≤ |A|`, we have `|A| + 3 ≤ |shat1 A| + |shatteredPairs A|`. -/
theorem vc2_ac_shat_deficit_le [Fintype α] :
    ∀ k : ℕ, ∀ {A : Finset (Finset α)},
      IsAC A → A.vcDim ≤ 2 → (shat1 A).card = k → 2 ≤ A.card → k + 1 ≤ A.card →
      A.card + 3 ≤ k + (shatteredPairs A).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hac hv hk hA2 hAgt
    by_cases hk4 : k ≤ 4
    · obtain ⟨hcard, hac', hsubS1, hsh_le⟩ := restrict_shat1_props hac
      have hsp := ac_card_le_shatter_sperner hac Subset.rfl
      have hsp' : A.card ≤ k.choose (k / 2) := by
        change A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) at hsp
        rwa [hk] at hsp
      have hk_eq4 : k = 4 := by
        by_contra hne4
        have hlt : k ≤ 3 := by omega
        interval_cases k <;> norm_num [Nat.choose] at hsp' <;> omega
      have h4 := four_ac_shat_ge hac' hsubS1 (by omega) (by omega)
      omega
    · have hk5 : 5 ≤ k := by omega
      by_cases hex : ∃ x ∈ shat1 A,
          (2 ≤ (A.memberSubfamily x).card ∧ (shat1 (A.memberSubfamily x)).card + 1 ≤ (A.memberSubfamily x).card) ∨
          (2 ≤ (A.nonMemberSubfamily x).card ∧ (shat1 (A.nonMemberSubfamily x)).card + 1 ≤ (A.nonMemberSubfamily x).card)
      · obtain ⟨x, hx, hside⟩ := hex
        obtain ⟨hMs, hNs, hs1_sum, hsh_sum, hpart, _, _⟩ := split_shat1_and_pairs hv hx
        have herase : ((shat1 A).erase x).card = k - 1 := by
          have := card_erase_add_one hx; omega
        rcases hside with ⟨hM2, hMgt⟩ | ⟨hN2, hNgt⟩
        · have hMk : (shat1 (A.memberSubfamily x)).card < k := by
            have := card_le_card hMs; omega
          have hIH := ih _ hMk (link_ac hac x) (member_vc hv x) rfl hM2 hMgt
          have hPaj := pajor_vc2 (subfamily_vc hv (omit_sub A x))
          omega
        · have hNk : (shat1 (A.nonMemberSubfamily x)).card < k := by
            have := card_le_card hNs; omega
          have hIH := ih _ hNk (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hNgt
          have hPaj := pajor_vc2 (member_vc hv x)
          omega
      · push Not at hex
        have hdeg : ∀ x ∈ shat1 A,
            A.card - k + 1 ≤ (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := by
          intro x hx
          obtain ⟨hMs, hNs, hs1_sum, _, hpart, hMpos, hNpos⟩ := split_shat1_and_pairs hv hx
          obtain ⟨hMle, hNle⟩ := hex x hx
          have herase : ((shat1 A).erase x).card = k - 1 := by
            have := card_erase_add_one hx; omega
          have hM_le_s1 : (A.memberSubfamily x).card ≤ (shat1 (A.memberSubfamily x)).card := by
            by_cases hM2 : 2 ≤ (A.memberSubfamily x).card
            · exact Nat.lt_succ_iff.mp (hMle hM2)
            · exfalso
              have hM1 : (A.memberSubfamily x).card = 1 := by omega
              have hN2 : 2 ≤ (A.nonMemberSubfamily x).card := by omega
              have hN_le : (A.nonMemberSubfamily x).card ≤ (shat1 (A.nonMemberSubfamily x)).card :=
                Nat.lt_succ_iff.mp (hNle hN2)
              have hNs_le : (shat1 (A.nonMemberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hNs; omega
              omega
          have hN_le_s1 : (A.nonMemberSubfamily x).card ≤ (shat1 (A.nonMemberSubfamily x)).card := by
            by_cases hN2 : 2 ≤ (A.nonMemberSubfamily x).card
            · exact Nat.lt_succ_iff.mp (hNle hN2)
            · exfalso
              have hN1 : (A.nonMemberSubfamily x).card = 1 := by omega
              have hM2 : 2 ≤ (A.memberSubfamily x).card := by omega
              have hM_le : (A.memberSubfamily x).card ≤ (shat1 (A.memberSubfamily x)).card :=
                Nat.lt_succ_iff.mp (hMle hM2)
              have hMs_le : (shat1 (A.memberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hMs; omega
              omega
          omega
        have hsum_lb : k * (A.card - k + 1) ≤ 2 * (shatteredPairs A).card := by
          calc k * (A.card - k + 1)
              = ∑ _x ∈ shat1 A, (A.card - k + 1) := by rw [sum_const, hk, smul_eq_mul]
            _ ≤ ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card :=
                sum_le_sum hdeg
            _ = 2 * (shatteredPairs A).card := sum_deg_shat1 A
        have ht : 1 ≤ A.card - k := by omega
        have hmul : 2 * (A.card - k + 3) ≤ k * (A.card - k + 1) := by
          have h1 : 5 * (A.card - k + 1) ≤ k * (A.card - k + 1) := Nat.mul_le_mul_right _ hk5
          omega
        omega

/-- Sharp second-tier universal deficit for VC-2 antichains:
whenever `2 ≤ |A|` and `|shat1 A| + 2 ≤ |A|`, we have `|A| + 4 ≤ |shat1 A| + |shatteredPairs A|`. -/
theorem vc2_ac_shat_deficit_le_four [Fintype α] :
    ∀ k : ℕ, ∀ {A : Finset (Finset α)},
      IsAC A → A.vcDim ≤ 2 → (shat1 A).card = k → 2 ≤ A.card → k + 2 ≤ A.card →
      A.card + 4 ≤ k + (shatteredPairs A).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hac hv hk hA2 hAgt
    by_cases hk4 : k ≤ 4
    · obtain ⟨hcard, hac', hsubS1, hsh_le⟩ := restrict_shat1_props hac
      have hsp : A.card ≤ k.choose (k / 2) := by
        have h := ac_card_le_shatter_sperner hac Subset.rfl
        change A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) at h
        rwa [hk] at h
      have hk_eq4 : k = 4 := by
        by_contra hne4
        have hlt : k ≤ 3 := by omega
        interval_cases k <;> norm_num [Nat.choose] at hsp <;> omega
      have h4 := four_ac_shat_ge hac' hsubS1 (by omega) (by omega)
      omega
    · have hk5 : 5 ≤ k := by omega
      by_cases hex : ∃ x ∈ shat1 A,
          (2 ≤ (A.memberSubfamily x).card ∧ (shat1 (A.memberSubfamily x)).card + 1 ≤ (A.memberSubfamily x).card) ∨
          (2 ≤ (A.nonMemberSubfamily x).card ∧ (shat1 (A.nonMemberSubfamily x)).card + 1 ≤ (A.nonMemberSubfamily x).card)
      · obtain ⟨x, hx, hside⟩ := hex
        obtain ⟨hMs, hNs, hs1_sum, hsh_sum, hpart, hMpos, hNpos⟩ := split_shat1_and_pairs hv hx
        have herase : ((shat1 A).erase x).card = k - 1 := by
          have := card_erase_add_one hx; omega
        have hMk : (shat1 (A.memberSubfamily x)).card < k := by have := card_le_card hMs; omega
        have hNk : (shat1 (A.nonMemberSubfamily x)).card < k := by have := card_le_card hNs; omega
        rcases hside with ⟨hM2, hMgt⟩ | ⟨hN2, hNgt⟩
        · by_cases hMgt2 : (shat1 (A.memberSubfamily x)).card + 2 ≤ (A.memberSubfamily x).card
          · have hIH := ih _ hMk (link_ac hac x) (member_vc hv x) rfl hM2 hMgt2
            have hPaj := pajor_vc2 (subfamily_vc hv (omit_sub A x))
            omega
          · have hMeq : (A.memberSubfamily x).card = (shat1 (A.memberSubfamily x)).card + 1 := by omega
            have hN_ge2 : 2 ≤ (A.nonMemberSubfamily x).card := by omega
            have hM3 := vc2_ac_shat_deficit_le _ (link_ac hac x) (member_vc hv x) rfl hM2 hMgt
            by_cases hNgt1 : (shat1 (A.nonMemberSubfamily x)).card + 1 ≤ (A.nonMemberSubfamily x).card
            · have hN3 := vc2_ac_shat_deficit_le _ (hac.subfamily (omit_sub A x))
                (subfamily_vc hv (omit_sub A x)) rfl hN_ge2 hNgt1
              omega
            · omega
        · by_cases hNgt2 : (shat1 (A.nonMemberSubfamily x)).card + 2 ≤ (A.nonMemberSubfamily x).card
          · have hIH := ih _ hNk (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hNgt2
            have hPaj := pajor_vc2 (member_vc hv x)
            omega
          · have hNeq : (A.nonMemberSubfamily x).card = (shat1 (A.nonMemberSubfamily x)).card + 1 := by omega
            have hM_ge2 : 2 ≤ (A.memberSubfamily x).card := by omega
            have hN3 := vc2_ac_shat_deficit_le _ (hac.subfamily (omit_sub A x))
              (subfamily_vc hv (omit_sub A x)) rfl hN2 hNgt
            by_cases hMgt1 : (shat1 (A.memberSubfamily x)).card + 1 ≤ (A.memberSubfamily x).card
            · have hM3 := vc2_ac_shat_deficit_le _ (link_ac hac x) (member_vc hv x) rfl hM_ge2 hMgt1
              omega
            · omega
      · push Not at hex
        have hdeg : ∀ x ∈ shat1 A,
            A.card - k + 1 ≤ (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := by
          intro x hx
          obtain ⟨hMs, hNs, hs1_sum, _, hpart, hMpos, hNpos⟩ := split_shat1_and_pairs hv hx
          obtain ⟨hMle, hNle⟩ := hex x hx
          have herase : ((shat1 A).erase x).card = k - 1 := by
            have := card_erase_add_one hx; omega
          have hM_le_s1 : (A.memberSubfamily x).card ≤ (shat1 (A.memberSubfamily x)).card := by
            by_cases hM2 : 2 ≤ (A.memberSubfamily x).card
            · exact Nat.lt_succ_iff.mp (hMle hM2)
            · exfalso
              have hN2 : 2 ≤ (A.nonMemberSubfamily x).card := by omega
              have hN_le := Nat.lt_succ_iff.mp (hNle hN2)
              have hNs_le : (shat1 (A.nonMemberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hNs; omega
              omega
          have hN_le_s1 : (A.nonMemberSubfamily x).card ≤ (shat1 (A.nonMemberSubfamily x)).card := by
            by_cases hN2 : 2 ≤ (A.nonMemberSubfamily x).card
            · exact Nat.lt_succ_iff.mp (hNle hN2)
            · exfalso
              have hM2 : 2 ≤ (A.memberSubfamily x).card := by omega
              have hM_le := Nat.lt_succ_iff.mp (hMle hM2)
              have hMs_le : (shat1 (A.memberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hMs; omega
              omega
          omega
        have hsum_lb : k * (A.card - k + 1) ≤ 2 * (shatteredPairs A).card := by
          calc k * (A.card - k + 1)
              = ∑ _x ∈ shat1 A, (A.card - k + 1) := by rw [sum_const, hk, smul_eq_mul]
            _ ≤ ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card :=
                sum_le_sum hdeg
            _ = 2 * (shatteredPairs A).card := sum_deg_shat1 A
        have ht : 2 ≤ A.card - k := by omega
        have hmul : 2 * (A.card - k + 4) ≤ k * (A.card - k + 1) := by
          have h1 : 5 * (A.card - k + 1) ≤ k * (A.card - k + 1) := Nat.mul_le_mul_right _ hk5
          omega
        omega

/-- Ground-set version of `vc2_ac_shat_deficit_le`: for any `V ⊇ usedPoints A`,
`2 ≤ |A|` and `|V| + 1 ≤ |A|` imply `|A| + 3 ≤ |V| + |shatteredPairs A|`. -/
theorem vc2_ac_shat_deficit_le_on [Fintype α] {A : Finset (Finset α)} {V : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (hs : usedPoints A ⊆ V)
    (hA2 : 2 ≤ A.card) (hV : V.card + 1 ≤ A.card) :
    A.card + 3 ≤ V.card + (shatteredPairs A).card := by
  have hs1 : (shat1 A).card ≤ V.card := card_le_card ((shat1_subset_used A).trans hs)
  have h := vc2_ac_shat_deficit_le _ hac hv rfl hA2 (by omega)
  omega

/-- Ground-set version of `vc2_ac_shat_deficit_le_four`: for any `V ⊇ usedPoints A`,
`2 ≤ |A|` and `|V| + 2 ≤ |A|` imply `|A| + 4 ≤ |V| + |shatteredPairs A|`. -/
theorem vc2_ac_shat_deficit_le_four_on [Fintype α] {A : Finset (Finset α)} {V : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (hs : usedPoints A ⊆ V)
    (hA2 : 2 ≤ A.card) (hV : V.card + 2 ≤ A.card) :
    A.card + 4 ≤ V.card + (shatteredPairs A).card := by
  have hs1 : (shat1 A).card ≤ V.card := card_le_card ((shat1_subset_used A).trans hs)
  have h := vc2_ac_shat_deficit_le_four _ hac hv rfl hA2 (by omega)
  omega

/-- Universal nonedge endpoint degree bound (no graph-link assumption):
for any gap-one VC-2 antichain `F` (`Large 2 F`, `|shadow 2 F| ≤ |F| + 1`) on arbitrary
support size `n = |usedPoints F|` and any non-deletable nonedge `u ≁ v`,
both endpoints satisfy `|nbr u F| + 4 ≤ n` and `|nbr v F| + 4 ≤ n`,
and `|nbr v F| + 5 ≤ n` whenever `|nbr u F| + 2 ≤ |F.memberSubfamily u|`. -/
theorem nonedge_endpoint_degree_le_sub_four [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card) :
    (nbr v F).card + 4 ≤ (usedPoints F).card ∧
    (nbr u F).card + 4 ≤ (usedPoints F).card ∧
    ((nbr u F).card + 2 ≤ (F.memberSubfamily u).card →
      (nbr v F).card + 5 ≤ (usedPoints F).card) := by
  have hW_card : (((usedPoints F).erase u).erase v).card + 2 = (usedPoints F).card := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    omega
  have hbud_u : (shatteredPairs (F.memberSubfamily u)).card + (nbr u F).card + (nbr v F).card ≤
      (F.memberSubfamily u).card + (((usedPoints F).erase u).erase v).card + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
    · omega
    · exact hsh
  have hnu_pos : 1 ≤ (nbr u F).card := by
    obtain ⟨S, hSF, huS⟩ := mem_used.mp hu
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase u).card by
      have := card_erase_add_one huS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, huS, mem_of_mem_erase hi⟩⟩
  have hA_def := vc2_ac_shat_deficit_le_on (link_ac hac u) (member_vc hv u)
    (link_support F u).subset (by omega) hAu
  have hnv_le : (nbr v F).card + 4 ≤ (usedPoints F).card := by omega
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hbud_v : (shatteredPairs (F.memberSubfamily v)).card + (nbr v F).card + (nbr u F).card ≤
      (F.memberSubfamily v).card + (((usedPoints F).erase v).erase u).card + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne.symm hn' with hdel | ⟨_, hsh⟩
    · omega
    · exact hsh
  have hWv_card : (((usedPoints F).erase v).erase u).card + 2 = (usedPoints F).card := by
    have h1 := card_erase_add_one hv'
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne, hu⟩)
    omega
  have hnv_pos : 1 ≤ (nbr v F).card := by
    obtain ⟨S, hSF, hvS⟩ := mem_used.mp hv'
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase v).card by
      have := card_erase_add_one hvS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, hvS, mem_of_mem_erase hi⟩⟩
  have hB_def := vc2_ac_shat_deficit_le_on (link_ac hac v) (member_vc hv v)
    (link_support F v).subset (by omega) hBv
  have hnu_le : (nbr u F).card + 4 ≤ (usedPoints F).card := by omega
  refine ⟨hnv_le, hnu_le, fun hAu2 => ?_⟩
  have hA_def4 := vc2_ac_shat_deficit_le_four_on (link_ac hac u) (member_vc hv u)
    (link_support F u).subset (by omega) hAu2
  omega

/-- Triple-disjointness of shattered pairs of `F_u`, `F_v`, and `C = F_{-u,-v}`
at any nonedge `u ≁ v` of any gap-one VC-2 antichain `F` on arbitrary ground sets. -/
theorem nonedge_triple_disjoint_deficit [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hv : F.vcDim ≤ 2)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hne : u ≠ v) (hn : v ∉ nbr u F) :
    let A := F.memberSubfamily u
    let B := F.memberSubfamily v
    let C := (F.nonMemberSubfamily u).nonMemberSubfamily v
    (nbr u F).card + (nbr v F).card +
      (shatteredPairs A).card + (shatteredPairs B).card + (shatteredPairs C).card ≤
      A.card + B.card + C.card + 1 := by
  intro A B C
  have hG_part : (F.nonMemberSubfamily u).memberSubfamily v = B := by
    ext S; simp only [B, mem_memberSubfamily, mem_nonMemberSubfamily]
    constructor
    · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
    · rintro ⟨hSF, hnv⟩
      refine ⟨⟨hSF, fun hu => ?_⟩, hnv⟩
      rcases mem_insert.mp hu with rfl | huS
      · exact hne rfl
      · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS, mem_insert_self _ _⟩)
  have hF_part : A.card + B.card + C.card = F.card := by
    have h1 := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily v (F.nonMemberSubfamily u)
    rw [hG_part] at h2
    change A.card + (F.nonMemberSubfamily u).card = F.card at h1
    change B.card + C.card = (F.nonMemberSubfamily u).card at h2
    omega
  let H := shadow 2 (cut u v F)
  have hcnt : (nbr u F).card + (nbr v F).card + H.card = (shadow 2 F).card :=
    nonedge_pair_count hne hn
  have hshA_H : shatteredPairs A ⊆ H := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
    exact shadow_mono (nonedge_section hne hn) (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hcut_symm : cut v u F = cut u v F := by
    ext S
    simp only [cut, mem_project, mem_insert, not_or]
    constructor
    · rintro ⟨hnu, ⟨hnv, hS | hvS⟩ | ⟨⟨_, hnv⟩, huS | hvuS⟩⟩
      · exact ⟨hnv, Or.inl ⟨hnu, Or.inl hS⟩⟩
      · exact ⟨hnv, Or.inr ⟨⟨hne, hnu⟩, Or.inl hvS⟩⟩
      · exact ⟨hnv, Or.inl ⟨hnu, Or.inr huS⟩⟩
      · exact ⟨hnv, Or.inr ⟨⟨hne, hnu⟩, Or.inr (by rwa [insert_comm])⟩⟩
    · rintro ⟨hnv, ⟨hnu, hS | huS⟩ | ⟨⟨_, hnu⟩, hvS | huvS⟩⟩
      · exact ⟨hnu, Or.inl ⟨hnv, Or.inl hS⟩⟩
      · exact ⟨hnu, Or.inr ⟨⟨hne.symm, hnv⟩, Or.inl huS⟩⟩
      · exact ⟨hnu, Or.inl ⟨hnv, Or.inr hvS⟩⟩
      · exact ⟨hnu, Or.inr ⟨⟨hne.symm, hnv⟩, Or.inr (by rwa [insert_comm])⟩⟩
  have hshB_H : shatteredPairs B ⊆ H := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
    have hsubB : B ⊆ cut u v F := hcut_symm ▸ nonedge_section hne.symm hn'
    exact shadow_mono hsubB (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
  have hC_cut : C ⊆ cut u v F := fun S hS => by
    obtain ⟨hGu, hnv⟩ := mem_nonMemberSubfamily.mp hS
    obtain ⟨hSF, hnu⟩ := mem_nonMemberSubfamily.mp hGu
    exact mem_project.mpr ⟨hnv, Or.inl (mem_project.mpr ⟨hnu, Or.inl hSF⟩)⟩
  have hshC_H : shatteredPairs C ⊆ H := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
    exact shadow_mono hC_cut (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
  have hdisj_AB : Disjoint (shatteredPairs A) (shatteredPairs B) :=
    disjoint_left.mpr fun E hEA hEB => by
      have hshA := mem_shatterer.mp (mem_filter.mp hEA).1
      have hshB := mem_shatterer.mp (mem_filter.mp hEB).1
      have hEc := (mem_filter.mp hEA).2
      have hnvE : v ∉ E := fun hvE => by
        obtain ⟨S, hSB, hES⟩ := hshB.exists_superset
        exact (mem_memberSubfamily.mp hSB).2 (hES hvE)
      have hshGu : (F.nonMemberSubfamily u).Shatters E := fun T hTE => by
        obtain ⟨S, hSB, hEq⟩ := hshB hTE
        have hSF := (mem_memberSubfamily.mp hSB).1
        have hnuS : u ∉ insert v S := by
          intro hu
          rcases mem_insert.mp hu with rfl | huS
          · exact hne rfl
          · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS, mem_insert_self _ _⟩)
        refine ⟨insert v S, mem_nonMemberSubfamily.mpr ⟨hSF, hnuS⟩, ?_⟩
        rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnvE (h ▸ hzE))⟩,
          fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
      exact no_common_trace hv hEc hshA hshGu
  have hdisj_AC : Disjoint (shatteredPairs A) (shatteredPairs C) :=
    disjoint_left.mpr fun E hEA hEC => by
      have hshA := mem_shatterer.mp (mem_filter.mp hEA).1
      have hshC := mem_shatterer.mp (mem_filter.mp hEC).1
      have hEc := (mem_filter.mp hEA).2
      have hshGu : (F.nonMemberSubfamily u).Shatters E := fun T hTE => by
        obtain ⟨S, hSC, hEq⟩ := hshC hTE
        exact ⟨S, (mem_nonMemberSubfamily.mp hSC).1, hEq⟩
      exact no_common_trace hv hEc hshA hshGu
  have hdisj_BC : Disjoint (shatteredPairs B) (shatteredPairs C) :=
    disjoint_left.mpr fun E hEB hEC => by
      have hshB := mem_shatterer.mp (mem_filter.mp hEB).1
      have hshC := mem_shatterer.mp (mem_filter.mp hEC).1
      have hEc := (mem_filter.mp hEB).2
      have hshGv : (F.nonMemberSubfamily v).Shatters E := fun T hTE => by
        obtain ⟨S, hSC, hEq⟩ := hshC hTE
        obtain ⟨hGu, hnv⟩ := mem_nonMemberSubfamily.mp hSC
        exact ⟨S, mem_nonMemberSubfamily.mpr ⟨(mem_nonMemberSubfamily.mp hGu).1, hnv⟩, hEq⟩
      exact no_common_trace hv hEc hshB hshGv
  have hunion := card_le_card (union_subset (union_subset hshA_H hshB_H) hshC_H)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩),
    card_union_of_disjoint hdisj_AB] at hunion
  omega

/-- Universal rest-section deficit lower bound at any non-deletable nonedge of any
gap-one VC-2 antichain: `|shatteredPairs C| + 5 ≤ |C|` (and `+ 6` if `|F_u| ≥ d(u) + 2`,
`+ 7` if both), forcing `|C| ≤ |shat1 C|` or `8 ≤ |shat1 C|`. -/
theorem nonedge_rest_deficit_ge_five [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card) :
    let C := (F.nonMemberSubfamily u).nonMemberSubfamily v
    (shatteredPairs C).card + 5 ≤ C.card ∧
    ((nbr u F).card + 2 ≤ (F.memberSubfamily u).card → (shatteredPairs C).card + 6 ≤ C.card) ∧
    (C.card ≤ (shat1 C).card ∨ 8 ≤ (shat1 C).card) := by
  intro C
  have htri := nonedge_triple_disjoint_deficit hv hgap hne hn
  have hnu_pos : 1 ≤ (nbr u F).card := by
    obtain ⟨S, hSF, huS⟩ := mem_used.mp hu
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase u).card by
      have := card_erase_add_one huS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, huS, mem_of_mem_erase hi⟩⟩
  have hnv_pos : 1 ≤ (nbr v F).card := by
    obtain ⟨S, hSF, hvS⟩ := mem_used.mp hv'
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase v).card by
      have := card_erase_add_one hvS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, hvS, mem_of_mem_erase hi⟩⟩
  have hA3 := vc2_ac_shat_deficit_le_on (link_ac hac u) (member_vc hv u)
    (link_support F u).subset (by omega) hAu
  have hB3 := vc2_ac_shat_deficit_le_on (link_ac hac v) (member_vc hv v)
    (link_support F v).subset (by omega) hBv
  change (nbr u F).card + (nbr v F).card + (shatteredPairs (F.memberSubfamily u)).card +
    (shatteredPairs (F.memberSubfamily v)).card + (shatteredPairs C).card ≤
    (F.memberSubfamily u).card + (F.memberSubfamily v).card + C.card + 1 at htri
  have hC5 : (shatteredPairs C).card + 5 ≤ C.card := by omega
  refine ⟨hC5, fun hAu2 => ?_, ?_⟩
  · have hA4 := vc2_ac_shat_deficit_le_four_on (link_ac hac u) (member_vc hv u)
      (link_support F u).subset (by omega) hAu2
    omega
  · by_cases hle : C.card ≤ (shat1 C).card
    · exact Or.inl hle
    · right
      have hC_ac : IsAC C := (hac.subfamily (omit_sub F u)).subfamily (omit_sub _ v)
      have hC_vc : C.vcDim ≤ 2 := subfamily_vc (subfamily_vc hv (omit_sub F u)) (omit_sub _ v)
      have hC3 := vc2_ac_shat_deficit_le _ hC_ac hC_vc rfl (by omega) (by omega)
      omega

end VCShadow.Sections
#print axioms VCShadow.Sections.vc2_ac_shat_deficit_le
#print axioms VCShadow.Sections.vc2_ac_shat_deficit_le_four
#print axioms VCShadow.Sections.nonedge_endpoint_degree_le_sub_four
#print axioms VCShadow.Sections.nonedge_triple_disjoint_deficit
#print axioms VCShadow.Sections.nonedge_rest_deficit_ge_five
