import SixGap

/-!
# Classification of gap-one VC-two antichains on at most six points

1. Every 3-uniform family on 6 points with VC dimension at most 2 has at most 13 members.
2. Every nonempty gap-one VC-two antichain with all members of size at least 3
   using at most 6 points is either a complete layer or a single-omission layer
   `Q.powersetCard r \ {X}` with `3 ≤ r` and `Q.card = r + 2` (i.e. `(r, |Q|) = (3, 5)` or `(4, 6)`).
-/
namespace VCShadow.Sections
open Finset

private theorem compl_ac {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) (hac : IsAC F) : IsAC (F.image (Q \ ·)) := by
  intro X hX Y hY hXY
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
  have hBA : B ⊆ A := fun j hj => by
    by_contra hnj
    have : j ∈ Q \ A := mem_sdiff.mpr ⟨hsub B hB hj, hnj⟩
    exact (mem_sdiff.mp (hXY this)).2 hj
  rw [hac _ hB _ hA hBA]

private theorem compl_vc {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α} {d : ℕ}
    (_hsub : ∀ A ∈ F, A ⊆ Q) (hv : F.vcDim ≤ d) : (F.image (Q \ ·)).vcDim ≤ d := by
  refine vc_iff.mpr fun T hsh => ?_
  obtain ⟨X0, hX0, hTX0⟩ := hsh.exists_superset
  have hTQ : T ⊆ Q := hTX0.trans (by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hX0; exact sdiff_subset)
  refine vc_iff.mp hv T fun P hP => ?_
  obtain ⟨X, hX, hEq⟩ := hsh (sdiff_subset : T \ P ⊆ T)
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  refine ⟨A, hA, ?_⟩
  ext j
  have h1 := Finset.ext_iff.mp hEq j
  simp only [mem_inter, mem_sdiff] at h1 ⊢
  constructor
  · rintro ⟨hjT, hjA⟩
    by_contra hnjP
    exact (h1.mpr ⟨hjT, hnjP⟩).2.2 hjA
  · intro hjP
    refine ⟨hP hjP, ?_⟩
    by_contra hnjA
    have := h1.mp ⟨hP hjP, hTQ (hP hjP), hnjA⟩
    exact this.2 hjP

private theorem compl_invol {α : Type*} [DecidableEq α]
    {Q A : Finset α} (hA : A ⊆ Q) : Q \ (Q \ A) = A := by
  ext j
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hjQ, h⟩; by_contra hnj; exact h ⟨hjQ, hnj⟩
  · intro hj; exact ⟨hA hj, fun h => h.2 hj⟩

private theorem compl_card {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) : (F.image (Q \ ·)).card = F.card :=
  card_image_of_injOn fun A hA B hB he => by
    have := congrArg (Q \ ·) he
    simpa [compl_invol (hsub A hA), compl_invol (hsub B hB)] using this

private theorem pair_in_triple_count {α : Type*} [DecidableEq α]
    {Q S : Finset α} (hQ : Q.card = 6) (hS : S ∈ Q.powersetCard 2) :
    ((Q.powersetCard 3).filter (S ⊆ ·)).card = 4 := by
  obtain ⟨hSQ, hSc⟩ := mem_powersetCard.mp hS
  have hinj : Set.InjOn (fun i => insert i S) (Q \ S : Finset α) := fun i hi j _ he => by
    change insert i S = insert j S at he
    have hm : i ∈ insert j S := he ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).resolve_right (mem_sdiff.mp hi).2
  have hEq : (Q.powersetCard 3).filter (S ⊆ ·) = (Q \ S).image (fun i => insert i S) := by
    ext X
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hXQ, hXc⟩, hSX⟩
      obtain ⟨i, hi⟩ := card_eq_one.mp (show (X \ S).card = 1 by
        rw [card_sdiff_of_subset hSX, hXc, hSc])
      have him : i ∈ X \ S := hi ▸ mem_singleton_self i
      exact ⟨i, ⟨hXQ (mem_sdiff.mp him).1, (mem_sdiff.mp him).2⟩, by
        rw [← union_sdiff_of_subset hSX, hi, union_comm]; rfl⟩
    · rintro ⟨i, ⟨hiQ, hniS⟩, rfl⟩
      exact ⟨⟨insert_subset_iff.mpr ⟨hiQ, hSQ⟩,
        by rw [card_insert_of_notMem hniS, hSc]⟩, subset_insert _ _⟩
  rw [hEq, card_image_of_injOn hinj, card_sdiff_of_subset hSQ, hQ, hSc]

private theorem pair_disj_triple_count {α : Type*} [DecidableEq α]
    {Q S : Finset α} (hQ : Q.card = 6) (hS : S ∈ Q.powersetCard 2) :
    ((Q.powersetCard 3).filter (Disjoint S ·)).card = 4 := by
  obtain ⟨hSQ, hSc⟩ := mem_powersetCard.mp hS
  have hEq : (Q.powersetCard 3).filter (Disjoint S ·) = (Q \ S).powersetCard 3 := by
    ext X
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hXQ, hXc⟩, hd⟩
      exact ⟨fun j hj => mem_sdiff.mpr ⟨hXQ hj, fun hjS => disjoint_left.mp hd hjS hj⟩, hXc⟩
    · rintro ⟨hX, hXc⟩
      exact ⟨⟨hX.trans sdiff_subset, hXc⟩,
        disjoint_left.mpr fun j hjS hjX => (mem_sdiff.mp (hX hjX)).2 hjS⟩
  rw [hEq, card_powersetCard, card_sdiff_of_subset hSQ, hQ, hSc]
  decide

private theorem h3_card_le_three {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (_hF : F ⊆ Q.powersetCard 3) (hQ : Q.card = 6) (hv : F.vcDim ≤ 2)
    (hM : (Q.powersetCard 3 \ F).card ≤ 6) :
    ((Q.powersetCard 2).filter fun S => ((Q.powersetCard 3 \ F).filter (S ⊆ ·)).card = 3).card ≤ 3 := by
  let M := Q.powersetCard 3 \ F
  let H3 := (Q.powersetCard 2).filter fun S => (M.filter (S ⊆ ·)).card = 3
  by_contra! h4
  have h4' : 4 ≤ H3.card := h4
  -- Any two distinct pairs in H3 intersect.
  have hinter : ∀ S1 ∈ H3, ∀ S2 ∈ H3, ¬ Disjoint S1 S2 := by
    intro S1 h1 S2 h2 hdisj
    have h1p := mem_powersetCard.mp (mem_filter.mp h1).1
    have h2p := mem_powersetCard.mp (mem_filter.mp h2).1
    have h1c : (M.filter (S1 ⊆ ·)).card = 3 := (mem_filter.mp h1).2
    have h2c : (M.filter (S2 ⊆ ·)).card = 3 := (mem_filter.mp h2).2
    have hne12 : S1 ≠ S2 := fun e => by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [h1p.2]; decide : 0 < S1.card)
      exact disjoint_left.mp hdisj hx (e ▸ hx)
    have hdisjM : Disjoint (M.filter (S1 ⊆ ·)) (M.filter (S2 ⊆ ·)) :=
      disjoint_left.mpr fun X hX1 hX2 => by
        have hsub : S1 ∪ S2 ⊆ X := union_subset (mem_filter.mp hX1).2 (mem_filter.mp hX2).2
        have hu : (S1 ∪ S2).card = 4 := by
          rw [card_union_of_disjoint hdisj, h1p.2, h2p.2]
        have hXc := (mem_powersetCard.mp (mem_sdiff.mp (mem_filter.mp hX1).1).1).2
        have := card_le_card hsub; omega
    have hMeq : M = M.filter (S1 ⊆ ·) ∪ M.filter (S2 ⊆ ·) := (eq_of_subset_of_card_le
      (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hdisjM, h1c, h2c]; exact hM)).symm
    obtain ⟨S3, h3e⟩ := card_pos.mp (show 0 < ((H3.erase S1).erase S2).card by
      have := card_erase_add_one h1
      have := card_erase_add_one (mem_erase.mpr ⟨hne12.symm, h2⟩)
      omega)
    have h32 : S3 ≠ S2 := (mem_erase.mp h3e).1
    have h31 : S3 ≠ S1 := (mem_erase.mp (mem_erase.mp h3e).2).1
    have h3 : S3 ∈ H3 := (mem_erase.mp (mem_erase.mp h3e).2).2
    have h3p := mem_powersetCard.mp (mem_filter.mp h3).1
    have hsub_one (S : Finset α) (hSp : S ∈ Q.powersetCard 2) (hne : S3 ≠ S) :
        ((M.filter (S ⊆ ·)).filter (S3 ⊆ ·)).card ≤ 1 :=
      card_le_one.mpr fun X hX Y hY => by
        have hSc := (mem_powersetCard.mp hSp).2
        have hgt : 2 < (S ∪ S3).card := by
          by_contra! hle
          exact hne ((eq_of_subset_of_card_le subset_union_right (by omega)).trans
            (eq_of_subset_of_card_le subset_union_left (by omega)).symm)
        have hSX : S ∪ S3 ⊆ X := union_subset (mem_filter.mp (mem_filter.mp hX).1).2
          (mem_filter.mp hX).2
        have hSY : S ∪ S3 ⊆ Y := union_subset (mem_filter.mp (mem_filter.mp hY).1).2
          (mem_filter.mp hY).2
        have hXc := (mem_powersetCard.mp (mem_sdiff.mp
          (mem_filter.mp (mem_filter.mp hX).1).1).1).2
        have hYc := (mem_powersetCard.mp (mem_sdiff.mp
          (mem_filter.mp (mem_filter.mp hY).1).1).1).2
        exact (eq_of_subset_of_card_le hSX (by omega)).symm.trans
          (eq_of_subset_of_card_le hSY (by omega))
    have h3c : (M.filter (S3 ⊆ ·)).card = 3 := (mem_filter.mp h3).2
    have hcov : M.filter (S3 ⊆ ·) ⊆
        (M.filter (S1 ⊆ ·)).filter (S3 ⊆ ·) ∪ (M.filter (S2 ⊆ ·)).filter (S3 ⊆ ·) := by
      intro X hX
      obtain ⟨hXM, hS3X⟩ := mem_filter.mp hX
      rw [hMeq] at hXM
      rcases mem_union.mp hXM with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hS3X⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h, hS3X⟩)
    have hle := (card_le_card hcov).trans (card_union_le _ _)
    have hb1 := hsub_one S1 (mem_filter.mp h1).1 h31
    have hb2 := hsub_one S2 (mem_filter.mp h2).1 h32
    omega
  -- An intersecting graph with ≥ 4 edges is a star centered at some `a ∈ Q`.
  have hstar : ∃ a ∈ Q, ∀ S ∈ H3, a ∈ S := by
    obtain ⟨S1, h1⟩ := card_pos.mp (by omega : 0 < H3.card)
    have h1p := mem_powersetCard.mp (mem_filter.mp h1).1
    obtain ⟨a, ha1, b, hb1, hab⟩ := one_lt_card.mp (by rw [h1p.2]; decide : 1 < S1.card)
    have hS1_eq : S1 = {a, b} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha1, singleton_subset_iff.mpr hb1⟩)
      (by rw [card_pair hab, h1p.2])).symm
    by_cases halla : ∀ S ∈ H3, a ∈ S
    · exact ⟨a, h1p.1 ha1, halla⟩
    by_cases hallb : ∀ S ∈ H3, b ∈ S
    · exact ⟨b, h1p.1 hb1, hallb⟩
    push Not at halla hallb
    obtain ⟨S2, h2, hna2⟩ := halla
    obtain ⟨S3, h3, hnb3⟩ := hallb
    have h2p := mem_powersetCard.mp (mem_filter.mp h2).1
    have h3p := mem_powersetCard.mp (mem_filter.mp h3).1
    have hb2 : b ∈ S2 := by
      obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp (hinter S1 h1 S2 h2)
      rw [hS1_eq] at hx1
      rcases mem_insert.mp hx1 with rfl | hxb
      · exact (hna2 hx2).elim
      · exact mem_singleton.mp hxb ▸ hx2
    have ha3 : a ∈ S3 := by
      obtain ⟨x, hx1, hx3⟩ := not_disjoint_iff.mp (hinter S1 h1 S3 h3)
      rw [hS1_eq] at hx1
      rcases mem_insert.mp hx1 with rfl | hxb
      · exact hx3
      · exact (hnb3 (mem_singleton.mp hxb ▸ hx3)).elim
    obtain ⟨c, hc2, hc3⟩ : ∃ c, c ∈ S2 ∧ c ∈ S3 := by
      obtain ⟨c, hc2, hc3⟩ := not_disjoint_iff.mp (hinter S2 h2 S3 h3)
      exact ⟨c, hc2, hc3⟩
    have hca : c ≠ a := fun e => hna2 (e ▸ hc2)
    have hcb : c ≠ b := fun e => hnb3 (e ▸ hc3)
    have hS2_eq : S2 = {b, c} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hb2, singleton_subset_iff.mpr hc2⟩)
      (by rw [card_pair hcb.symm, h2p.2])).symm
    have hS3_eq : S3 = {a, c} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha3, singleton_subset_iff.mpr hc3⟩)
      (by rw [card_pair hca.symm, h3p.2])).symm
    have h12 : S1 ≠ S2 := fun e => hna2 (e ▸ ha1)
    have h13 : S1 ≠ S3 := fun e => hnb3 (e ▸ hb1)
    have h23 : S2 ≠ S3 := fun e => hna2 (e ▸ ha3)
    obtain ⟨S4, h4e⟩ := card_pos.mp (show 0 < (((H3.erase S1).erase S2).erase S3).card by
      have := card_erase_add_one h1
      have := card_erase_add_one (mem_erase.mpr ⟨h12.symm, h2⟩)
      have := card_erase_add_one (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, h3⟩⟩)
      omega)
    have h43 : S4 ≠ S3 := (mem_erase.mp h4e).1
    have h42 : S4 ≠ S2 := (mem_erase.mp (mem_erase.mp h4e).2).1
    have h41 : S4 ≠ S1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp h4e).2).2).1
    have h4m : S4 ∈ H3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp h4e).2).2).2
    have h4c : S4.card = 2 := (mem_powersetCard.mp (mem_filter.mp h4m).1).2
    have hm1 : a ∈ S4 ∨ b ∈ S4 := by
      obtain ⟨x, hx1, hx4⟩ := not_disjoint_iff.mp (hinter S1 h1 S4 h4m)
      rw [hS1_eq] at hx1
      exact (mem_insert.mp hx1).elim (fun h => Or.inl (h ▸ hx4))
        (fun h => Or.inr ((mem_singleton.mp h) ▸ hx4))
    have hm2 : b ∈ S4 ∨ c ∈ S4 := by
      obtain ⟨x, hx2, hx4⟩ := not_disjoint_iff.mp (hinter S2 h2 S4 h4m)
      rw [hS2_eq] at hx2
      exact (mem_insert.mp hx2).elim (fun h => Or.inl (h ▸ hx4))
        (fun h => Or.inr ((mem_singleton.mp h) ▸ hx4))
    have hm3 : a ∈ S4 ∨ c ∈ S4 := by
      obtain ⟨x, hx3, hx4⟩ := not_disjoint_iff.mp (hinter S3 h3 S4 h4m)
      rw [hS3_eq] at hx3
      exact (mem_insert.mp hx3).elim (fun h => Or.inl (h ▸ hx4))
        (fun h => Or.inr ((mem_singleton.mp h) ▸ hx4))
    exfalso
    rcases hm1 with ha4 | hb4
    · rcases hm2 with hb4 | hc4
      · exact h41 ((eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨ha4, singleton_subset_iff.mpr hb4⟩)
          (by rw [card_pair hab, h4c])).symm.trans hS1_eq.symm)
      · exact h43 ((eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨ha4, singleton_subset_iff.mpr hc4⟩)
          (by rw [card_pair hca.symm, h4c])).symm.trans hS3_eq.symm)
    · rcases hm3 with ha4 | hc4
      · exact h41 ((eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨ha4, singleton_subset_iff.mpr hb4⟩)
          (by rw [card_pair hab, h4c])).symm.trans hS1_eq.symm)
      · exact h42 ((eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hb4, singleton_subset_iff.mpr hc4⟩)
          (by rw [card_pair hcb.symm, h4c])).symm.trans hS2_eq.symm)
  obtain ⟨a, haQ, halla⟩ := hstar
  let B := (Q.erase a).filter fun b => ({a, b} : Finset α) ∈ H3
  have hB_card_eq : B.card = H3.card := by
    have hinj : Set.InjOn (fun b => ({a, b} : Finset α)) B := fun b1 hb1 b2 _ he => by
      have hne : b1 ≠ a := (mem_erase.mp (mem_filter.mp hb1).1).1
      change ({a, b1} : Finset α) = {a, b2} at he
      have hm : b1 ∈ ({a, b2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    rw [← card_image_of_injOn hinj]
    congr 1; ext S; simp only [mem_image, B, mem_filter, mem_erase]
    constructor
    · rintro ⟨b, ⟨_, hS⟩, rfl⟩; exact hS
    · intro hS
      have hSp := mem_powersetCard.mp (mem_filter.mp hS).1
      have haS := halla S hS
      obtain ⟨b, hb⟩ := card_eq_one.mp (show (S.erase a).card = 1 by
        have := card_erase_add_one haS; omega)
      have hbm : b ∈ S.erase a := hb ▸ mem_singleton_self b
      have hEq : ({a, b} : Finset α) = S := by rw [← insert_erase haS, hb]
      exact ⟨b, ⟨⟨(mem_erase.mp hbm).1, hSp.1 (mem_of_mem_erase hbm)⟩, hEq ▸ hS⟩, hEq⟩
  have hB_ge4 : 4 ≤ B.card := by omega
  have hB_le5 : B.card ≤ 5 := (card_le_card (filter_subset _ _)).trans
    (by have := card_erase_add_one haQ; omega)
  have hsum_eq : 3 * B.card = ∑ X ∈ M, (B.filter fun b => ({a, b} : Finset α) ⊆ X).card := by
    calc 3 * B.card = ∑ _b ∈ B, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ b ∈ B, (M.filter fun X => ({a, b} : Finset α) ⊆ X).card :=
          sum_congr rfl fun b hb => (mem_filter.mp (mem_filter.mp hb).2).2.symm
      _ = ∑ X ∈ M, (B.filter fun b => ({a, b} : Finset α) ⊆ X).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := B) (t := M) (r := fun b X => ({a, b} : Finset α) ⊆ X)
  have hterm_le (X : Finset α) (hX : X ∈ M) :
      (B.filter fun b => ({a, b} : Finset α) ⊆ X).card ≤ if a ∈ X then 2 else 0 := by
    split_ifs with haX
    · have hsub : B.filter (fun b => ({a, b} : Finset α) ⊆ X) ⊆ X.erase a := fun b hb => by
        obtain ⟨hbB, habX⟩ := mem_filter.mp hb
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hbB).1).1,
          habX (mem_insert_of_mem (mem_singleton_self _))⟩
      have hXc := (mem_powersetCard.mp (mem_sdiff.mp hX).1).2
      exact (card_le_card hsub).trans (by have := card_erase_add_one haX; omega)
    · have hem : B.filter (fun b => ({a, b} : Finset α) ⊆ X) = ∅ :=
        eq_empty_of_forall_notMem fun b hb => haX ((mem_filter.mp hb).2 (mem_insert_self _ _))
      rw [hem, card_empty]
  have hsum_le : ∑ X ∈ M, (B.filter fun b => ({a, b} : Finset α) ⊆ X).card ≤
      2 * (M.filter (a ∈ ·)).card := by
    calc ∑ X ∈ M, (B.filter fun b => ({a, b} : Finset α) ⊆ X).card
        ≤ ∑ X ∈ M, (if a ∈ X then 2 else 0) := sum_le_sum hterm_le
      _ = ∑ _X ∈ M.filter (a ∈ ·), 2 := by rw [← sum_filter]
      _ = 2 * (M.filter (a ∈ ·)).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hMa_le : (M.filter (a ∈ ·)).card ≤ M.card := card_le_card (filter_subset _ _)
  have hM6_le : M.card ≤ 6 := hM
  have hB4 : B.card = 4 := by omega
  have hM6 : M.card = 6 := by omega
  have hMa6 : (M.filter (a ∈ ·)).card = 6 := by omega
  have hM_all_a : ∀ X ∈ M, a ∈ X := fun X hX => by
    have hEq : M.filter (a ∈ ·) = M := eq_of_subset_of_card_le (filter_subset (a ∈ ·) M) (by omega)
    have hm : X ∈ M.filter (a ∈ ·) := hEq.symm ▸ hX
    exact (mem_filter.mp hm).2
  have hsum_tight : ∑ X ∈ M, (B.filter fun b => ({a, b} : Finset α) ⊆ X).card = ∑ _X ∈ M, 2 := by
    rw [sum_const, smul_eq_mul, mul_comm, ← hsum_eq]; omega
  have hM_sub_B : M ⊆ (B.powersetCard 2).image (insert a ·) := by
    intro X hX
    have hlt_false : (B.filter fun b => ({a, b} : Finset α) ⊆ X).card = 2 := by
      have hall := (sum_eq_sum_iff_of_le (fun X hX => by
        have := hterm_le X hX; rwa [if_pos (hM_all_a X hX)] at this)).mp hsum_tight
      exact hall X hX
    have haX := hM_all_a X hX
    have hXc := (mem_powersetCard.mp (mem_sdiff.mp hX).1).2
    have hsub : B.filter (fun b => ({a, b} : Finset α) ⊆ X) ⊆ X.erase a := fun b hb => by
      obtain ⟨hbB, habX⟩ := mem_filter.mp hb
      have hb' : b ∈ Q.erase a := (mem_filter.mp (show b ∈ (Q.erase a).filter _ from hbB)).1
      exact mem_erase.mpr ⟨(mem_erase.mp hb').1,
        habX (mem_insert_of_mem (mem_singleton_self _))⟩
    have hEq : B.filter (fun b => ({a, b} : Finset α) ⊆ X) = X.erase a :=
      eq_of_subset_of_card_le hsub (by have := card_erase_add_one haX; omega)
    have hXe_B : X.erase a ⊆ B := hEq ▸ filter_subset _ _
    exact mem_image.mpr ⟨X.erase a, mem_powersetCard.mpr
      ⟨hXe_B, by have := card_erase_add_one haX; omega⟩, insert_erase haX⟩
  have hnaB : a ∉ B := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((Q.erase a) \ B).card by
    rw [card_sdiff_of_subset (filter_subset _ _),
      show (Q.erase a).card = 5 by have := card_erase_add_one haQ; omega, hB4]; decide)
  have hyQ : y ∈ Q := mem_of_mem_erase (mem_sdiff.mp hy).1
  have hya : y ≠ a := (mem_erase.mp (mem_sdiff.mp hy).1).1
  have hnyB : y ∉ B := (mem_sdiff.mp hy).2
  have hinF_of_y : ∀ X ∈ Q.powersetCard 3, y ∈ X → X ∈ F := fun X hXp hyX => by
    by_contra hnF
    obtain ⟨P, hPp, hPeq⟩ := mem_image.mp (hM_sub_B (mem_sdiff.mpr ⟨hXp, hnF⟩))
    rw [← hPeq] at hyX
    exact (mem_insert.mp hyX).elim hya (fun h => hnyB ((mem_powersetCard.mp hPp).1 h))
  have hinF_of_na : ∀ X ∈ Q.powersetCard 3, a ∉ X → X ∈ F := fun X hXp hnaX => by
    by_contra hnF
    obtain ⟨P, _, hPeq⟩ := mem_image.mp (hM_sub_B (mem_sdiff.mpr ⟨hXp, hnF⟩))
    exact hnaX (hPeq ▸ mem_insert_self _ _)
  obtain ⟨T, hTB, hTc⟩ := exists_subset_card_eq (by rw [hB4]; decide : 3 ≤ B.card)
  have hB_sub_Q : B ⊆ Q := (filter_subset _ _).trans (erase_subset _ _)
  have hsh : F.Shatters T := fun P hP => by
    have hPT : P ⊆ B := hP.trans hTB
    have hnaT : a ∉ T := fun h => hnaB (hTB h)
    have hnyT : y ∉ T := fun h => hnyB (hTB h)
    have hPc_le : P.card ≤ 3 := hTc ▸ card_le_card hP
    have hPc_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
    rcases hPc_cases with h0 | h1 | h2 | h3
    · have hPe := card_eq_zero.mp h0; subst hPe
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (B \ T).card by
        rw [card_sdiff_of_subset hTB, hB4, hTc]; decide)
      have hbB : b ∈ B := (mem_sdiff.mp hb).1
      have hnbT : b ∉ T := (mem_sdiff.mp hb).2
      have hba : b ≠ a := fun e => hnaB (e ▸ hbB)
      have hby : b ≠ y := fun e => hnyB (e ▸ hbB)
      have hXp : ({a, y, b} : Finset α) ∈ Q.powersetCard 3 := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨haQ, insert_subset_iff.mpr ⟨hyQ,
          singleton_subset_iff.mpr (hB_sub_Q hbB)⟩⟩,
          by rw [card_insert_of_notMem (by simp [hya.symm, hba.symm]),
                 card_pair hby.symm]⟩
      refine ⟨{a, y, b}, hinF_of_y _ hXp (mem_insert_of_mem (mem_insert_self _ _)), ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hjT, rfl | rfl | rfl⟩
      · exact hnaT hjT
      · exact hnyT hjT
      · exact hnbT hjT
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      have hxT : x ∈ T := singleton_subset_iff.mp hP
      have hxa : x ≠ a := fun e => hnaT (e ▸ hxT)
      have hxy : x ≠ y := fun e => hnyT (e ▸ hxT)
      have hXp : ({a, y, x} : Finset α) ∈ Q.powersetCard 3 := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨haQ, insert_subset_iff.mpr ⟨hyQ,
          singleton_subset_iff.mpr (hB_sub_Q (hTB hxT))⟩⟩,
          by rw [card_insert_of_notMem (by simp [hya.symm, hxa.symm]),
                 card_pair hxy.symm]⟩
      refine ⟨{a, y, x}, hinF_of_y _ hXp (mem_insert_of_mem (mem_insert_self _ _)), ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hjT, rfl | rfl | rfl⟩
        · exact (hnaT hjT).elim
        · exact (hnyT hjT).elim
        · rfl
      · rintro rfl; exact ⟨hxT, Or.inr (Or.inr rfl)⟩
    · have hXp : insert y P ∈ Q.powersetCard 3 := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hyQ, hPT.trans hB_sub_Q⟩,
          by rw [card_insert_of_notMem (fun h => hnyT (hP h)), h2]⟩
      refine ⟨insert y P, hinF_of_y _ hXp (mem_insert_self _ _), ?_⟩
      ext j; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hjT, rfl | hjP⟩
        · exact (hnyT hjT).elim
        · exact hjP
      · intro hjP; exact ⟨hP hjP, Or.inr hjP⟩
    · have hPT_eq := eq_of_subset_of_card_le hP (by omega)
      rw [hPT_eq]
      exact ⟨T, hinF_of_na T (mem_powersetCard.mpr ⟨hTB.trans hB_sub_Q, hTc⟩) hnaT, inter_self _⟩
  have := hsh.card_le_vcDim.trans hv
  omega

theorem three_uniform_six_le_13 {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q : Finset α}
    (hF : F ⊆ Q.powersetCard 3) (hQ : Q.card = 6) (hv : F.vcDim ≤ 2) :
    F.card ≤ 13 := by
  by_contra! h14
  let M := Q.powersetCard 3 \ F
  have hM_cnt : M.card + F.card = 20 := by
    have := card_sdiff_add_card_eq_card hF
    rwa [card_powersetCard, hQ, show Nat.choose 6 3 = 20 by decide] at this
  have hM6 : M.card ≤ 6 := by omega
  let H3 := (Q.powersetCard 2).filter fun S => (M.filter (S ⊆ ·)).card = 3
  let C3 := (Q.powersetCard 2).filter fun S => (M.filter (Disjoint S ·)).card = 3
  have hH3_le : H3.card ≤ 3 := h3_card_le_three hF hQ hv hM6
  have hC3_le : C3.card ≤ 3 := by
    have hsubF : ∀ A ∈ F, A ⊆ Q := fun A hA => (mem_powersetCard.mp (hF hA)).1
    let Fc := F.image (Q \ ·)
    have hFc_sub : Fc ⊆ Q.powersetCard 3 := fun X hX => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨hAQ, hAc⟩ := mem_powersetCard.mp (hF hA)
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQ, hAc]⟩
    have hFc_card : Fc.card = F.card := compl_card hsubF
    have hFc_vc : Fc.vcDim ≤ 2 := compl_vc hsubF hv
    have hMc_card : (Q.powersetCard 3 \ Fc).card ≤ 6 := by
      have := card_sdiff_add_card_eq_card hFc_sub
      rw [card_powersetCard, hQ, show Nat.choose 6 3 = 20 by decide] at this; omega
    have hMc_eq : Q.powersetCard 3 \ Fc = M.image (Q \ ·) := by
      ext X; simp only [mem_sdiff, mem_image, M]
      constructor
      · rintro ⟨hXp, hnot⟩
        have hXQ := (mem_powersetCard.mp hXp).1
        have hXc := (mem_powersetCard.mp hXp).2
        refine ⟨Q \ X, ⟨mem_powersetCard.mpr ⟨sdiff_subset, by
          rw [card_sdiff_of_subset hXQ, hQ, hXc]⟩, fun hmem => hnot ?_⟩, compl_invol hXQ⟩
        exact mem_image.mpr ⟨Q \ X, hmem, compl_invol hXQ⟩
      · rintro ⟨A, ⟨hAp, hnF⟩, rfl⟩
        have hAQ := (mem_powersetCard.mp hAp).1
        have hAc := (mem_powersetCard.mp hAp).2
        refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQ, hAc]⟩,
          fun hmem => hnF ?_⟩
        obtain ⟨B, hBF, he⟩ := mem_image.mp hmem
        have := congrArg (Q \ ·) he
        rw [compl_invol (hsubF B hBF), compl_invol hAQ] at this
        exact this ▸ hBF
    have hH3c := h3_card_le_three hFc_sub hQ hFc_vc hMc_card
    have hC3_eq : C3 = (Q.powersetCard 2).filter fun S =>
        ((Q.powersetCard 3 \ Fc).filter (S ⊆ ·)).card = 3 := by
      ext S; simp only [C3, mem_filter, hMc_eq]
      refine and_congr_right fun hSp => ?_
      have hcard_eq : ((M.image (Q \ ·)).filter (S ⊆ ·)).card =
          (M.filter (Disjoint S ·)).card := by
        refine card_bij (fun X _ => Q \ X) ?_ ?_ ?_
        · intro X hX
          obtain ⟨hXi, hSX⟩ := mem_filter.mp hX
          obtain ⟨A, hAM, rfl⟩ := mem_image.mp hXi
          have hAQ := (mem_powersetCard.mp (mem_sdiff.mp hAM).1).1
          rw [compl_invol hAQ]
          exact mem_filter.mpr ⟨hAM, disjoint_left.mpr fun j hjS hjA =>
            (mem_sdiff.mp (hSX hjS)).2 hjA⟩
        · intro X1 h1 X2 h2 he
          have h1Q : X1 ⊆ Q := by
            obtain ⟨A, _, rfl⟩ := mem_image.mp (mem_filter.mp h1).1; exact sdiff_subset
          have h2Q : X2 ⊆ Q := by
            obtain ⟨A, _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1; exact sdiff_subset
          have := congrArg (Q \ ·) he
          simpa [compl_invol h1Q, compl_invol h2Q] using this
        · intro A hA
          obtain ⟨hAM, hd⟩ := mem_filter.mp hA
          have hAQ := (mem_powersetCard.mp (mem_sdiff.mp hAM).1).1
          refine ⟨Q \ A, mem_filter.mpr ⟨mem_image_of_mem _ hAM, fun j hjS =>
            mem_sdiff.mpr ⟨(mem_powersetCard.mp hSp).1 hjS, disjoint_left.mp hd hjS⟩⟩,
            compl_invol hAQ⟩
      rw [hcard_eq]
    rwa [hC3_eq]
  let KH := H3.biUnion fun S => (Q.powersetCard 3 \ M).filter (S ⊆ ·)
  let KC := (C3.biUnion fun S => (Q.powersetCard 3 \ M).filter (Disjoint S ·)).image (Q \ ·)
  have hKH_le : KH.card ≤ H3.card := by
    calc KH.card ≤ ∑ S ∈ H3, ((Q.powersetCard 3 \ M).filter (S ⊆ ·)).card := card_biUnion_le
      _ = ∑ _S ∈ H3, 1 := sum_congr rfl fun S hS => by
          have hSp := (mem_filter.mp hS).1
          have hM3 : (M.filter (S ⊆ ·)).card = 3 := (mem_filter.mp hS).2
          have hK4 := pair_in_triple_count hQ hSp
          have hEq : (Q.powersetCard 3 \ M).filter (S ⊆ ·) =
              (Q.powersetCard 3).filter (S ⊆ ·) \ M.filter (S ⊆ ·) := by
            ext X; simp only [mem_filter, mem_sdiff]; tauto
          have hsub : M.filter (S ⊆ ·) ⊆ (Q.powersetCard 3).filter (S ⊆ ·) :=
            filter_subset_filter _ sdiff_subset
          have := card_sdiff_add_card_eq_card hsub
          rw [hEq]; omega
      _ = H3.card := by simp
  have hKC_le : KC.card ≤ C3.card := by
    refine card_image_le.trans ?_
    calc (C3.biUnion fun S => (Q.powersetCard 3 \ M).filter (Disjoint S ·)).card
        ≤ ∑ S ∈ C3, ((Q.powersetCard 3 \ M).filter (Disjoint S ·)).card := card_biUnion_le
      _ = ∑ _S ∈ C3, 1 := sum_congr rfl fun S hS => by
          have hSp := (mem_filter.mp hS).1
          have hM3 : (M.filter (Disjoint S ·)).card = 3 := (mem_filter.mp hS).2
          have hD4 := pair_disj_triple_count hQ hSp
          have hEq : (Q.powersetCard 3 \ M).filter (Disjoint S ·) =
              (Q.powersetCard 3).filter (Disjoint S ·) \ M.filter (Disjoint S ·) := by
            ext X; simp only [mem_filter, mem_sdiff]; tauto
          have hsub : M.filter (Disjoint S ·) ⊆ (Q.powersetCard 3).filter (Disjoint S ·) :=
            filter_subset_filter _ sdiff_subset
          have := card_sdiff_add_card_eq_card hsub
          rw [hEq]; omega
      _ = C3.card := by simp
  have hcov : Q.powersetCard 3 ⊆ M ∪ M.image (Q \ ·) ∪ KH ∪ KC := by
    intro T hTp
    have hTQ := (mem_powersetCard.mp hTp).1
    have hTc := (mem_powersetCard.mp hTp).2
    by_cases hTM : T ∈ M
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hTM))
    by_cases hQcM : Q \ T ∈ M
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨Q \ T, hQcM, compl_invol hTQ⟩)))
    have hnot : ¬ F.Shatters T := fun hsh => by
      have := hsh.card_le_vcDim.trans hv; omega
    obtain ⟨P, hPT, hmiss⟩ : ∃ P ⊆ T, ∀ X ∈ F, T ∩ X ≠ P := by
      simp only [Finset.Shatters] at hnot; push Not at hnot; exact hnot
    have hPc_le : P.card ≤ 3 := hTc ▸ card_le_card hPT
    have hPc_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
    rcases hPc_cases with h0 | h1 | h2 | h3
    · have hPe := card_eq_zero.mp h0; subst hPe
      have hQcF : Q \ T ∈ F := by
        by_contra hnF
        exact hQcM (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
          by rw [card_sdiff_of_subset hTQ, hQ, hTc]⟩, hnF⟩)
      exact (hmiss (Q \ T) hQcF (disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right)).elim
    · let S := T \ P
      have hSc : S.card = 2 := by rw [card_sdiff_of_subset hPT, hTc, h1]
      have hSp : S ∈ Q.powersetCard 2 := mem_powersetCard.mpr ⟨sdiff_subset.trans hTQ, hSc⟩
      have hD4 := pair_disj_triple_count hQ hSp
      have hQc_in_D : Q \ T ∈ (Q.powersetCard 3).filter (Disjoint S ·) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
          by rw [card_sdiff_of_subset hTQ, hQ, hTc]⟩,
          disjoint_left.mpr fun j hjS hjQ => (mem_sdiff.mp hjQ).2 (sdiff_subset hjS)⟩
      have herase_sub : ((Q.powersetCard 3).filter (Disjoint S ·)).erase (Q \ T) ⊆
          M.filter (Disjoint S ·) := by
        intro Y hY
        obtain ⟨hne, hYD⟩ := mem_erase.mp hY
        obtain ⟨hYp, hdSY⟩ := mem_filter.mp hYD
        have hYQ := (mem_powersetCard.mp hYp).1
        have hYc := (mem_powersetCard.mp hYp).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hYp, fun hYF => ?_⟩, hdSY⟩
        apply hmiss Y hYF
        have hPY : P ⊆ Y := by
          obtain ⟨p, hp⟩ := card_eq_one.mp h1
          have hpT : p ∈ T := hPT (hp ▸ mem_singleton_self p)
          rw [hp, singleton_subset_iff]
          by_contra hnpY
          have hsub : Y ⊆ Q \ T := fun j hjY => mem_sdiff.mpr ⟨hYQ hjY, fun hjT => by
            by_cases hjp : j = p
            · exact hnpY (hjp ▸ hjY)
            · exact disjoint_left.mp hdSY
                (mem_sdiff.mpr ⟨hjT, by rw [hp, mem_singleton]; exact hjp⟩) hjY⟩
          exact hne (eq_of_subset_of_card_le hsub
            (by rw [card_sdiff_of_subset hTQ, hQ, hTc, hYc]))
        ext j; simp only [mem_inter]
        constructor
        · rintro ⟨hjT, hjY⟩
          by_contra hnjP
          exact disjoint_left.mp hdSY (mem_sdiff.mpr ⟨hjT, hnjP⟩) hjY
        · intro hjP; exact ⟨hPT hjP, hPY hjP⟩
      have hge3 : 3 ≤ (M.filter (Disjoint S ·)).card := by
        have := card_le_card herase_sub
        have := card_erase_add_one hQc_in_D
        omega
      have hle3 : (M.filter (Disjoint S ·)).card ≤ 3 := by
        have hsub : M.filter (Disjoint S ·) ⊆
            ((Q.powersetCard 3).filter (Disjoint S ·)).erase (Q \ T) :=
          fun Y hY => mem_erase.mpr ⟨fun e => hQcM (e ▸ (mem_filter.mp hY).1),
            mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hY).1).1, (mem_filter.mp hY).2⟩⟩
        have := card_le_card hsub
        have := card_erase_add_one hQc_in_D
        omega
      have hSC3 : S ∈ C3 := mem_filter.mpr ⟨hSp, by omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨Q \ T, mem_biUnion.mpr ⟨S, hSC3,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hQc_in_D).1, hQcM⟩,
          (mem_filter.mp hQc_in_D).2⟩⟩, compl_invol hTQ⟩)
    · have hPp : P ∈ Q.powersetCard 2 := mem_powersetCard.mpr ⟨hPT.trans hTQ, h2⟩
      have hK4 := pair_in_triple_count hQ hPp
      have hT_in_K : T ∈ (Q.powersetCard 3).filter (P ⊆ ·) := mem_filter.mpr ⟨hTp, hPT⟩
      have herase_sub : ((Q.powersetCard 3).filter (P ⊆ ·)).erase T ⊆ M.filter (P ⊆ ·) := by
        intro X hX
        obtain ⟨hne, hXK⟩ := mem_erase.mp hX
        obtain ⟨hXp, hPX⟩ := mem_filter.mp hXK
        have hXc := (mem_powersetCard.mp hXp).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hXp, fun hXF => ?_⟩, hPX⟩
        apply hmiss X hXF
        have hsub : P ⊆ T ∩ X := subset_inter hPT hPX
        have hle2 : (T ∩ X).card ≤ 2 := by
          by_contra! hgt
          exact hne ((eq_of_subset_of_card_le inter_subset_right (by omega)).symm.trans
            (eq_of_subset_of_card_le inter_subset_left (by omega)))
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have hge3 : 3 ≤ (M.filter (P ⊆ ·)).card := by
        have := card_le_card herase_sub
        have := card_erase_add_one hT_in_K
        omega
      have hle3 : (M.filter (P ⊆ ·)).card ≤ 3 := by
        have hsub : M.filter (P ⊆ ·) ⊆ ((Q.powersetCard 3).filter (P ⊆ ·)).erase T :=
          fun X hX => mem_erase.mpr ⟨fun e => hTM (e ▸ (mem_filter.mp hX).1),
            mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hX).1).1, (mem_filter.mp hX).2⟩⟩
        have := card_le_card hsub
        have := card_erase_add_one hT_in_K
        omega
      have hPH3 : P ∈ H3 := mem_filter.mpr ⟨hPp, by omega⟩
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P, hPH3,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hTp, hTM⟩, hPT⟩⟩))
    · have hPe := eq_of_subset_of_card_le hPT (by omega)
      rw [hPe] at hmiss
      have hTF : T ∈ F := by by_contra hnF; exact hTM (mem_sdiff.mpr ⟨hTp, hnF⟩)
      exact (hmiss T hTF (inter_self _)).elim
  have h1 := card_le_card hcov
  have h2 := card_union_le (M ∪ M.image (Q \ ·) ∪ KH) KC
  have h3 := card_union_le (M ∪ M.image (Q \ ·)) KH
  have h4 := card_union_le M (M.image (Q \ ·))
  have h5 : (M.image (Q \ ·)).card ≤ M.card := card_image_le
  rw [card_powersetCard, hQ, show Nat.choose 6 3 = 20 by decide] at h1
  omega

private theorem shatter_of_p2_and_p3 {α : Type*} [DecidableEq α]
    {Fc P2 P3 : Finset (Finset α)} {U T : Finset α} {y e : α}
    (hU5 : U.card = 5) (hnyU : y ∉ U) (heU : e ∈ U)
    (hP2F : P2 ⊆ Fc) (hP3F : P3 ⊆ Fc)
    (hye : ({y, e} : Finset α) ∈ P2)
    (hTsub : T ⊆ U.erase e) (hTc : T.card = 3) (hTP3 : T ∈ P3)
    (hP3_e : ∀ X ∈ U.powersetCard 3, e ∈ X → X ∈ P3) :
    Fc.Shatters T := by
  have hTU : T ⊆ U := hTsub.trans (erase_subset _ _)
  have hneT : e ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  intro P hP
  have hPc_le : P.card ≤ 3 := hTc ▸ card_le_card hP
  have hPc_cases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
  rcases hPc_cases with h0 | h1 | h2 | h3
  · have hPe := card_eq_zero.mp h0; subst hPe
    refine ⟨{y, e}, hP2F hye, ?_⟩
    ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
    rintro ⟨hjT, rfl | rfl⟩
    · exact hnyU (hTU hjT)
    · exact hneT hjT
  · have hUTc : (U \ T).card = 2 := by rw [card_sdiff_of_subset hTU, hU5, hTc]
    have hXp : P ∪ (U \ T) ∈ U.powersetCard 3 := mem_powersetCard.mpr
      ⟨union_subset (hP.trans hTU) sdiff_subset, by
        rw [card_union_of_disjoint (disjoint_left.mpr fun j hjP hjU =>
          (mem_sdiff.mp hjU).2 (hP hjP)), h1, hUTc]⟩
    refine ⟨P ∪ (U \ T), hP3F (hP3_e _ hXp (mem_union_right _ (mem_sdiff.mpr ⟨heU, hneT⟩))), ?_⟩
    ext j; simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hjT, hjP | ⟨_, hnjT⟩⟩
      · exact hjP
      · exact (hnjT hjT).elim
    · intro hjP; exact ⟨hP hjP, Or.inl hjP⟩
  · have hXp : insert e P ∈ U.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨heU, hP.trans hTU⟩,
        by rw [card_insert_of_notMem (fun h => hneT (hP h)), h2]⟩
    refine ⟨insert e P, hP3F (hP3_e _ hXp (mem_insert_self _ _)), ?_⟩
    ext j; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hjT, rfl | hjP⟩
      · exact (hneT hjT).elim
      · exact hjP
    · intro hjP; exact ⟨hP hjP, Or.inr hjP⟩
  · have hPe := eq_of_subset_of_card_le hP (by omega); rw [hPe]
    exact ⟨T, hP3F hTP3, inter_self _⟩

theorem six_gap_one_classify {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 6) :
    Layer 2 F ∨
      ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r + 2 ∧
        X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} := by
  let Q := usedPoints F
  have hQ5 : 5 ≤ Q.card := by
    by_contra! hlt
    exact hgap.not_gt (four_gap hac hl hne (Nat.lt_succ_iff.mp hlt))
  have hcomp := six_complete hac hv hl hgap hsize
  have hsh_eq : shadow 2 F = Q.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, A, hA, hEA⟩; exact ⟨hEA.trans (in_used hA), hc⟩
    · rintro ⟨hEQ, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, A, hA, hxA, hyA⟩ := mem_nbr.mp (hcomp x (hEQ hx) y (hEQ hy) hxy.symm)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
        (by rw [card_pair hxy, hEc])
      exact ⟨hEc, A, hA, hE_eq ▸ insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩⟩
  have hsh_card : (shadow 2 F).card = Q.card.choose 2 := by
    rw [hsh_eq, card_powersetCard]
  have hle := (dimension_two_shadow hne hac hv hl).1
  by_cases heq : F.card = (shadow 2 F).card
  · exact Or.inl ((dimension_two_shadow hne hac hv hl).2.mp heq)
  right
  have hF_card : F.card + 1 = Q.card.choose 2 := by omega
  have hno_top : ∀ A ∈ F, A.card ≠ Q.card := fun A hA hAc => by
    have htop : A = Q := eq_of_subset_of_card_le (in_used hA) (by omega)
    have h1 : F.card ≤ 1 := card_le_one.mpr fun B hB C hC =>
      (hac _ hB _ hA ((in_used hB).trans htop.symm.subset)).trans
      (hac _ hC _ hA ((in_used hC).trans htop.symm.subset)).symm
    have h10 : 10 ≤ Q.card.choose 2 := (show 10 = Nat.choose 5 2 by decide).trans_le
      (Nat.choose_le_choose 2 hQ5)
    omega
  have hno_sub1 : ∀ A ∈ F, A.card ≠ Q.card - 1 := fun A hA hAc => by
    have hsub : A ⊆ Q := in_used hA
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp (show (Q \ A).card = 1 by
      rw [card_sdiff_of_subset hsub, hAc]; omega)
    have hxin : ∀ B ∈ F.erase A, x ∈ B := fun B hB => by
      by_contra hnx
      obtain ⟨hneB, hBF⟩ := mem_erase.mp hB
      have hBA : B ⊆ A := fun j hj => by
        by_contra hnj
        have : j ∈ Q \ A := mem_sdiff.mpr ⟨in_used hBF hj, hnj⟩
        rw [hx_eq, mem_singleton] at this; exact hnx (this ▸ hj)
      exact hneB (hac _ hBF _ hA hBA)
    have hsub : usedPoints (F.memberSubfamily x) ⊆ A := fun j hj => by
      obtain ⟨B, hB, hjB⟩ := mem_used.mp hj
      obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hB
      have hjQ : j ∈ Q := in_used hmem (mem_insert_of_mem hjB)
      by_contra hnjA
      have : j ∈ Q \ A := mem_sdiff.mpr ⟨hjQ, hnjA⟩
      rw [hx_eq, mem_singleton] at this; exact hnx (this ▸ hjB)
    have hlk : (F.memberSubfamily x).card ≤ (Q.card - 1).choose ((Q.card - 1) / 2) :=
      (ac_sperner (link_ac hac x)).trans
        ((Nat.choose_le_choose _ ((card_le_card hsub).trans hAc.le)).trans
          (Nat.choose_le_middle _ _))
    have hFe : (F.erase A).card ≤ (F.memberSubfamily x).card := by
      refine card_le_card_of_injOn (·.erase x) (fun B hB => by
        have hBF := (mem_erase.mp hB).2
        exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase (hxin B hB)], notMem_erase _ _⟩)
        (fun B1 h1 B2 h2 he => by
          have := congrArg (insert x) he
          rwa [insert_erase (hxin B1 h1), insert_erase (hxin B2 h2)] at this)
    have hFe_add := card_erase_add_one hA
    have hQ56 : Q.card = 5 ∨ Q.card = 6 := by
      have hQ6 : Q.card ≤ 6 := hsize
      omega
    rcases hQ56 with h5 | h6
    · rw [h5] at hlk hF_card
      rw [show Nat.choose (5 - 1) ((5 - 1) / 2) = 6 by decide] at hlk
      rw [show Nat.choose 5 2 = 10 by decide] at hF_card
      omega
    · rw [h6] at hlk hF_card
      rw [show Nat.choose (6 - 1) ((6 - 1) / 2) = 10 by decide] at hlk
      rw [show Nat.choose 6 2 = 15 by decide] at hF_card
      omega
  have hQ56 : Q.card = 5 ∨ Q.card = 6 := by
    have hQ6 : Q.card ≤ 6 := hsize
    omega
  rcases hQ56 with hQ5_eq | hQ6_eq
  · have hF9 : F.card = 9 := by
      rw [hQ5_eq, show Nat.choose 5 2 = 10 by decide] at hF_card; omega
    have hF3 : F ⊆ Q.powersetCard 3 := fun A hA => by
      have hlo := hl A hA
      have hhi : A.card ≤ 5 := hQ5_eq ▸ card_le_card (in_used hA)
      have := hno_top A hA; have := hno_sub1 A hA
      exact mem_powersetCard.mpr ⟨in_used hA, by omega⟩
    have hmiss : (Q.powersetCard 3 \ F).card = 1 := by
      have := card_sdiff_add_card_eq_card hF3
      rw [card_powersetCard, hQ5_eq, show Nat.choose 5 3 = 10 by decide] at this; omega
    obtain ⟨X, hXeq⟩ := card_eq_one.mp hmiss
    have hXp : X ∈ Q.powersetCard 3 := (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).1
    refine ⟨3, X, le_rfl, by omega, hXp, ?_⟩
    ext A; simp only [mem_sdiff, mem_singleton]
    constructor
    · intro hAF; exact ⟨hF3 hAF, fun e => (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).2 (e ▸ hAF)⟩
    · rintro ⟨hAp, hneX⟩
      by_contra hnF
      have : A ∈ Q.powersetCard 3 \ F := mem_sdiff.mpr ⟨hAp, hnF⟩
      rw [hXeq, mem_singleton] at this; exact hneX this
  · have hF14 : F.card = 14 := by
      rw [hQ6_eq, show Nat.choose 6 2 = 15 by decide] at hF_card; omega
    have hF_34 : ∀ A ∈ F, A.card = 3 ∨ A.card = 4 := fun A hA => by
      have hlo := hl A hA
      have hhi : A.card ≤ 6 := hQ6_eq ▸ card_le_card (in_used hA)
      have := hno_top A hA; have := hno_sub1 A hA
      omega
    have hsubF : ∀ A ∈ F, A ⊆ Q := fun A hA => in_used hA
    let Fc := F.image (Q \ ·)
    have hFc_card : Fc.card = 14 := (compl_card hsubF).trans hF14
    have hFc_ac : IsAC Fc := compl_ac hsubF hac
    have hFc_vc : Fc.vcDim ≤ 2 := compl_vc hsubF hv
    have hFc_23 : ∀ B ∈ Fc, B ⊆ Q ∧ (B.card = 2 ∨ B.card = 3) := fun B hB => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (hsubF A hA), hQ6_eq]
      rcases hF_34 A hA with h3 | h4 <;> omega
    let P2 := Fc.filter fun B => B.card = 2
    let P3 := Fc.filter fun B => B.card = 3
    have hpart : P2.card + P3.card = 14 := by
      have hu : P2 ∪ P3 = Fc := by
        ext B; simp only [mem_union, P2, P3, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hB => (hFc_23 B hB).2.imp (⟨hB, ·⟩) (⟨hB, ·⟩)⟩
      have hd : Disjoint P2 P3 := disjoint_left.mpr fun B h2 h3 => by
        have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
      rw [← card_union_of_disjoint hd, hu, hFc_card]
    by_cases hP3e : P3 = ∅
    · have hF4 : F ⊆ Q.powersetCard 4 := fun A hA => by
        refine mem_powersetCard.mpr ⟨hsubF A hA, ?_⟩
        rcases hF_34 A hA with h3 | h4
        · exfalso
          have hm : Q \ A ∈ P3 := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
            rw [card_sdiff_of_subset (hsubF A hA), hQ6_eq, h3]⟩
          rw [hP3e] at hm; exact notMem_empty _ hm
        · exact h4
      have hmiss : (Q.powersetCard 4 \ F).card = 1 := by
        have := card_sdiff_add_card_eq_card hF4
        rw [card_powersetCard, hQ6_eq, show Nat.choose 6 4 = 15 by decide] at this; omega
      obtain ⟨X, hXeq⟩ := card_eq_one.mp hmiss
      have hXp : X ∈ Q.powersetCard 4 := (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).1
      refine ⟨4, X, by decide, by omega, hXp, ?_⟩
      ext A; simp only [mem_sdiff, mem_singleton]
      constructor
      · intro hAF; exact ⟨hF4 hAF, fun e =>
          (mem_sdiff.mp (hXeq.symm ▸ mem_singleton_self X)).2 (e ▸ hAF)⟩
      · rintro ⟨hAp, hneX⟩
        by_contra hnF
        have : A ∈ Q.powersetCard 4 \ F := mem_sdiff.mpr ⟨hAp, hnF⟩
        rw [hXeq, mem_singleton] at this; exact hneX this
    · exfalso
      have hP3_ne : P3.Nonempty := nonempty_iff_ne_empty.mpr hP3e
      have hP3_ac : IsAC P3 := hFc_ac.subfamily (filter_subset _ _)
      have hP3_vc : P3.vcDim ≤ 2 := subfamily_vc hFc_vc (filter_subset _ _)
      have hP3_l : Large 2 P3 := fun B hB => (mem_filter.mp hB).2.ge
      have hP2_sub : P2 ⊆ Q.powersetCard 2 := fun B hB =>
        mem_powersetCard.mpr ⟨(hFc_23 B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
      have hP3sh_sub : shadow 2 P3 ⊆ Q.powersetCard 2 := fun E hE => by
        obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
        exact mem_powersetCard.mpr ⟨hEB.trans (hFc_23 B (mem_filter.mp hB).1).1, hEc⟩
      have hdisj : Disjoint P2 (shadow 2 P3) := disjoint_left.mpr fun E h2 h3 => by
        obtain ⟨_, B, hB, hEB⟩ := mem_shadow.mp h3
        have hEq := hFc_ac _ (mem_filter.mp h2).1 _ (mem_filter.mp hB).1 hEB
        have h1 := (mem_filter.mp h2).2
        have h2' := (mem_filter.mp hB).2
        rw [hEq] at h1; omega
      have hsum15 : P2.card + (shadow 2 P3).card ≤ 15 := by
        have := card_le_card (union_subset hP2_sub hP3sh_sub)
        rwa [card_union_of_disjoint hdisj, card_powersetCard, hQ6_eq,
          show Nat.choose 6 2 = 15 by decide] at this
      have hP3_gap : (shadow 2 P3).card ≤ P3.card + 1 := by omega
      let U := usedPoints P3
      have hUQ : U ⊆ Q := fun j hj => by
        obtain ⟨B, hB, hjB⟩ := mem_used.mp hj
        exact (hFc_23 B (mem_filter.mp hB).1).1 hjB
      have hU5 : 5 ≤ U.card := by
        by_contra! hlt
        exact hP3_gap.not_gt (four_gap hP3_ac hP3_l hP3_ne (Nat.lt_succ_iff.mp hlt))
      have hU_le6 : U.card ≤ 6 := hQ6_eq ▸ card_le_card hUQ
      have hP3_comp := six_complete hP3_ac hP3_vc hP3_l hP3_gap hU_le6
      have hP3_sh_eq : shadow 2 P3 = U.powersetCard 2 := by
        ext E; simp only [mem_shadow, mem_powersetCard]
        constructor
        · rintro ⟨hc, B, hB, hEB⟩; exact ⟨hEB.trans (in_used hB), hc⟩
        · rintro ⟨hEU, hEc⟩
          obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
          obtain ⟨_, B, hB, hxB, hyB⟩ := mem_nbr.mp (hP3_comp x (hEU hx) y (hEU hy) hxy.symm)
          have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
            (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
            (by rw [card_pair hxy, hEc])
          exact ⟨hEc, B, hB, hE_eq ▸ insert_subset_iff.mpr ⟨hxB, singleton_subset_iff.mpr hyB⟩⟩
      by_cases hU6 : U.card = 6
      · have hU_eq_Q : U = Q := eq_of_subset_of_card_le hUQ (by omega)
        have h15 : (shadow 2 P3).card = 15 := by
          rw [hP3_sh_eq, hU_eq_Q, card_powersetCard, hQ6_eq]; decide
        have hP3_14 : P3.card = 14 := by omega
        have hP3_subQ : P3 ⊆ Q.powersetCard 3 := fun B hB =>
          mem_powersetCard.mpr ⟨(hFc_23 B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
        have := three_uniform_six_le_13 hP3_subQ hQ6_eq hP3_vc
        omega
      · have hU5_eq : U.card = 5 := by omega
        have hP3_subU : P3 ⊆ U.powersetCard 3 := fun B hB =>
          mem_powersetCard.mpr ⟨in_used hB, (mem_filter.mp hB).2⟩
        have hP3_le10 : P3.card ≤ 10 := (card_le_card hP3_subU).trans
          (by rw [card_powersetCard, hU5_eq]; decide)
        have hsh10 : (shadow 2 P3).card = 10 := by
          rw [hP3_sh_eq, card_powersetCard, hU5_eq]; decide
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp (show (Q \ U).card = 1 by
          rw [card_sdiff_of_subset hUQ, hQ6_eq, hU5_eq])
        have hyQ : y ∈ Q := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).1
        have hnyU : y ∉ U := (mem_sdiff.mp (hy_eq.symm ▸ mem_singleton_self y)).2
        have hP2_sub_y : P2 ⊆ U.image (fun e => ({y, e} : Finset α)) := fun E hE => by
          obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp (hP2_sub hE)
          have hnotU : ¬ E ⊆ U := fun hsU => disjoint_left.mp hdisj hE
            (hP3_sh_eq.symm ▸ mem_powersetCard.mpr ⟨hsU, hEc⟩)
          obtain ⟨z, hzE, hznU⟩ := not_subset.mp hnotU
          have hzy : z = y := mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hEQ hzE, hznU⟩)
          rw [hzy] at hzE
          obtain ⟨e, he⟩ := card_eq_one.mp (show (E.erase y).card = 1 by
            have := card_erase_add_one hzE; omega)
          have hem : e ∈ E.erase y := he ▸ mem_singleton_self e
          have heU : e ∈ U := by
            by_contra hneU
            have : e ∈ Q \ U := mem_sdiff.mpr ⟨hEQ (mem_of_mem_erase hem), hneU⟩
            rw [hy_eq, mem_singleton] at this; exact (mem_erase.mp hem).1 this
          exact mem_image.mpr ⟨e, heU, by rw [← insert_erase hzE, he]⟩
        by_cases hP3_10 : P3.card = 10
        · have hP3_eq : P3 = U.powersetCard 3 := eq_of_subset_of_card_le hP3_subU
            (by rw [card_powersetCard, hU5_eq, hP3_10]; decide)
          obtain ⟨E, hE⟩ := card_pos.mp (by omega : 0 < P2.card)
          obtain ⟨e, heU, rfl⟩ := mem_image.mp (hP2_sub_y hE)
          obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (show 3 ≤ (U.erase e).card by
            have := card_erase_add_one heU; omega)
          have hsh := shatter_of_p2_and_p3 hU5_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
            hE hTsub hTc (hP3_eq.symm ▸ mem_powersetCard.mpr ⟨hTsub.trans (erase_subset _ _), hTc⟩)
            (fun X hXp _ => by change X ∈ P3; rw [hP3_eq]; exact hXp)
          have := hsh.card_le_vcDim.trans hFc_vc; omega
        · have hP3_9 : P3.card = 9 := by omega
          have hP2_5 : P2.card = 5 := by omega
          have hP2_eq : P2 = U.image (fun e => ({y, e} : Finset α)) := eq_of_subset_of_card_le
            hP2_sub_y (card_image_le.trans (by omega))
          have hmiss : (U.powersetCard 3 \ P3).card = 1 := by
            have := card_sdiff_add_card_eq_card hP3_subU
            rw [card_powersetCard, hU5_eq, show Nat.choose 5 3 = 10 by decide] at this; omega
          obtain ⟨X', hX'eq⟩ := card_eq_one.mp hmiss
          have hX'p : X' ∈ U.powersetCard 3 :=
            (mem_sdiff.mp (hX'eq.symm ▸ mem_singleton_self X')).1
          obtain ⟨hX'U, hX'c⟩ := mem_powersetCard.mp hX'p
          obtain ⟨e, he⟩ := card_pos.mp (show 0 < (U \ X').card by
            rw [card_sdiff_of_subset hX'U, hU5_eq, hX'c]; decide)
          have heU : e ∈ U := (mem_sdiff.mp he).1
          have hneX' : e ∉ X' := (mem_sdiff.mp he).2
          have hP3_e : ∀ X ∈ U.powersetCard 3, e ∈ X → X ∈ P3 := fun X hXp heX => by
            by_contra hnP
            have : X ∈ U.powersetCard 3 \ P3 := mem_sdiff.mpr ⟨hXp, hnP⟩
            rw [hX'eq, mem_singleton] at this
            exact hneX' (this ▸ heX)
          obtain ⟨T, hTne⟩ := card_pos.mp (show 0 < ((U.erase e).powersetCard 3 \ {X'}).card by
            have := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr
              (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hX'U, hneX'⟩, hX'c⟩) :
              ({X'} : Finset (Finset α)) ⊆ (U.erase e).powersetCard 3)
            rw [card_singleton, card_powersetCard,
              show (U.erase e).card = 4 by have := card_erase_add_one heU; omega,
              show Nat.choose 4 3 = 4 by decide] at this
            omega)
          obtain ⟨hTp, hTne'⟩ := mem_sdiff.mp hTne
          obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hTp
          have hTP3 : T ∈ P3 := by
            by_contra hnP
            have : T ∈ U.powersetCard 3 \ P3 := mem_sdiff.mpr
              ⟨mem_powersetCard.mpr ⟨hTsub.trans (erase_subset _ _), hTc⟩, hnP⟩
            rw [hX'eq, mem_singleton] at this
            exact hTne' (mem_singleton.mpr this)
          have hsh := shatter_of_p2_and_p3 hU5_eq hnyU heU (filter_subset _ _) (filter_subset _ _)
            (hP2_eq.symm ▸ mem_image_of_mem _ heU) hTsub hTc hTP3 hP3_e
          have := hsh.card_le_vcDim.trans hFc_vc; omega

end VCShadow.Sections
#print axioms VCShadow.Sections.three_uniform_six_le_13
#print axioms VCShadow.Sections.six_gap_one_classify
