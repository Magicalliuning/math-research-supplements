import FiveShatter

/-!
# Gap-one completeness on seven points

For a VC-dimension at most two antichain whose members have size at least three
and whose pair shadow exceeds its cardinality by at most one, the pair shadow
graph is complete on the used points whenever at most seven points are used.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F L M C : Finset (Finset α)}
  {W Q T E : Finset α} {u v x y : α}

private theorem shatters_mono' {G : Finset (Finset α)} (hsub : L ⊆ G)
    (h : L.Shatters E) : G.Shatters E := fun S hS => by
  obtain ⟨A, ha, he⟩ := h hS; exact ⟨A, hsub ha, he⟩

private theorem shadow_two_ge_three (_hac : IsAC L) (hl : Large 1 L) (h3 : 3 ≤ L.card) :
    3 ≤ (shadow 2 L).card := by
  by_cases hbig : ∃ A ∈ L, 3 ≤ A.card
  · obtain ⟨A, ha, hA3⟩ := hbig
    have hsub : A.powersetCard 2 ⊆ shadow 2 L := fun S hS =>
      mem_shadow.mpr ⟨(mem_powersetCard.mp hS).2, A, ha, (mem_powersetCard.mp hS).1⟩
    have := card_le_card hsub
    rw [card_powersetCard] at this
    exact (show 3 ≤ Nat.choose 3 2 by decide).trans ((Nat.choose_le_choose _ hA3).trans this)
  · push Not at hbig
    have hsub : L ⊆ shadow 2 L := fun A ha =>
      mem_shadow.mpr ⟨by have := hl A ha; have := hbig A ha; omega, A, ha, Subset.rfl⟩
    exact h3.trans (card_le_card hsub)

private theorem shatters_pair_of_link (hx : x ∉ E) (h : (L.memberSubfamily x).Shatters E) :
    L.Shatters E := by
  intro S hS
  obtain ⟨B, hb, he⟩ := h hS
  obtain ⟨hmem, _⟩ := mem_memberSubfamily.mp hb
  refine ⟨insert x B, hmem, ?_⟩
  rwa [inter_insert_of_notMem hx]

private theorem mem_shatteredPairs_sub (hs : usedPoints M ⊆ Q)
    (hE : E ∈ shatteredPairs M) : E ⊆ Q := by
  obtain ⟨A, ha, hA⟩ := (mem_shatterer.mp (mem_filter.mp hE).1).exists_superset
  exact hA.trans ((in_used ha).trans hs)

private theorem large_one_of_five_on_four (hac : IsAC M) (hs : usedPoints M ⊆ Q)
    (hq : Q.card = 4) (hm : 5 ≤ M.card) : Large 1 M := by
  intro A ha
  by_contra! hlt
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hle : M.card ≤ 1 := card_le_one.mpr fun B hb C hc =>
      (hac _ ha _ hb (empty_subset _)).symm.trans (hac _ ha _ hc (empty_subset _))
    omega
  · obtain ⟨a, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hne; omega : A.card = 1)
    have hq3 : (Q.erase a).card = 3 := by
      have := card_erase_add_one (hs (in_used ha (mem_singleton_self a))); omega
    have hsub : usedPoints (M.erase {a}) ⊆ Q.erase a := by
      intro j hj
      obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
      obtain ⟨hne', hB⟩ := mem_erase.mp hb
      have hna : a ∉ B := fun haB => hne' (hac _ ha _ hB (singleton_subset_iff.mpr haB)).symm
      exact mem_erase.mpr ⟨fun e => hna (e ▸ hjb), hs (in_used hB hjb)⟩
    have h3 : (M.erase {a}).card ≤ 3 :=
      small_ac (hac.subfamily (erase_subset _ _)) ((card_le_card hsub).trans hq3.le)
    have := card_erase_add_one ha
    omega

theorem four_link_shatters (hac : IsAC M) (hs : usedPoints M ⊆ Q) (hq : Q.card = 4) :
    (M.card = 6 → 6 ≤ (shatteredPairs M).card) ∧
    (M.card = 5 → 4 ≤ (shatteredPairs M).card) := by
  have helper (hm : 5 ≤ M.card) :
      M.card ≤ (shatteredPairs M).card + (Q.powersetCard 2 \ M).card ∧ M ⊆ Q.powersetCard 2 := by
    have hl := large_one_of_five_on_four hac hs hq hm
    have hu4 : (usedPoints M).card ≤ 4 := (card_le_card hs).trans hq.le
    obtain ⟨he, hsub⟩ := dense_four hac hl hu4 (by omega)
    have hqeq : usedPoints M = Q := eq_of_subset_of_card_le hs (hq.le.trans he.ge)
    rw [hqeq] at hsub
    let bad := (Q.powersetCard 2 \ M).image fun E => Q \ E
    have hinc : M \ bad ⊆ shatteredPairs M := by
      intro E hE
      obtain ⟨hEM, hnb⟩ := mem_sdiff.mp hE
      have hcomp : Q \ E ∈ M := by
        by_contra hc
        obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp (hsub hEM)
        have hmem : Q \ E ∈ Q.powersetCard 2 \ M :=
          mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, by
            rw [card_sdiff_of_subset hEQ, hq, hEc]⟩, hc⟩
        apply hnb
        refine mem_image.mpr ⟨Q \ E, hmem, ?_⟩
        ext i; simp only [mem_sdiff]
        have := @hEQ i; tauto
      exact mem_filter.mpr ⟨mem_shatterer.mpr (dense_shatters hsub hq hm hEM hcomp),
        (mem_powersetCard.mp (hsub hEM)).2⟩
    have h1 := card_le_card hinc
    have h2 : M.card ≤ (M \ bad).card + bad.card := by
      have := card_sdiff_add_card_inter M bad
      have := card_le_card (inter_subset_right (s₁ := M) (s₂ := bad))
      omega
    have h3 : bad.card ≤ (Q.powersetCard 2 \ M).card := card_image_le
    exact ⟨by omega, hsub⟩
  constructor
  · intro h6
    obtain ⟨h, hs'⟩ := helper (by omega)
    have hc := card_sdiff_add_card_eq_card hs'
    rw [card_powersetCard, hq, show Nat.choose 4 2 = 6 by decide] at hc
    omega
  · intro h5
    obtain ⟨h, hs'⟩ := helper (by omega)
    have hc := card_sdiff_add_card_eq_card hs'
    rw [card_powersetCard, hq, show Nat.choose 4 2 = 6 by decide] at hc
    omega

theorem five_shattered_sharp (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5) :
    (6 ≤ L.card → 4 ≤ (shatteredPairs L).card) ∧
    (6 ≤ L.card → L.card ≤ (shatteredPairs L).card + 2) ∧
    (8 ≤ L.card → L.card ≤ (shatteredPairs L).card) := by
  let a (x : α) := (L.memberSubfamily x).card
  let d (x : α) := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
  have hsum : ∑ x ∈ W, d x = 2 * (shatteredPairs L).card := sum_deg_shat hs
  have hdeg (x : α) (hx : x ∈ W) := deg_shat_ge hac hs hw hx
  have hlink_used (x : α) : usedPoints (L.memberSubfamily x) ⊆ W.erase x := by
    intro j hj
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have homit_used (x : α) : usedPoints (L.nonMemberSubfamily x) ⊆ W.erase x :=
    (omit_used L x).trans (erase_subset_erase x hs)
  have hsplit_ge (x : α) (k : ℕ)
      (hsub : k ≤ (shatteredPairs (L.memberSubfamily x)).card ∨
        k ≤ (shatteredPairs (L.nonMemberSubfamily x)).card) :
      k + d x ≤ (shatteredPairs L).card := by
    let Dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).image
      fun i => ({x, i} : Finset α)
    have hinj : Set.InjOn (fun i => ({x, i} : Finset α))
        ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L) := by
      intro i hi j _ he
      have hne := (mem_erase.mp (mem_filter.mp hi).1).1
      dsimp only at he
      have hm : i ∈ ({x, j} : Finset α) := by
        rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have hDx_card : Dx.card = d x := card_image_of_injOn hinj
    have hDx_sub : Dx ⊆ shatteredPairs L := by
      intro E hE
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      exact (mem_filter.mp hi).2
    have hmem_x : ∀ E ∈ Dx, x ∈ E := by
      intro E hE; obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact mem_insert_self _ _
    rcases hsub with hm | hn
    · have hM_sub : shatteredPairs (L.memberSubfamily x) ⊆ shatteredPairs L := by
        intro E hE
        have hEx : x ∉ E :=
          fun h => (mem_erase.mp (mem_shatteredPairs_sub (hlink_used x) hE h)).1 rfl
        exact mem_filter.mpr ⟨mem_shatterer.mpr
          (shatters_pair_of_link hEx (mem_shatterer.mp (mem_filter.mp hE).1)),
          (mem_filter.mp hE).2⟩
      have hdisj : Disjoint (shatteredPairs (L.memberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 =>
          (mem_erase.mp (mem_shatteredPairs_sub (hlink_used x) h1 (hmem_x E h2))).1 rfl
      have hle := card_le_card (union_subset hM_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle
      omega
    · have hN_sub : shatteredPairs (L.nonMemberSubfamily x) ⊆ shatteredPairs L := by
        intro E hE
        exact mem_filter.mpr ⟨mem_shatterer.mpr
          (shatters_mono' (omit_sub L x) (mem_shatterer.mp (mem_filter.mp hE).1)),
          (mem_filter.mp hE).2⟩
      have hdisj : Disjoint (shatteredPairs (L.nonMemberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 =>
          (mem_erase.mp (mem_shatteredPairs_sub (homit_used x) h1 (hmem_x E h2))).1 rfl
      have hle := card_le_card (union_subset hN_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle
      omega
  have hsharp : 6 ≤ L.card →
      (L.card = 6 → 4 ≤ (shatteredPairs L).card) ∧
      (L.card = 7 → 6 ≤ (shatteredPairs L).card) ∧
      (L.card = 8 → 8 ≤ (shatteredPairs L).card) ∧
      (L.card = 9 → 9 ≤ (shatteredPairs L).card) ∧
      (L.card = 10 → 10 ≤ (shatteredPairs L).card) := by
    intro h6
    have h5sum (k : ℕ) (hk : ∀ x ∈ W, k ≤ d x) : 5 * k ≤ 2 * (shatteredPairs L).card := by
      rw [← hsum]
      calc 5 * k = ∑ _x ∈ W, k := by rw [sum_const, hw, smul_eq_mul]
        _ ≤ ∑ x ∈ W, d x := sum_le_sum hk
    have hq4 (x : α) (hx : x ∈ W) : (W.erase x).card = 4 := by
      have := card_erase_add_one hx; omega
    have hside (x : α) (hx : x ∈ W) (hc : (L.memberSubfamily x).card = 6 ∨
        (L.nonMemberSubfamily x).card = 6) : 6 + d x ≤ (shatteredPairs L).card := by
      refine hsplit_ge x 6 ?_
      rcases hc with h | h
      · exact Or.inl ((four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).1 h)
      · exact Or.inr ((four_link_shatters (hac.subfamily (omit_sub L x))
          (homit_used x) (hq4 x hx)).1 h)
    have hside5 (x : α) (hx : x ∈ W) (hc : (L.memberSubfamily x).card = 5 ∨
        (L.nonMemberSubfamily x).card = 5) : 4 + d x ≤ (shatteredPairs L).card := by
      refine hsplit_ge x 4 ?_
      rcases hc with h | h
      · exact Or.inl ((four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).2 h)
      · exact Or.inr ((four_link_shatters (hac.subfamily (omit_sub L x))
          (homit_used x) (hq4 x hx)).2 h)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hN
      by_cases h5 : ∃ x ∈ W, 5 ≤ a x ∨ 5 ≤ (L.nonMemberSubfamily x).card
      · obtain ⟨x, hx, hh⟩ := h5
        obtain ⟨hc, ha6, hb6, _, _, _, _⟩ := hdeg x hx
        dsimp only [a] at hh
        by_cases h6' : (L.memberSubfamily x).card = 6 ∨ (L.nonMemberSubfamily x).card = 6
        · have := hside x hx h6'; omega
        · have := hside5 x hx (by omega); omega
      · push Not at h5
        have h := h5sum 2 fun x hx => by
          obtain ⟨hc, _, _, h22, _, _, _⟩ := hdeg x hx
          have := h5 x hx
          dsimp only [a, d] at *
          exact h22 (by omega) (by omega) (by omega)
        omega
    · intro hN
      by_cases h6e : ∃ x ∈ W, a x = 6 ∨ (L.nonMemberSubfamily x).card = 6
      · obtain ⟨x, hx, hh⟩ := h6e
        dsimp only [a] at hh
        have := hside x hx hh; omega
      · push Not at h6e
        by_cases h5e : ∃ x ∈ W, a x = 5 ∨ (L.nonMemberSubfamily x).card = 5
        · obtain ⟨x, hx, hh⟩ := h5e
          obtain ⟨hc, _, _, h22, _, _, _⟩ := hdeg x hx
          dsimp only [a, d] at *
          have hd2 : 2 ≤ d x := h22 (by omega) (by omega) (by omega)
          have := hside5 x hx hh; omega
        · push Not at h5e
          have h := h5sum 3 fun x hx => by
            obtain ⟨hc, _, _, _, h34, h43, _⟩ := hdeg x hx
            have := h6e x hx; have := h5e x hx
            dsimp only [a, d] at *
            by_cases h3 : (L.memberSubfamily x).card = 3
            · exact h34 (by omega) (by omega)
            · exact h43 (by omega) (by omega)
          omega
    · intro hN
      by_cases h6e : ∃ x ∈ W, a x = 6 ∨ (L.nonMemberSubfamily x).card = 6
      · obtain ⟨x, hx, hh⟩ := h6e
        obtain ⟨hc, _, _, h22, _, _, _⟩ := hdeg x hx
        dsimp only [a, d] at *
        have hd2 : 2 ≤ d x := h22 (by omega) (by omega) (by omega)
        have := hside x hx hh; omega
      · push Not at h6e
        have h := h5sum 3 fun x hx => by
          obtain ⟨hc, ha6, hb6, _, h34, h43, _⟩ := hdeg x hx
          have := h6e x hx
          dsimp only [a, d] at *
          by_cases h3 : (L.memberSubfamily x).card ≤ 4
          · exact h34 (by omega) (by omega)
          · exact h43 (by omega) (by omega)
        omega
    · intro hN
      by_cases h6e : ∃ x ∈ W, a x = 6 ∨ (L.nonMemberSubfamily x).card = 6
      · obtain ⟨x, hx, hh⟩ := h6e
        obtain ⟨hc, _, _, _, h34, h43, _⟩ := hdeg x hx
        dsimp only [a, d] at *
        have hd3 : 3 ≤ d x := by
          rcases hh with h | h
          · exact h43 (by omega) (by omega)
          · exact h34 (by omega) (by omega)
        have := hside x hx hh; omega
      · push Not at h6e
        have h := h5sum 4 fun x hx => by
          obtain ⟨hc, ha6, hb6, _, _, _, h44⟩ := hdeg x hx
          have := h6e x hx
          dsimp only [a, d] at *
          exact h44 (by omega) (by omega)
        omega
    · intro hN
      have h := h5sum 4 fun x hx => by
        obtain ⟨hc, ha6, hb6, _, _, _, h44⟩ := hdeg x hx
        dsimp only [a, d] at *
        exact h44 (by omega) (by omega)
      omega
  have hN10 : L.card ≤ 10 := by
    have hc : (usedPoints L).card ≤ 5 := hw ▸ card_le_card hs
    exact (ac_sperner hac).trans
      ((Nat.choose_le_choose _ hc).trans ((Nat.choose_le_middle _ 5).trans (by decide)))
  refine ⟨fun h6 => ?_, fun h6 => ?_, fun h8 => ?_⟩
  · obtain ⟨f6, f7, f8, f9, f10⟩ := hsharp h6
    have : L.card = 6 ∨ L.card = 7 ∨ L.card = 8 ∨ L.card = 9 ∨ L.card = 10 := by omega
    rcases this with h | h | h | h | h
    · exact f6 h
    · have := f7 h; omega
    · have := f8 h; omega
    · have := f9 h; omega
    · have := f10 h; omega
  · obtain ⟨f6, f7, f8, f9, f10⟩ := hsharp h6
    have : L.card = 6 ∨ L.card = 7 ∨ L.card = 8 ∨ L.card = 9 ∨ L.card = 10 := by omega
    rcases this with h | h | h | h | h
    · have := f6 h; omega
    · have := f7 h; omega
    · have := f8 h; omega
    · have := f9 h; omega
    · have := f10 h; omega
  · obtain ⟨_, _, f8, f9, f10⟩ := hsharp (by omega)
    have : L.card = 8 ∨ L.card = 9 ∨ L.card = 10 := by omega
    rcases this with h | h | h
    · have := f8 h; omega
    · have := f9 h; omega
    · have := f10 h; omega

private theorem four_set_blocks (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    {A : Finset α} (ha : A ∈ L) (hA4 : A.card = 4) :
    ∃ w ∈ W, w ∉ A ∧ (∀ B ∈ L.erase A, w ∈ B) ∧ L.card ≤ 7 ∧
      (5 ≤ L.card → (A.filter fun i => ({w, i} : Finset α) ∈ shadow 2 L).card = 4) := by
  obtain ⟨w, hw_mem⟩ := card_eq_one.mp (show (W \ A).card = 1 by
    rw [card_sdiff_of_subset ((in_used ha).trans hs), hw, hA4])
  have hw_sdiff : w ∈ W \ A := hw_mem.symm ▸ mem_singleton_self w
  have hwW : w ∈ W := (mem_sdiff.mp hw_sdiff).1
  have hnwA : w ∉ A := (mem_sdiff.mp hw_sdiff).2
  have hwin (B : Finset α) (hb : B ∈ L.erase A) : w ∈ B := by
    by_contra hnwB
    obtain ⟨hne, hBL⟩ := mem_erase.mp hb
    have hBA : B ⊆ A := fun j hj => by
      have hjW : j ∈ W := hs (in_used hBL hj)
      by_contra hnj
      have : j ∈ W \ A := mem_sdiff.mpr ⟨hjW, hnj⟩
      rw [hw_mem, mem_singleton] at this
      exact hnwB (this ▸ hj)
    exact hne (hac _ hBL _ ha hBA)
  let M := (L.erase A).image (·.erase w)
  have hcard : M.card = (L.erase A).card :=
    card_image_of_injOn fun B hb C hc he => by
      have h1 := insert_erase (hwin B hb)
      have h2 := insert_erase (hwin C hc)
      exact h1.symm.trans ((congrArg (insert w) he).trans h2)
  have hMac : IsAC M := by
    intro X hx Y hy hxy
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hy
    have hBC : B ⊆ C := by
      intro j hj
      by_cases hjw : j = w
      · exact hjw ▸ hwin C hc
      · exact mem_of_mem_erase (hxy (mem_erase.mpr ⟨hjw, hj⟩))
    exact congrArg (·.erase w) (hac _ (mem_erase.mp hb).2 _ (mem_erase.mp hc).2 hBC)
  have hMsub : usedPoints M ⊆ A := by
    intro j hj
    obtain ⟨X, hx, hjX⟩ := mem_used.mp hj
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hx
    have hne : j ≠ w := (mem_erase.mp hjX).1
    have hjW : j ∈ W := hs (in_used (mem_erase.mp hb).2 (mem_of_mem_erase hjX))
    by_contra hnj
    have : j ∈ W \ A := mem_sdiff.mpr ⟨hjW, hnj⟩
    rw [hw_mem, mem_singleton] at this
    exact hne this
  have hM6 : M.card ≤ 6 := (ac_sperner hMac).trans
    ((Nat.choose_le_choose _ ((card_le_card hMsub).trans hA4.le)).trans
      ((Nat.choose_le_middle _ 4).trans (by decide)))
  have hLe : (L.erase A).card + 1 = L.card := card_erase_add_one ha
  refine ⟨w, hwW, hnwA, hwin, by omega, fun h5 => ?_⟩
  let S := A.filter fun i => ({w, i} : Finset α) ∈ shadow 2 L
  have hMS : usedPoints M ⊆ S := by
    intro j hj
    obtain ⟨X, hx, hjX⟩ := mem_used.mp hj
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hx
    have hne : j ≠ w := (mem_erase.mp hjX).1
    have hjB : j ∈ B := mem_of_mem_erase hjX
    exact mem_filter.mpr ⟨hMsub hj, mem_shadow.mpr ⟨card_pair hne.symm, B,
      (mem_erase.mp hb).2, insert_subset_iff.mpr ⟨hwin B hb, singleton_subset_iff.mpr hjB⟩⟩⟩
  have hSc : S.card ≤ 4 := (card_le_card (filter_subset _ _)).trans hA4.le
  by_contra! hlt
  have hS3 : S.card ≤ 3 := by change S.card ≠ 4 at hlt; omega
  have h3 : (usedPoints M).card ≤ 3 := (card_le_card hMS).trans hS3
  have := small_ac hMac h3
  omega

theorem five_shadow_ge (hac : IsAC L) (hl : Large 1 L) (hs : usedPoints L ⊆ W)
    (hw : W.card = 5) : L.card ≤ (shadow 2 L).card := by
  by_cases h1 : L.card ≤ 1
  · rcases L.eq_empty_or_nonempty with rfl | ⟨A, ha⟩
    · simp
    · obtain ⟨E, hEA, hEc⟩ := exists_subset_card_eq (hl A ha)
      have : 1 ≤ (shadow 2 L).card := card_pos.mpr ⟨E, mem_shadow.mpr ⟨hEc, A, ha, hEA⟩⟩
      omega
  by_cases h5 : ∃ A ∈ L, A.card = 5
  · obtain ⟨A, ha, hA5⟩ := h5
    have htop := eq_of_subset_of_card_le ((in_used ha).trans hs) (by omega)
    have : L.card ≤ 1 := card_le_one.mpr fun B hb C hc =>
      (hac _ hb _ ha (((in_used hb).trans hs).trans htop.symm.subset)).trans
      (hac _ hc _ ha (((in_used hc).trans hs).trans htop.symm.subset)).symm
    omega
  by_cases h4 : ∃ A ∈ L, A.card = 4
  · obtain ⟨A, ha, hA4⟩ := h4
    obtain ⟨w, hwW, hnwA, _, hL7, hS4⟩ := four_set_blocks hac hs hw ha hA4
    have hAp : A.powersetCard 2 ⊆ shadow 2 L :=
      fun E hE => mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, ha, (mem_powersetCard.mp hE).1⟩
    have hAp_c : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, hA4]; decide
    by_cases h6 : L.card ≤ 6
    · have := card_le_card hAp; omega
    · let S := A.filter fun i => ({w, i} : Finset α) ∈ shadow 2 L
      have hSc : S.card = 4 := hS4 (by omega)
      let Ws := S.image fun i => ({w, i} : Finset α)
      have hinj : Set.InjOn (fun i => ({w, i} : Finset α)) S := fun i hi j _ he => by
        have hne : i ≠ w := fun e => hnwA (e ▸ (mem_filter.mp hi).1)
        dsimp only at he
        have hm : i ∈ ({w, j} : Finset α) := by
          rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
      have hWs_sub : Ws ⊆ shadow 2 L := by
        intro E hE; obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
      have hdisj : Disjoint (A.powersetCard 2) Ws := disjoint_left.mpr fun E hE hW => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hW
        exact hnwA ((mem_powersetCard.mp hE).1 (mem_insert_self _ _))
      have hle := card_le_card (union_subset hAp hWs_sub)
      rw [card_union_of_disjoint hdisj, hAp_c, card_image_of_injOn hinj, hSc] at hle
      omega
  · push Not at h5 h4
    let L2 := L.filter fun A => A.card = 2
    let L3 := L.filter fun A => A.card = 3
    have hpart : L.card = L2.card + L3.card := by
      have hu : L2 ∪ L3 = L := by
        ext A; simp only [mem_union, L2, L3, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          have hlo := hl A ha
          have hhi : A.card ≤ 5 := hw ▸ card_le_card ((in_used ha).trans hs)
          have := h5 A ha; have := h4 A ha
          exact (by omega : A.card = 2 ∨ A.card = 3).imp (⟨ha, ·⟩) (⟨ha, ·⟩)
      have hd : Disjoint L2 L3 := disjoint_left.mpr fun A h2 h3 => by
        have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
      rw [← hu, card_union_of_disjoint hd]
    have hL2_sub : L2 ⊆ shadow 2 L := fun A ha =>
      mem_shadow.mpr ⟨(mem_filter.mp ha).2, A, (mem_filter.mp ha).1, Subset.rfl⟩
    have hL3_sub : shadow 2 L3 ⊆ shadow 2 L := shadow_mono (filter_subset _ _)
    have hdisj : Disjoint L2 (shadow 2 L3) := disjoint_left.mpr fun E h2 h3 => by
      obtain ⟨hEL, hEc⟩ := mem_filter.mp h2
      obtain ⟨_, A, hAL3, hEA⟩ := mem_shadow.mp h3
      have hEq := hac _ hEL _ (mem_filter.mp hAL3).1 hEA
      have := (mem_filter.mp hAL3).2
      rw [hEq] at hEc; omega
    have h3le : L3.card ≤ (shadow 2 L3).card := by
      have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := shadow 2 L3) (t := L3) (r := fun E A => E ⊆ A)
      change ∑ E ∈ shadow 2 L3, (L3.filter fun A => E ⊆ A).card =
        ∑ A ∈ L3, ((shadow 2 L3).filter fun E => E ⊆ A).card at hdc
      have hlhs : ∑ E ∈ shadow 2 L3, (L3.filter fun A => E ⊆ A).card ≤
          3 * (shadow 2 L3).card := by
        calc ∑ E ∈ shadow 2 L3, (L3.filter fun A => E ⊆ A).card
            ≤ ∑ _E ∈ shadow 2 L3, 3 := sum_le_sum fun E hE => by
              obtain ⟨hEc, A, hAL3, hEA⟩ := mem_shadow.mp hE
              have hEW : E ⊆ W := hEA.trans ((in_used (mem_filter.mp hAL3).1).trans hs)
              have hinj : Set.InjOn (fun B : Finset α => B \ E) (L3.filter fun B => E ⊆ B) :=
                fun B hb C hc he => by
                  have h1 := union_sdiff_of_subset (mem_filter.mp hb).2
                  have h2 := union_sdiff_of_subset (mem_filter.mp hc).2
                  exact h1.symm.trans ((congrArg (E ∪ ·) he).trans h2)
              have hsub : (L3.filter fun B => E ⊆ B).image (· \ E) ⊆
                  (W \ E).image fun i => ({i} : Finset α) := by
                intro S hS
                obtain ⟨B, hb, rfl⟩ := mem_image.mp hS
                obtain ⟨hBL3, hEB⟩ := mem_filter.mp hb
                obtain ⟨hBL, hBc⟩ := mem_filter.mp hBL3
                have hc1 : (B \ E).card = 1 := by rw [card_sdiff_of_subset hEB, hBc, hEc]
                obtain ⟨i, hi⟩ := card_eq_one.mp hc1
                exact mem_image.mpr ⟨i, sdiff_subset_sdiff ((in_used hBL).trans hs) Subset.rfl
                  (hi.symm ▸ mem_singleton_self i), hi.symm⟩
              have h1 := card_le_card hsub
              rw [card_image_of_injOn hinj] at h1
              exact h1.trans (card_image_le.trans (by rw [card_sdiff_of_subset hEW, hw, hEc]))
          _ = 3 * (shadow 2 L3).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hrhs : ∑ A ∈ L3, ((shadow 2 L3).filter fun E => E ⊆ A).card = 3 * L3.card := by
        calc ∑ A ∈ L3, ((shadow 2 L3).filter fun E => E ⊆ A).card
            = ∑ A ∈ L3, 3 := sum_congr rfl fun A hA => by
              have hEq : ((shadow 2 L3).filter fun E => E ⊆ A) = A.powersetCard 2 := by
                ext E; simp only [mem_filter, mem_powersetCard, mem_shadow]
                exact ⟨fun ⟨⟨hc, _⟩, hs'⟩ => ⟨hs', hc⟩, fun ⟨hs', hc⟩ => ⟨⟨hc, A, hA, hs'⟩, hs'⟩⟩
              rw [hEq, card_powersetCard, (mem_filter.mp hA).2]; decide
          _ = 3 * L3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hle := card_le_card (union_subset hL2_sub hL3_sub)
    rw [card_union_of_disjoint hdisj] at hle
    omega

private theorem pair_degree_sum (hs : usedPoints C ⊆ W) {H : Finset (Finset α)}
    (hH : H = shadow 2 C) :
    ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card = 2 * H.card := by
  have hsub : ∀ E ∈ H, E ⊆ W ∧ E.card = 2 := by
    intro E hE; rw [hH] at hE
    obtain ⟨hc, A, ha, hEA⟩ := mem_shadow.mp hE
    exact ⟨hEA.trans ((in_used ha).trans hs), hc⟩
  calc ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card
      = ∑ x ∈ W, (H.filter fun E => x ∈ E).card := by
        refine sum_congr rfl fun x _ => ?_
        have hi : Set.InjOn (fun i => ({x, i} : Finset α))
            ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H) := by
          intro i hi j _ he
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          dsimp only at he
          have hm : i ∈ ({x, j} : Finset α) := by
            rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        rw [← card_image_of_injOn hi]
        congr 1; ext E; simp only [mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨i, ⟨_, hE⟩, rfl⟩; exact ⟨hE, mem_insert_self _ _⟩
        · rintro ⟨hE, hxE⟩
          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE; have := (hsub E hE).2; omega)
          have hmem : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
          have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
          exact ⟨i, ⟨⟨(mem_erase.mp hmem).1, (hsub E hE).1 (mem_of_mem_erase hmem)⟩,
            hEq ▸ hE⟩, hEq⟩
    _ = ∑ E ∈ H, (W.filter fun x => x ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ _E ∈ H, 2 := sum_congr rfl fun E hE => by
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub E hE).1, (hsub E hE).2]
    _ = 2 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem large_two_five_gap (hac : IsAC C) (hl : Large 2 C) (hs : usedPoints C ⊆ W)
    (hw : W.card = 5) (hpos : 1 ≤ C.card) (h8 : C.card ≤ 8) :
    C.card + 2 ≤ (shadow 2 C).card := by
  by_cases h5 : ∃ A ∈ C, A.card = 5
  · obtain ⟨A, ha, hA5⟩ := h5
    have htop := eq_of_subset_of_card_le ((in_used ha).trans hs) (by omega)
    have h1 : C.card ≤ 1 := card_le_one.mpr fun B hb D hd =>
      (hac _ hb _ ha (((in_used hb).trans hs).trans htop.symm.subset)).trans
      (hac _ hd _ ha (((in_used hd).trans hs).trans htop.symm.subset)).symm
    have h10 : (A.powersetCard 2).card ≤ (shadow 2 C).card := card_le_card fun E hE =>
      mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, ha, (mem_powersetCard.mp hE).1⟩
    rw [card_powersetCard, hA5, show Nat.choose 5 2 = 10 by decide] at h10
    omega
  by_cases h4 : ∃ A ∈ C, A.card = 4
  · obtain ⟨A, ha, hA4⟩ := h4
    obtain ⟨w, _, hnwA, _, hC7, hS4⟩ := four_set_blocks hac hs hw ha hA4
    have hAp : A.powersetCard 2 ⊆ shadow 2 C :=
      fun E hE => mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, ha, (mem_powersetCard.mp hE).1⟩
    have hAp_c : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, hA4]; decide
    by_cases h4c : C.card ≤ 4
    · have := card_le_card hAp; omega
    · let S := A.filter fun i => ({w, i} : Finset α) ∈ shadow 2 C
      have hSc : S.card = 4 := hS4 (by omega)
      let Ws := S.image fun i => ({w, i} : Finset α)
      have hinj : Set.InjOn (fun i => ({w, i} : Finset α)) S := fun i hi j _ he => by
        have hne : i ≠ w := fun e => hnwA (e ▸ (mem_filter.mp hi).1)
        dsimp only at he
        have hm : i ∈ ({w, j} : Finset α) := by
          rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
      have hWs_sub : Ws ⊆ shadow 2 C := by
        intro E hE; obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
      have hdisj : Disjoint (A.powersetCard 2) Ws := disjoint_left.mpr fun E hE hW => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hW
        exact hnwA ((mem_powersetCard.mp hE).1 (mem_insert_self _ _))
      have hle := card_le_card (union_subset hAp hWs_sub)
      rw [card_union_of_disjoint hdisj, hAp_c, card_image_of_injOn hinj, hSc] at hle
      omega
  · push Not at h5 h4
    have hC3 : C ⊆ W.powersetCard 3 := fun A ha => by
      have hlo := hl A ha
      have hhi : A.card ≤ 5 := hw ▸ card_le_card ((in_used ha).trans hs)
      have := h5 A ha; have := h4 A ha
      exact mem_powersetCard.mpr ⟨(in_used ha).trans hs, by omega⟩
    let H := shadow 2 C
    have hdeg_sum : ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card =
        2 * H.card := pair_degree_sum hs rfl
    have hlink_le_choose (x : α) :
        (C.memberSubfamily x).card ≤
          (((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card).choose 2 := by
      let N := (W.erase x).filter fun i => ({x, i} : Finset α) ∈ H
      have hsub : C.memberSubfamily x ⊆ N.powersetCard 2 := by
        intro B hb
        obtain ⟨hBC, hnx⟩ := mem_memberSubfamily.mp hb
        have hBc : B.card = 2 := by
          have := (mem_powersetCard.mp (hC3 hBC)).2
          rw [card_insert_of_notMem hnx] at this; omega
        refine mem_powersetCard.mpr ⟨fun i hi => mem_filter.mpr ⟨
          mem_erase.mpr ⟨fun e => hnx (e ▸ hi), hs (in_used hBC (mem_insert_of_mem hi))⟩,
          mem_shadow.mpr ⟨card_pair (fun e => hnx (e.symm ▸ hi)), insert x B, hBC,
            insert_subset_iff.mpr ⟨mem_insert_self _ _,
              singleton_subset_iff.mpr (mem_insert_of_mem hi)⟩⟩⟩, hBc⟩
      exact (card_le_card hsub).trans_eq (card_powersetCard _ _)
    have homit_le_4 (x : α) (hx : x ∈ W) : (C.nonMemberSubfamily x).card ≤ 4 := by
      have hsub : C.nonMemberSubfamily x ⊆ (W.erase x).powersetCard 3 := fun A ha => by
        obtain ⟨hAC, hnx⟩ := mem_nonMemberSubfamily.mp ha
        exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(in_used hAC).trans hs, hnx⟩,
          (mem_powersetCard.mp (hC3 hAC)).2⟩
      have hle := card_le_card hsub
      rw [card_powersetCard, show (W.erase x).card = 4 by have := card_erase_add_one hx; omega] at hle
      exact hle.trans (by decide)
    have h2_gap (T1 T2 : Finset α) (h1 : T1 ∈ C) (h2 : T2 ∈ C) (hne : T1 ≠ T2) :
        5 ≤ (shadow 2 ({T1, T2} : Finset (Finset α))).card := by
      have h1c := (mem_powersetCard.mp (hC3 h1)).2
      have h2c := (mem_powersetCard.mp (hC3 h2)).2
      have hint : (T1 ∩ T2).card ≤ 2 := by
        by_contra! hgt
        exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega)))
      have heq : shadow 2 ({T1, T2} : Finset (Finset α)) =
          T1.powersetCard 2 ∪ T2.powersetCard 2 := by
        ext E; simp [mem_shadow, mem_powersetCard]; tauto
      have hich : (T1.powersetCard 2 ∩ T2.powersetCard 2).card ≤ 1 := by
        have hEq : T1.powersetCard 2 ∩ T2.powersetCard 2 = (T1 ∩ T2).powersetCard 2 := by
          ext E; simp only [mem_inter, mem_powersetCard, subset_inter_iff]; tauto
        rw [hEq, card_powersetCard]
        have : (T1 ∩ T2).card ≤ 2 := hint
        interval_cases (T1 ∩ T2).card <;> decide
      rw [heq]
      have hui := card_union_add_card_inter (T1.powersetCard 2) (T2.powersetCard 2)
      rw [card_powersetCard, card_powersetCard, h1c, h2c, show Nat.choose 3 2 = 3 by decide] at hui
      omega
    have h3_gap (h3 : 3 ≤ C.card) : 6 ≤ H.card := by
      obtain ⟨T1, h1⟩ := card_pos.mp (by omega : 0 < C.card)
      obtain ⟨T2, h2⟩ := card_pos.mp (show 0 < (C.erase T1).card by
        have := card_erase_add_one h1; omega)
      have h2C := (mem_erase.mp h2).2
      have h12 := (mem_erase.mp h2).1.symm
      obtain ⟨T3, h3m⟩ := card_pos.mp (show 0 < ((C.erase T1).erase T2).card by
        have := card_erase_add_one h1; have := card_erase_add_one h2; omega)
      have h32 := (mem_erase.mp h3m).1.symm
      have h31 := (mem_erase.mp (mem_erase.mp h3m).2).1.symm
      have h3C := (mem_erase.mp (mem_erase.mp h3m).2).2
      have h5' := h2_gap T1 T2 h1 h2C h12
      have hsub12 : shadow 2 ({T1, T2} : Finset (Finset α)) ⊆ H := shadow_mono
        (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2C⟩)
      have hnot : ¬ T3.powersetCard 2 ⊆ shadow 2 ({T1, T2} : Finset (Finset α)) := by
        intro hall
        have h3c := (mem_powersetCard.mp (hC3 h3C)).2
        let P1 := (T3.powersetCard 2).filter (· ⊆ T1)
        let P2 := (T3.powersetCard 2).filter (· ⊆ T2)
        have hcov : T3.powersetCard 2 ⊆ P1 ∪ P2 := fun E hE => by
          obtain ⟨_, A, hA, hEA⟩ := mem_shadow.mp (hall hE)
          simp only [mem_insert, mem_singleton] at hA
          exact hA.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨hE, e ▸ hEA⟩))
            (fun e => mem_union_right _ (mem_filter.mpr ⟨hE, e ▸ hEA⟩))
        have h3p : (T3.powersetCard 2).card = 3 := by rw [card_powersetCard, h3c]; decide
        have hun := (card_le_card hcov).trans (card_union_le P1 P2)
        have htwo (P : Finset (Finset α)) (B : Finset α) (hB : B.card = 3)
            (hP : P ⊆ T3.powersetCard 2) (hPB : ∀ E ∈ P, E ⊆ B) (h2p : 2 ≤ P.card) : T3 = B := by
          obtain ⟨E1, hE1⟩ := card_pos.mp (by omega : 0 < P.card)
          obtain ⟨E2, hE2⟩ := card_pos.mp (show 0 < (P.erase E1).card by
            have := card_erase_add_one hE1; omega)
          have hE2P := (mem_erase.mp hE2).2
          have hne := (mem_erase.mp hE2).1.symm
          have hE1c := (mem_powersetCard.mp (hP hE1)).2
          have hE2c := (mem_powersetCard.mp (hP hE2P)).2
          have hsub : E1 ∪ E2 ⊆ T3 :=
            union_subset (mem_powersetCard.mp (hP hE1)).1 (mem_powersetCard.mp (hP hE2P)).1
          have hlt : 2 < (E1 ∪ E2).card := by
            by_contra! hle
            exact hne ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
              (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
          have hEq := eq_of_subset_of_card_le hsub (by omega)
          exact eq_of_subset_of_card_le (hEq ▸ union_subset (hPB _ hE1) (hPB _ hE2P)) (by omega)
        by_cases h1p : 2 ≤ P1.card
        · exact h31 (htwo P1 T1 (mem_powersetCard.mp (hC3 h1)).2 (filter_subset _ _)
            (fun _ h => (mem_filter.mp h).2) h1p).symm
        · exact h32 (htwo P2 T2 (mem_powersetCard.mp (hC3 h2C)).2 (filter_subset _ _)
            (fun _ h => (mem_filter.mp h).2) (by omega)).symm
      obtain ⟨E, hE3, hEn⟩ := not_subset.mp hnot
      have hEH : E ∈ H := mem_shadow.mpr ⟨(mem_powersetCard.mp hE3).2, T3, h3C,
        (mem_powersetCard.mp hE3).1⟩
      have hlt : (shadow 2 ({T1, T2} : Finset (Finset α))).card < H.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, fun he => hEn (he ▸ hEH)⟩)
      omega
    have hcase : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 ∨ C.card = 4 ∨
        C.card = 5 ∨ C.card = 6 ∨ C.card = 7 ∨ C.card = 8 := by omega
    have hch2 : ∀ n, n ≤ 2 → n.choose 2 ≤ 1 := by intro n hn; interval_cases n <;> decide
    have hch3 : ∀ n, n ≤ 3 → n.choose 2 ≤ 3 := by intro n hn; interval_cases n <;> decide
    rcases hcase with hc | hc | hc | hc | hc | hc | hc | hc
    · obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < C.card)
      have hle : (A.powersetCard 2).card ≤ H.card := card_le_card fun E hE =>
        mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, hA, (mem_powersetCard.mp hE).1⟩
      rw [card_powersetCard, (mem_powersetCard.mp (hC3 hA)).2,
        show Nat.choose 3 2 = 3 by decide] at hle
      change C.card + 2 ≤ H.card; omega
    · obtain ⟨T1, h1⟩ := card_pos.mp (by omega : 0 < C.card)
      obtain ⟨T2, h2⟩ := card_pos.mp (show 0 < (C.erase T1).card by
        have := card_erase_add_one h1; omega)
      have h5' := h2_gap T1 T2 h1 (mem_erase.mp h2).2 (mem_erase.mp h2).1.symm
      have hsub := card_le_card (shadow_mono (d := 2) (insert_subset_iff.mpr
        ⟨h1, singleton_subset_iff.mpr (mem_erase.mp h2).2⟩))
      change (shadow 2 ({T1, T2} : Finset (Finset α))).card ≤ H.card at hsub
      change C.card + 2 ≤ H.card; omega
    · have := h3_gap (by omega); change C.card + 2 ≤ H.card; omega
    · have := h3_gap (by omega); change C.card + 2 ≤ H.card; omega
    · by_contra! hlt
      have hH6 : H.card ≤ 6 := by change H.card < C.card + 2 at hlt; omega
      have hmin : ∃ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card ≤ 2 := by
        by_contra! hall
        have hsum : 5 * 3 ≤ ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card := by
          calc 5 * 3 = ∑ _x ∈ W, 3 := by rw [sum_const, hw, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun x hx => hall x hx
        omega
      obtain ⟨x, hx, hdx⟩ := hmin
      have hlink := (hlink_le_choose x).trans (hch2 _ hdx)
      have homit := homit_le_4 x hx
      have hsplit := card_memberSubfamily_add_card_nonMemberSubfamily x C
      have h4eq : (C.nonMemberSubfamily x).card = 4 := by omega
      have hsub4 : C.nonMemberSubfamily x = (W.erase x).powersetCard 3 :=
        eq_of_subset_of_card_le (fun A ha => by
          obtain ⟨hAC, hnx⟩ := mem_nonMemberSubfamily.mp ha
          exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(in_used hAC).trans hs, hnx⟩,
            (mem_powersetCard.mp (hC3 hAC)).2⟩)
          (by rw [card_powersetCard, show (W.erase x).card = 4 by
            have := card_erase_add_one hx; omega, h4eq]; decide)
      have hall6 : (W.erase x).powersetCard 2 ⊆ H := by
        intro E hE
        obtain ⟨hEsub, hEc⟩ := mem_powersetCard.mp hE
        have hq4 : (W.erase x).card = 4 := by have := card_erase_add_one hx; omega
        obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((W.erase x) \ E).card by
          rw [card_sdiff_of_subset hEsub, hq4, hEc]; decide)
        obtain ⟨hiQ, hinE⟩ := mem_sdiff.mp hi
        have hTmem : insert i E ∈ C := (mem_nonMemberSubfamily.mp (show insert i E ∈ C.nonMemberSubfamily x by
          rw [hsub4, mem_powersetCard]
          exact ⟨insert_subset_iff.mpr ⟨hiQ, hEsub⟩, by rw [card_insert_of_notMem hinE, hEc]⟩)).1
        exact mem_shadow.mpr ⟨hEc, insert i E, hTmem, subset_insert _ _⟩
      have hzero : (W.erase x).filter (fun i => ({x, i} : Finset α) ∈ H) = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
        have hEH := (mem_filter.mp hi).2
        have hnot : ({x, i} : Finset α) ∉ (W.erase x).powersetCard 2 :=
          fun hm => (mem_erase.mp ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))).1 rfl
        have hlt' : ((W.erase x).powersetCard 2).card < H.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hall6, fun he => hnot (he ▸ hEH)⟩)
        rw [card_powersetCard, show (W.erase x).card = 4 by
          have := card_erase_add_one hx; omega, show Nat.choose 4 2 = 6 by decide] at hlt'
        omega
      have hlink0 : (C.memberSubfamily x).card = 0 := by
        have := hlink_le_choose x; rw [hzero, card_empty] at this; exact Nat.eq_zero_of_le_zero this
      omega
    · by_contra! hlt
      have hH7 : H.card ≤ 7 := by change H.card < C.card + 2 at hlt; omega
      have hmin : ∃ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card ≤ 2 := by
        by_contra! hall
        have hsum : 5 * 3 ≤ ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card := by
          calc 5 * 3 = ∑ _x ∈ W, 3 := by rw [sum_const, hw, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun x hx => hall x hx
        omega
      obtain ⟨x, hx, hdx⟩ := hmin
      have hlink := (hlink_le_choose x).trans (hch2 _ hdx)
      have homit := homit_le_4 x hx
      have hsplit := card_memberSubfamily_add_card_nonMemberSubfamily x C
      omega
    · by_contra! hlt
      have hH8 : H.card ≤ 8 := by change H.card < C.card + 2 at hlt; omega
      have hmin : ∃ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card ≤ 3 := by
        by_contra! hall
        have hsum : 5 * 4 ≤ ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card := by
          calc 5 * 4 = ∑ _x ∈ W, 4 := by rw [sum_const, hw, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun x hx => hall x hx
        omega
      obtain ⟨x, hx, hdx⟩ := hmin
      have hlink := (hlink_le_choose x).trans (hch3 _ hdx)
      have hsplit := card_memberSubfamily_add_card_nonMemberSubfamily x C
      by_cases h2 : ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card ≤ 2
      · have := (hlink_le_choose x).trans (hch2 _ h2)
        have := homit_le_4 x hx
        omega
      · have h3e : ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card = 3 := by omega
        let Dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).image fun i => ({x, i} : Finset α)
        have hDx_c : Dx.card = 3 := by
          rw [card_image_of_injOn (fun i hi j _ he => by
            have hne := (mem_erase.mp (mem_filter.mp hi).1).1
            have hm : i ∈ ({x, j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
            exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)), h3e]
        have hDx_sub : Dx ⊆ H := fun E hE => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
        have hnot_all : ¬ (W.erase x).powersetCard 2 ⊆ H := by
          intro hall6
          have hdisj : Disjoint ((W.erase x).powersetCard 2) Dx := disjoint_left.mpr fun E h1 h2 => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp h2
            exact (mem_erase.mp ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))).1 rfl
          have hle := card_le_card (union_subset hall6 hDx_sub)
          rw [card_union_of_disjoint hdisj, hDx_c, card_powersetCard,
            show (W.erase x).card = 4 by have := card_erase_add_one hx; omega,
            show Nat.choose 4 2 = 6 by decide] at hle
          omega
        obtain ⟨E, hEQ, hEnH⟩ := not_subset.mp hnot_all
        obtain ⟨hEsub, hEc⟩ := mem_powersetCard.mp hEQ
        have h2miss : (((W.erase x).powersetCard 3).filter (fun B => E ⊆ B)).card = 2 := by
          have hinj : Set.InjOn (fun i => insert i E) ((W.erase x) \ E : Finset α) :=
            fun i hi j hj he => by
              have hni := (mem_sdiff.mp hi).2
              have hnj := (mem_sdiff.mp hj).2
              change insert i E = insert j E at he
              have hm : i ∈ insert j E := by rw [← he]; exact mem_insert_self _ _
              exact (mem_insert.mp hm).resolve_right hni
          have hEq : ((W.erase x).powersetCard 3).filter (fun B => E ⊆ B) =
              ((W.erase x) \ E).image (fun i => insert i E) := by
            ext B; simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
            constructor
            · rintro ⟨⟨hBQ, hBc⟩, hEB⟩
              obtain ⟨i, hi⟩ := card_eq_one.mp (show (B \ E).card = 1 by
                rw [card_sdiff_of_subset hEB, hBc, hEc])
              have him : i ∈ B \ E := hi ▸ mem_singleton_self i
              exact ⟨i, ⟨hBQ (mem_sdiff.mp him).1, (mem_sdiff.mp him).2⟩, by
                rw [← union_sdiff_of_subset hEB, hi, union_comm]; rfl⟩
            · rintro ⟨i, ⟨hiQ, hinE⟩, rfl⟩
              exact ⟨⟨insert_subset_iff.mpr ⟨hiQ, hEsub⟩,
                by rw [card_insert_of_notMem hinE, hEc]⟩, subset_insert _ _⟩
          rw [hEq, card_image_of_injOn hinj, card_sdiff_of_subset hEsub,
            show (W.erase x).card = 4 by have := card_erase_add_one hx; omega, hEc]
        have hsub_rem : C.nonMemberSubfamily x ⊆
            (W.erase x).powersetCard 3 \ ((W.erase x).powersetCard 3).filter (fun B => E ⊆ B) := by
          intro B hb
          obtain ⟨hBC, hnx⟩ := mem_nonMemberSubfamily.mp hb
          have hBp : B ∈ (W.erase x).powersetCard 3 := mem_powersetCard.mpr
            ⟨subset_erase.mpr ⟨(in_used hBC).trans hs, hnx⟩, (mem_powersetCard.mp (hC3 hBC)).2⟩
          exact mem_sdiff.mpr ⟨hBp, fun hf =>
            hEnH (mem_shadow.mpr ⟨hEc, B, hBC, (mem_filter.mp hf).2⟩)⟩
        have hsd := card_sdiff_add_card_eq_card (filter_subset (fun B => E ⊆ B)
          ((W.erase x).powersetCard 3))
        rw [h2miss, card_powersetCard, show (W.erase x).card = 4 by
          have := card_erase_add_one hx; omega, show Nat.choose 4 3 = 4 by decide] at hsd
        have hrem := card_le_card hsub_rem
        omega
    · by_contra! hlt
      have hH9 : H.card ≤ 9 := by change H.card < C.card + 2 at hlt; omega
      have hnot_all : ¬ W.powersetCard 2 ⊆ H := by
        intro hall10
        have := card_le_card hall10
        rw [card_powersetCard, hw, show Nat.choose 5 2 = 10 by decide] at this
        omega
      obtain ⟨E, hEW, hEnH⟩ := not_subset.mp hnot_all
      obtain ⟨hEsub, hEc⟩ := mem_powersetCard.mp hEW
      have h3miss : ((W.powersetCard 3).filter (fun B => E ⊆ B)).card = 3 := by
        have hinj : Set.InjOn (fun i => insert i E) (W \ E : Finset α) :=
          fun i hi j _ he => by
            have hni := (mem_sdiff.mp hi).2
            dsimp only at he
            have hm : i ∈ insert j E := by rw [← he]; exact mem_insert_self _ _
            exact (mem_insert.mp hm).resolve_right hni
        have hEq : (W.powersetCard 3).filter (fun B => E ⊆ B) =
            (W \ E).image (fun i => insert i E) := by
          ext B; simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
          constructor
          · rintro ⟨⟨hBQ, hBc⟩, hEB⟩
            obtain ⟨i, hi⟩ := card_eq_one.mp (show (B \ E).card = 1 by
              rw [card_sdiff_of_subset hEB, hBc, hEc])
            have him : i ∈ B \ E := hi ▸ mem_singleton_self i
            exact ⟨i, ⟨hBQ (mem_sdiff.mp him).1, (mem_sdiff.mp him).2⟩, by
              rw [← union_sdiff_of_subset hEB, hi, union_comm]; rfl⟩
          · rintro ⟨i, ⟨hiQ, hinE⟩, rfl⟩
            exact ⟨⟨insert_subset_iff.mpr ⟨hiQ, hEsub⟩,
              by rw [card_insert_of_notMem hinE, hEc]⟩, subset_insert _ _⟩
        rw [hEq, card_image_of_injOn hinj, card_sdiff_of_subset hEsub, hw, hEc]
      have hsub_rem : C ⊆ W.powersetCard 3 \ (W.powersetCard 3).filter (fun B => E ⊆ B) := by
        intro B hBC
        exact mem_sdiff.mpr ⟨hC3 hBC, fun hf =>
          hEnH (mem_shadow.mpr ⟨hEc, B, hBC, (mem_filter.mp hf).2⟩)⟩
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun B => E ⊆ B) (W.powersetCard 3))
      rw [h3miss, card_powersetCard, hw, show Nat.choose 5 3 = 10 by decide] at hsd
      have := card_le_card hsub_rem
      omega

private theorem cut_comm (u v : α) (F : Finset (Finset α)) : cut u v F = cut v u F := by
  by_cases huv : u = v
  · subst huv; rfl
  ext A
  simp only [cut, mem_project, mem_insert, not_or]
  constructor
  · rintro ⟨hv, ⟨hu, h | h⟩ | ⟨⟨_, hu⟩, h | h⟩⟩
    · exact ⟨hu, Or.inl ⟨hv, Or.inl h⟩⟩
    · exact ⟨hu, Or.inr ⟨⟨Ne.symm huv, hv⟩, Or.inl h⟩⟩
    · exact ⟨hu, Or.inl ⟨hv, Or.inr h⟩⟩
    · exact ⟨hu, Or.inr ⟨⟨Ne.symm huv, hv⟩, Or.inr (by rwa [insert_comm])⟩⟩
  · rintro ⟨hu, ⟨hv, h | h⟩ | ⟨⟨_, hv⟩, h | h⟩⟩
    · exact ⟨hv, Or.inl ⟨hu, Or.inl h⟩⟩
    · exact ⟨hv, Or.inr ⟨⟨huv, hu⟩, Or.inl h⟩⟩
    · exact ⟨hv, Or.inl ⟨hu, Or.inr h⟩⟩
    · exact ⟨hv, Or.inr ⟨⟨huv, hu⟩, Or.inr (by rwa [insert_comm])⟩⟩

private theorem nonedge_c_sub (u v : α) (F : Finset (Finset α)) :
    (F.nonMemberSubfamily u).nonMemberSubfamily v ⊆ cut u v F := fun _ h => by
  obtain ⟨h1, hv⟩ := mem_nonMemberSubfamily.mp h
  exact mem_project.mpr ⟨hv, Or.inl (omit_project F u h1)⟩

theorem three_way_shat (hv : F.vcDim ≤ 2) (hne : u ≠ v) (hn : v ∉ nbr u F) :
    let A := F.memberSubfamily u
    let B := F.memberSubfamily v
    let C := (F.nonMemberSubfamily u).nonMemberSubfamily v
    let H := shadow 2 (cut u v F)
    Disjoint (shatteredPairs A) (shatteredPairs C) ∧
    Disjoint (shatteredPairs A) (shatteredPairs B) ∧
    Disjoint (shatteredPairs B) (shatteredPairs C) ∧
    shadow 2 A ⊆ H ∧ shadow 2 B ⊆ H ∧ shadow 2 C ⊆ H := by
  intro A B C H
  have hAC : A ⊆ cut u v F := nonedge_section hne hn
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hBC : B ⊆ cut u v F := by rw [cut_comm]; exact nonedge_section hne.symm hn'
  have hCC : C ⊆ cut u v F := nonedge_c_sub u v F
  have hC_sub_Gu : C ⊆ F.nonMemberSubfamily u := omit_sub _ _
  have hC_sub_Gv : C ⊆ F.nonMemberSubfamily v := fun S hS => by
    obtain ⟨hS1, hnv⟩ := mem_nonMemberSubfamily.mp hS
    exact mem_nonMemberSubfamily.mpr ⟨omit_sub _ _ hS1, hnv⟩
  have hB_sh_Gu : ∀ {E}, B.Shatters E → (F.nonMemberSubfamily u).Shatters E := by
    intro E hE
    obtain ⟨S0, hS0, hES0⟩ := hE.exists_superset
    have hvE : v ∉ E := fun h => (mem_memberSubfamily.mp hS0).2 (hES0 h)
    intro T hT
    obtain ⟨S, hS, hEq⟩ := hE hT
    obtain ⟨hSF, _⟩ := mem_memberSubfamily.mp hS
    have hnuS : u ∉ insert v S := fun huS => hn (mem_nbr.mpr
      ⟨hne.symm, insert v S, hSF, huS, mem_insert_self _ _⟩)
    exact ⟨insert v S, mem_nonMemberSubfamily.mpr ⟨hSF, hnuS⟩,
      by rwa [inter_insert_of_notMem hvE]⟩
  refine ⟨?_, ?_, ?_, shadow_mono hAC, shadow_mono hBC, shadow_mono hCC⟩
  · exact disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1)
      (shatters_mono' hC_sub_Gu (mem_shatterer.mp (mem_filter.mp h2).1))
  · exact disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1)
      (hB_sh_Gu (mem_shatterer.mp (mem_filter.mp h2).1))
  · exact disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1)
      (shatters_mono' hC_sub_Gv (mem_shatterer.mp (mem_filter.mp h2).1))

private theorem shatteredPairs_sub_shadow (F : Finset (Finset α)) :
    shatteredPairs F ⊆ shadow 2 F := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  obtain ⟨A, hA, hEA⟩ := (mem_shatterer.mp hsh).exists_superset
  exact mem_shadow.mpr ⟨hEc, A, hA, hEA⟩

private theorem pair_budget_five [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hu : usedPoints (project v F) ⊆ W) (hw : W.card = 5) (hf : 7 ≤ F.card) :
    F.card ≤ 5 + (shatteredPairs (project v F)).card := by
  let P := project v F
  have he : P.card = F.card := ac_project hac v
  have hvc : P.vcDim ≤ 2 := project_vc hv v
  have hlt : P.card < P.shatterer.card := by
    refine lt_of_le_of_ne (card_le_card_shatterer _) fun hh => ?_
    have h := singleton_bound (cube_chain hh (no_long_chain hac v))
    have := card_le_card hu
    change (usedPoints P).card ≤ W.card at this
    omega
  have hsub : P.shatterer ⊆ insert ∅ (W.image fun i => ({i} : Finset α)) ∪ shatteredPairs P := by
    intro S hS
    have hsh := mem_shatterer.mp hS
    have hc := hsh.card_le_vcDim.trans hvc
    by_cases hh : S.card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hS, hh⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact mem_insert_self _ _
    have := card_pos.mpr hn
    obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    obtain ⟨A, ha, hA⟩ := hsh.exists_superset
    exact mem_insert_of_mem (mem_image_of_mem _ (hu (in_used ha (singleton_subset_iff.mp hA))))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (insert ∅ (W.image fun i => ({i} : Finset α))).card ≤ 1 + W.card :=
    (card_insert_le (∅ : Finset α) (W.image fun i => ({i} : Finset α))).trans
      (by have := card_image_le (s := W) (f := fun i => ({i} : Finset α)); omega)
  have h3 : P.card + 1 ≤ P.shatterer.card := hlt
  change F.card ≤ 5 + (shatteredPairs P).card
  omega

private theorem pair_kills_count {k : ℕ} (hW : W.card = k) {E : Finset α}
    (hE : E ∈ W.powersetCard 2) :
    ((W.powersetCard 3).filter (fun B => E ⊆ B)).card = k - 2 := by
  obtain ⟨hEsub, hEc⟩ := mem_powersetCard.mp hE
  have hinj : Set.InjOn (fun i => insert i E) (W \ E : Finset α) := fun i hi j _ he => by
    have hni := (mem_sdiff.mp hi).2
    dsimp only at he
    have hm : i ∈ insert j E := by rw [← he]; exact mem_insert_self _ _
    exact (mem_insert.mp hm).resolve_right hni
  have hEq : (W.powersetCard 3).filter (fun B => E ⊆ B) =
      (W \ E).image (fun i => insert i E) := by
    ext B; simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hBW, hBc⟩, hEB⟩
      obtain ⟨i, hi⟩ := card_eq_one.mp (show (B \ E).card = 1 by
        rw [card_sdiff_of_subset hEB, hBc, hEc])
      have him : i ∈ B \ E := hi ▸ mem_singleton_self i
      exact ⟨i, ⟨hBW (mem_sdiff.mp him).1, (mem_sdiff.mp him).2⟩, by
        rw [← union_sdiff_of_subset hEB, hi, union_comm]; rfl⟩
    · rintro ⟨i, ⟨hiW, hinE⟩, rfl⟩
      exact ⟨⟨insert_subset_iff.mpr ⟨hiW, hEsub⟩,
        by rw [card_insert_of_notMem hinE, hEc]⟩, subset_insert _ _⟩
  rw [hEq, card_image_of_injOn hinj, card_sdiff_of_subset hEsub, hW, hEc]

private theorem two_pairs_share_le_one {E1 E2 : Finset α}
    (h1 : E1 ∈ W.powersetCard 2) (h2 : E2 ∈ W.powersetCard 2) (hne : E1 ≠ E2) :
    (((W.powersetCard 3).filter (fun B => E1 ⊆ B)) ∩
     ((W.powersetCard 3).filter (fun B => E2 ⊆ B))).card ≤ 1 := by
  refine card_le_one.mpr fun B1 hB1 B2 hB2 => ?_
  have hsub1 : E1 ∪ E2 ⊆ B1 := union_subset
    (mem_filter.mp (mem_inter.mp hB1).1).2 (mem_filter.mp (mem_inter.mp hB1).2).2
  have hsub2 : E1 ∪ E2 ⊆ B2 := union_subset
    (mem_filter.mp (mem_inter.mp hB2).1).2 (mem_filter.mp (mem_inter.mp hB2).2).2
  have h1c := (mem_powersetCard.mp h1).2
  have h2c := (mem_powersetCard.mp h2).2
  have hgt : 2 < (E1 ∪ E2).card := by
    by_contra! hle
    exact hne ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  have hB1c := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hB1).1).1).2
  have hB2c := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp hB2).1).1).2
  exact (eq_of_subset_of_card_le hsub1 (by omega)).symm.trans
    (eq_of_subset_of_card_le hsub2 (by omega))

private theorem three_uniform_shadow_bounds (hw : W.card = 5)
    (hC3 : C ⊆ W.powersetCard 3) :
    ((shadow 2 C).card ≤ 8 → C.card ≤ 5) ∧
    ((shadow 2 C).card ≤ 7 → C.card ≤ 4) := by
  let M := W.powersetCard 2 \ shadow 2 C
  have hMsub : shadow 2 C ⊆ W.powersetCard 2 := fun E hE => by
    obtain ⟨hEc, B, hBC, hEB⟩ := mem_shadow.mp hE
    exact mem_powersetCard.mpr ⟨hEB.trans (mem_powersetCard.mp (hC3 hBC)).1, hEc⟩
  have hM_cnt : M.card + (shadow 2 C).card = 10 := by
    have := card_sdiff_add_card_eq_card hMsub
    rwa [card_powersetCard, hw, show Nat.choose 5 2 = 10 by decide] at this
  have hkill_disj (K : Finset (Finset α)) (hK : K ⊆ W.powersetCard 3)
      (hKC : ∀ B ∈ K, ∃ E ∈ M, E ⊆ B) : C.card + K.card ≤ 10 := by
    have hdisj : Disjoint C K := disjoint_left.mpr fun B hBC hBK => by
      obtain ⟨E, hEM, hEB⟩ := hKC B hBK
      exact (mem_sdiff.mp hEM).2
        (mem_shadow.mpr ⟨(mem_powersetCard.mp (mem_sdiff.mp hEM).1).2, B, hBC, hEB⟩)
    have hle := card_le_card (union_subset hC3 hK)
    rw [card_union_of_disjoint hdisj, card_powersetCard, hw,
      show Nat.choose 5 3 = 10 by decide] at hle
    exact hle
  constructor
  · intro h8
    have hM2 : 2 ≤ M.card := by omega
    obtain ⟨E1, h1⟩ := card_pos.mp (by omega : 0 < M.card)
    obtain ⟨E2, h2⟩ := card_pos.mp (show 0 < (M.erase E1).card by
      have := card_erase_add_one h1; omega)
    have h2M := (mem_erase.mp h2).2
    have h12 := (mem_erase.mp h2).1.symm
    let K1 := (W.powersetCard 3).filter (fun B => E1 ⊆ B)
    let K2 := (W.powersetCard 3).filter (fun B => E2 ⊆ B)
    have hK1 : K1.card = 3 := pair_kills_count hw (mem_sdiff.mp h1).1
    have hK2 : K2.card = 3 := pair_kills_count hw (mem_sdiff.mp h2M).1
    have hi : (K1 ∩ K2).card ≤ 1 :=
      two_pairs_share_le_one (mem_sdiff.mp h1).1 (mem_sdiff.mp h2M).1 h12
    have hui := card_union_add_card_inter K1 K2
    have hle := hkill_disj (K1 ∪ K2)
      (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun B hB => (mem_union.mp hB).elim (fun hb => ⟨E1, h1, (mem_filter.mp hb).2⟩)
        (fun hb => ⟨E2, h2M, (mem_filter.mp hb).2⟩))
    omega
  · intro h7
    have hM3 : 3 ≤ M.card := by omega
    obtain ⟨E1, h1⟩ := card_pos.mp (by omega : 0 < M.card)
    obtain ⟨E2, h2⟩ := card_pos.mp (show 0 < (M.erase E1).card by
      have := card_erase_add_one h1; omega)
    have h2M := (mem_erase.mp h2).2
    have h12 := (mem_erase.mp h2).1.symm
    obtain ⟨E3, h3⟩ := card_pos.mp (show 0 < ((M.erase E1).erase E2).card by
      have := card_erase_add_one h1; have := card_erase_add_one h2; omega)
    have h32 := (mem_erase.mp h3).1.symm
    have h31 := (mem_erase.mp (mem_erase.mp h3).2).1.symm
    have h3M := (mem_erase.mp (mem_erase.mp h3).2).2
    let K1 := (W.powersetCard 3).filter (fun B => E1 ⊆ B)
    let K2 := (W.powersetCard 3).filter (fun B => E2 ⊆ B)
    let K3 := (W.powersetCard 3).filter (fun B => E3 ⊆ B)
    have hK1 : K1.card = 3 := pair_kills_count hw (mem_sdiff.mp h1).1
    have hK2 : K2.card = 3 := pair_kills_count hw (mem_sdiff.mp h2M).1
    have hK3 : K3.card = 3 := pair_kills_count hw (mem_sdiff.mp h3M).1
    have hi12 : (K1 ∩ K2).card ≤ 1 :=
      two_pairs_share_le_one (mem_sdiff.mp h1).1 (mem_sdiff.mp h2M).1 h12
    have hi13 : (K1 ∩ K3).card ≤ 1 :=
      two_pairs_share_le_one (mem_sdiff.mp h1).1 (mem_sdiff.mp h3M).1 h31
    have hi23 : (K2 ∩ K3).card ≤ 1 :=
      two_pairs_share_le_one (mem_sdiff.mp h2M).1 (mem_sdiff.mp h3M).1 h32
    have hui12 := card_union_add_card_inter K1 K2
    have hui123 := card_union_add_card_inter (K1 ∪ K2) K3
    have hdist : ((K1 ∪ K2) ∩ K3).card ≤ (K1 ∩ K3).card + (K2 ∩ K3).card := by
      rw [union_inter_distrib_right]; exact card_union_le _ _
    have hle := hkill_disj ((K1 ∪ K2) ∪ K3)
      (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
      (fun B hB => (mem_union.mp hB).elim
        (fun h => (mem_union.mp h).elim
          (fun hb => ⟨E1, h1, (mem_filter.mp hb).2⟩)
          (fun hb => ⟨E2, h2M, (mem_filter.mp hb).2⟩))
        (fun hb => ⟨E3, h3M, (mem_filter.mp hb).2⟩))
    omega

private theorem five_shadow_gap_strong (hac : IsAC C) (hl : Large 2 C)
    (hs : usedPoints C ⊆ W) (hw : W.card = 5) :
    (C.card = 5 → 8 ≤ (shadow 2 C).card) ∧
    (C.card = 6 → 9 ≤ (shadow 2 C).card) ∧
    (C.card = 4 → (shadow 2 C).card ≤ 6 →
      ∃ Q ⊆ W, Q.card = 4 ∧ shadow 2 C ⊆ Q.powersetCard 2) := by
  have no_five (h4 : 4 ≤ C.card) : ∀ A ∈ C, A.card ≠ 5 := fun A ha hA5 => by
    have htop := eq_of_subset_of_card_le ((in_used ha).trans hs) (by omega)
    have h1 : C.card ≤ 1 := card_le_one.mpr fun B hb D hd =>
      (hac _ hb _ ha (((in_used hb).trans hs).trans htop.symm.subset)).trans
      (hac _ hd _ ha (((in_used hd).trans hs).trans htop.symm.subset)).symm
    omega
  have with_four {A : Finset α} (ha : A ∈ C) (hA4 : A.card = 4) :
      (5 ≤ C.card → 10 ≤ (shadow 2 C).card) ∧
      ((shadow 2 C).card ≤ 6 →
        ∃ Q ⊆ W, Q.card = 4 ∧ shadow 2 C ⊆ Q.powersetCard 2) := by
    obtain ⟨w, _, hnwA, _, _, hS4⟩ := four_set_blocks hac hs hw ha hA4
    have hAp : A.powersetCard 2 ⊆ shadow 2 C :=
      fun E hE => mem_shadow.mpr ⟨(mem_powersetCard.mp hE).2, A, ha, (mem_powersetCard.mp hE).1⟩
    have hAp_c : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, hA4]; decide
    refine ⟨fun h5 => ?_, fun h6 => ?_⟩
    · let S := A.filter fun i => ({w, i} : Finset α) ∈ shadow 2 C
      have hSc : S.card = 4 := hS4 h5
      let Ws := S.image fun i => ({w, i} : Finset α)
      have hinj : Set.InjOn (fun i => ({w, i} : Finset α)) S := fun i hi j _ he => by
        have hne : i ≠ w := fun e => hnwA (e ▸ (mem_filter.mp hi).1)
        dsimp only at he
        have hm : i ∈ ({w, j} : Finset α) := by
          rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
      have hWs_sub : Ws ⊆ shadow 2 C := fun E hE => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
      have hdisj : Disjoint (A.powersetCard 2) Ws := disjoint_left.mpr fun E hE hW => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hW
        exact hnwA ((mem_powersetCard.mp hE).1 (mem_insert_self _ _))
      have hle := card_le_card (union_subset hAp hWs_sub)
      rwa [card_union_of_disjoint hdisj, hAp_c, card_image_of_injOn hinj, hSc] at hle
    · have hEq : A.powersetCard 2 = shadow 2 C := eq_of_subset_of_card_le hAp (by omega)
      exact ⟨A, (in_used ha).trans hs, hA4, hEq.symm.subset⟩
  refine ⟨fun h5 => ?_, fun h6 => ?_, fun h4 h6 => ?_⟩
  · by_cases hF : ∃ A ∈ C, A.card = 4
    · obtain ⟨A, ha, hA4⟩ := hF; have := (with_four ha hA4).1 (by omega); omega
    · push Not at hF
      have hC3 : C ⊆ W.powersetCard 3 := fun A ha => by
        have hlo := hl A ha
        have hhi : A.card ≤ 5 := hw ▸ card_le_card ((in_used ha).trans hs)
        have := no_five (by omega) A ha; have := hF A ha
        exact mem_powersetCard.mpr ⟨(in_used ha).trans hs, by omega⟩
      by_contra! hlt
      have := (three_uniform_shadow_bounds hw hC3).2 (by omega); omega
  · by_cases hF : ∃ A ∈ C, A.card = 4
    · obtain ⟨A, ha, hA4⟩ := hF; have := (with_four ha hA4).1 (by omega); omega
    · push Not at hF
      have hC3 : C ⊆ W.powersetCard 3 := fun A ha => by
        have hlo := hl A ha
        have hhi : A.card ≤ 5 := hw ▸ card_le_card ((in_used ha).trans hs)
        have := no_five (by omega) A ha; have := hF A ha
        exact mem_powersetCard.mpr ⟨(in_used ha).trans hs, by omega⟩
      by_contra! hlt
      have := (three_uniform_shadow_bounds hw hC3).1 (by omega); omega
  · by_cases hF : ∃ A ∈ C, A.card = 4
    · obtain ⟨A, ha, hA4⟩ := hF; exact (with_four ha hA4).2 h6
    · push Not at hF
      have hC3 : C ⊆ W.powersetCard 3 := fun A ha => by
        have hlo := hl A ha
        have hhi : A.card ≤ 5 := hw ▸ card_le_card ((in_used ha).trans hs)
        have := no_five (by omega) A ha; have := hF A ha
        exact mem_powersetCard.mpr ⟨(in_used ha).trans hs, by omega⟩
      let H := shadow 2 C
      have hdeg_sum := pair_degree_sum hs (H := H) rfl
      have hmin : ∃ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card ≤ 2 := by
        by_contra! hall
        have hsum : 5 * 3 ≤ ∑ x ∈ W, ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ H).card := by
          calc 5 * 3 = ∑ _x ∈ W, 3 := by rw [sum_const, hw, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun x hx => hall x hx
        change (shadow 2 C).card ≤ 6 at h6
        change H.card ≤ 6 at h6
        omega
      obtain ⟨x, hx, hdx⟩ := hmin
      let Q := W.erase x
      have hQ4 : Q.card = 4 := by
        have := card_erase_add_one hx; change Q.card + 1 = W.card at this; omega
      let Nx := Q.filter fun i => ({x, i} : Finset α) ∈ H
      have hlink_le : (C.memberSubfamily x).card ≤ Nx.card.choose 2 := by
        have hsub : C.memberSubfamily x ⊆ Nx.powersetCard 2 := fun B hb => by
          obtain ⟨hBC, hnx⟩ := mem_memberSubfamily.mp hb
          have hBc : B.card = 2 := by
            have := (mem_powersetCard.mp (hC3 hBC)).2
            rw [card_insert_of_notMem hnx] at this; omega
          refine mem_powersetCard.mpr ⟨fun i hi => mem_filter.mpr ⟨
            mem_erase.mpr ⟨fun e => hnx (e ▸ hi), hs (in_used hBC (mem_insert_of_mem hi))⟩,
            mem_shadow.mpr ⟨card_pair (fun e => hnx (e.symm ▸ hi)), insert x B, hBC,
              insert_subset_iff.mpr ⟨mem_insert_self _ _,
                singleton_subset_iff.mpr (mem_insert_of_mem hi)⟩⟩⟩, hBc⟩
        exact (card_le_card hsub).trans_eq (card_powersetCard _ _)
      have hNx_cases : Nx.card = 0 ∨ Nx.card = 1 ∨ Nx.card = 2 := by
        change Nx.card ≤ 2 at hdx; omega
      rcases hNx_cases with h0 | h1 | h2
      · refine ⟨Q, erase_subset _ _, hQ4, fun E hE => ?_⟩
        obtain ⟨hEc, B, hBC, hEB⟩ := mem_shadow.mp hE
        have hEW : E ⊆ W := hEB.trans (mem_powersetCard.mp (hC3 hBC)).1
        refine mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hEW, fun hxE => ?_⟩, hEc⟩
        obtain ⟨i, hi⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
          have := card_erase_add_one hxE; omega)
        have him : i ∈ E.erase x := hi ▸ mem_singleton_self i
        have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hi]
        have hm : i ∈ Nx := mem_filter.mpr
          ⟨mem_erase.mpr ⟨(mem_erase.mp him).1, hEW (mem_of_mem_erase him)⟩, hEq ▸ hE⟩
        rw [card_eq_zero.mp h0] at hm; exact notMem_empty i hm
      · have hlk0 : (C.memberSubfamily x).card = 0 := by
          rw [h1] at hlink_le; exact Nat.eq_zero_of_le_zero hlink_le
        have hsplit := card_memberSubfamily_add_card_nonMemberSubfamily x C
        have hN4 : (C.nonMemberSubfamily x).card = 4 := by omega
        have hN_eq : C.nonMemberSubfamily x = Q.powersetCard 3 := eq_of_subset_of_card_le
          (fun B hb => by
            obtain ⟨hBC, hnx⟩ := mem_nonMemberSubfamily.mp hb
            exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(mem_powersetCard.mp (hC3 hBC)).1, hnx⟩,
              (mem_powersetCard.mp (hC3 hBC)).2⟩)
          (by rw [card_powersetCard, hQ4, hN4]; decide)
        have hQ2_sub : Q.powersetCard 2 ⊆ H := fun E hE => by
          obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp hE
          obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (Q \ E).card by
            rw [card_sdiff_of_subset hEQ, hQ4, hEc]; decide)
          obtain ⟨hiQ, hinE⟩ := mem_sdiff.mp hi
          have hm : insert i E ∈ C.nonMemberSubfamily x := by
            rw [hN_eq, mem_powersetCard]
            exact ⟨insert_subset_iff.mpr ⟨hiQ, hEQ⟩, by rw [card_insert_of_notMem hinE, hEc]⟩
          exact mem_shadow.mpr ⟨hEc, insert i E, (mem_nonMemberSubfamily.mp hm).1, subset_insert _ _⟩
        have hQ2_eq : Q.powersetCard 2 = H := eq_of_subset_of_card_le hQ2_sub
          (by rw [card_powersetCard, hQ4, show Nat.choose 4 2 = 6 by decide]; exact h6)
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < Nx.card)
        have hEH := (mem_filter.mp hi).2
        rw [← hQ2_eq] at hEH
        exact ((mem_erase.mp ((mem_powersetCard.mp hEH).1 (mem_insert_self _ _))).1 rfl).elim
      · have hlk1 : (C.memberSubfamily x).card ≤ 1 := by
          rw [h2, show Nat.choose 2 2 = 1 by decide] at hlink_le; exact hlink_le
        have hsplit := card_memberSubfamily_add_card_nonMemberSubfamily x C
        have hN3 : 3 ≤ (C.nonMemberSubfamily x).card := by omega
        have hN_sub : C.nonMemberSubfamily x ⊆ Q.powersetCard 3 := fun B hb => by
          obtain ⟨hBC, hnx⟩ := mem_nonMemberSubfamily.mp hb
          exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(mem_powersetCard.mp (hC3 hBC)).1, hnx⟩,
            (mem_powersetCard.mp (hC3 hBC)).2⟩
        let Dx := Nx.image fun i => ({x, i} : Finset α)
        have hinj : Set.InjOn (fun i => ({x, i} : Finset α)) Nx := fun i hi j _ he => by
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          dsimp only at he
          have hm : i ∈ ({x, j} : Finset α) := by
            rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        have hDx_c : Dx.card = 2 := by rw [card_image_of_injOn hinj, h2]
        have hDx_sub : Dx ⊆ H := fun E hE => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
        have hQsh_sub : shadow 2 (C.nonMemberSubfamily x) ⊆ Q.powersetCard 2 := fun E hE => by
          obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
          exact mem_powersetCard.mpr ⟨hEB.trans (mem_powersetCard.mp (hN_sub hB)).1, hEc⟩
        have hdisj : Disjoint (shadow 2 (C.nonMemberSubfamily x)) Dx :=
          disjoint_left.mpr fun E h1' h2' => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp h2'
            exact (mem_erase.mp ((mem_powersetCard.mp (hQsh_sub h1')).1 (mem_insert_self _ _))).1 rfl
        have hleH := card_le_card (union_subset
          (shadow_mono (omit_sub C x)) hDx_sub)
        rw [card_union_of_disjoint hdisj, hDx_c] at hleH
        let M := Q.powersetCard 2 \ shadow 2 (C.nonMemberSubfamily x)
        have hMc : 2 ≤ M.card := by
          have := card_sdiff_add_card_eq_card hQsh_sub
          rw [card_powersetCard, hQ4, show Nat.choose 4 2 = 6 by decide] at this
          change M.card + (shadow 2 (C.nonMemberSubfamily x)).card = 6 at this
          change (shadow 2 (C.nonMemberSubfamily x)).card + 2 ≤ H.card at hleH
          change H.card ≤ 6 at h6; omega
        obtain ⟨E1, hE1⟩ := card_pos.mp (by omega : 0 < M.card)
        obtain ⟨E2, hE2⟩ := card_pos.mp (show 0 < (M.erase E1).card by
          have := card_erase_add_one hE1; omega)
        have hE2M := (mem_erase.mp hE2).2
        have h12 := (mem_erase.mp hE2).1.symm
        let K1 := (Q.powersetCard 3).filter (fun B => E1 ⊆ B)
        let K2 := (Q.powersetCard 3).filter (fun B => E2 ⊆ B)
        have hK1 : K1.card = 2 := pair_kills_count hQ4 (mem_sdiff.mp hE1).1
        have hK2 : K2.card = 2 := pair_kills_count hQ4 (mem_sdiff.mp hE2M).1
        have hi : (K1 ∩ K2).card ≤ 1 :=
          two_pairs_share_le_one (mem_sdiff.mp hE1).1 (mem_sdiff.mp hE2M).1 h12
        have hui := card_union_add_card_inter K1 K2
        have hdisjK : Disjoint (C.nonMemberSubfamily x) (K1 ∪ K2) :=
          disjoint_left.mpr fun B hBN hBK => by
            rcases mem_union.mp hBK with hb | hb
            · exact (mem_sdiff.mp hE1).2 (mem_shadow.mpr
                ⟨(mem_powersetCard.mp (mem_sdiff.mp hE1).1).2, B, hBN, (mem_filter.mp hb).2⟩)
            · exact (mem_sdiff.mp hE2M).2 (mem_shadow.mpr
                ⟨(mem_powersetCard.mp (mem_sdiff.mp hE2M).1).2, B, hBN, (mem_filter.mp hb).2⟩)
        have htot := card_le_card (union_subset hN_sub
          (union_subset (filter_subset (fun B => E1 ⊆ B) (Q.powersetCard 3))
            (filter_subset (fun B => E2 ⊆ B) (Q.powersetCard 3))))
        rw [card_union_of_disjoint hdisjK, card_powersetCard, hQ4,
          show Nat.choose 4 3 = 4 by decide] at htot
        omega

private theorem five_shattered_seven (hac : IsAC L) (hs : usedPoints L ⊆ W) (hw : W.card = 5)
    (h7 : L.card = 7) : 6 ≤ (shatteredPairs L).card := by
  let a (x : α) := (L.memberSubfamily x).card
  let d (x : α) := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).card
  have hsum : ∑ x ∈ W, d x = 2 * (shatteredPairs L).card := sum_deg_shat hs
  have hdeg (x : α) (hx : x ∈ W) := deg_shat_ge hac hs hw hx
  have hlink_used (x : α) : usedPoints (L.memberSubfamily x) ⊆ W.erase x := by
    intro j hj
    obtain ⟨B, hb, hjb⟩ := mem_used.mp hj
    obtain ⟨hmem, hnx⟩ := mem_memberSubfamily.mp hb
    exact mem_erase.mpr ⟨fun e => hnx (e ▸ hjb), hs (in_used hmem (mem_insert_of_mem hjb))⟩
  have homit_used (x : α) : usedPoints (L.nonMemberSubfamily x) ⊆ W.erase x :=
    (omit_used L x).trans (erase_subset_erase x hs)
  have hsplit_ge (x : α) (k : ℕ)
      (hsub : k ≤ (shatteredPairs (L.memberSubfamily x)).card ∨
        k ≤ (shatteredPairs (L.nonMemberSubfamily x)).card) :
      k + d x ≤ (shatteredPairs L).card := by
    let Dx := ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L).image
      fun i => ({x, i} : Finset α)
    have hinj : Set.InjOn (fun i => ({x, i} : Finset α))
        ((W.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs L) := by
      intro i hi j _ he
      have hne := (mem_erase.mp (mem_filter.mp hi).1).1
      dsimp only at he
      have hm : i ∈ ({x, j} : Finset α) := by
        rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have hDx_card : Dx.card = d x := card_image_of_injOn hinj
    have hDx_sub : Dx ⊆ shatteredPairs L := fun E hE => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
    have hmem_x : ∀ E ∈ Dx, x ∈ E := fun E hE => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hE; exact mem_insert_self _ _
    rcases hsub with hm | hn
    · have hM_sub : shatteredPairs (L.memberSubfamily x) ⊆ shatteredPairs L := fun E hE => by
        have hEx : x ∉ E :=
          fun h => (mem_erase.mp (mem_shatteredPairs_sub (hlink_used x) hE h)).1 rfl
        exact mem_filter.mpr ⟨mem_shatterer.mpr
          (shatters_pair_of_link hEx (mem_shatterer.mp (mem_filter.mp hE).1)),
          (mem_filter.mp hE).2⟩
      have hdisj : Disjoint (shatteredPairs (L.memberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 =>
          (mem_erase.mp (mem_shatteredPairs_sub (hlink_used x) h1 (hmem_x E h2))).1 rfl
      have hle := card_le_card (union_subset hM_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle; omega
    · have hN_sub : shatteredPairs (L.nonMemberSubfamily x) ⊆ shatteredPairs L := fun E hE =>
        mem_filter.mpr ⟨mem_shatterer.mpr
          (shatters_mono' (omit_sub L x) (mem_shatterer.mp (mem_filter.mp hE).1)),
          (mem_filter.mp hE).2⟩
      have hdisj : Disjoint (shatteredPairs (L.nonMemberSubfamily x)) Dx :=
        disjoint_left.mpr fun E h1 h2 =>
          (mem_erase.mp (mem_shatteredPairs_sub (homit_used x) h1 (hmem_x E h2))).1 rfl
      have hle := card_le_card (union_subset hN_sub hDx_sub)
      rw [card_union_of_disjoint hdisj, hDx_card] at hle; omega
  have h5sum (k : ℕ) (hk : ∀ x ∈ W, k ≤ d x) : 5 * k ≤ 2 * (shatteredPairs L).card := by
    rw [← hsum]
    calc 5 * k = ∑ _x ∈ W, k := by rw [sum_const, hw, smul_eq_mul]
      _ ≤ ∑ x ∈ W, d x := sum_le_sum hk
  have hq4 (x : α) (hx : x ∈ W) : (W.erase x).card = 4 := by
    have := card_erase_add_one hx; omega
  by_cases h6e : ∃ x ∈ W, a x = 6 ∨ (L.nonMemberSubfamily x).card = 6
  · obtain ⟨x, hx, hh⟩ := h6e
    dsimp only [a] at hh
    have h6s : 6 + d x ≤ (shatteredPairs L).card := hsplit_ge x 6 (hh.imp
      ((four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).1)
      ((four_link_shatters (hac.subfamily (omit_sub L x)) (homit_used x) (hq4 x hx)).1))
    omega
  · push Not at h6e
    by_cases h5e : ∃ x ∈ W, a x = 5 ∨ (L.nonMemberSubfamily x).card = 5
    · obtain ⟨x, hx, hh⟩ := h5e
      obtain ⟨hc, _, _, h22, _, _, _⟩ := hdeg x hx
      dsimp only [a, d] at *
      have hd2 : 2 ≤ d x := h22 (by omega) (by omega) (by omega)
      have h4s : 4 + d x ≤ (shatteredPairs L).card := hsplit_ge x 4 (hh.imp
        ((four_link_shatters (link_ac hac x) (hlink_used x) (hq4 x hx)).2)
        ((four_link_shatters (hac.subfamily (omit_sub L x)) (homit_used x) (hq4 x hx)).2))
      omega
    · push Not at h5e
      have h := h5sum 3 fun x hx => by
        obtain ⟨hc, _, _, _, h34, h43, _⟩ := hdeg x hx
        have := h6e x hx; have := h5e x hx
        dsimp only [a, d] at *
        by_cases h3 : (L.memberSubfamily x).card = 3
        · exact h34 (by omega) (by omega)
        · exact h43 (by omega) (by omega)
      omega

private theorem pair_in_cut_of_mem_used (hl : Large 2 F) (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hx : x ∈ ((usedPoints F).erase u).erase v) :
    ∃ y ∈ ((usedPoints F).erase u).erase v, ({x, y} : Finset α) ∈ shadow 2 (cut u v F) := by
  have hxv : x ≠ v := (mem_erase.mp hx).1
  have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
  have hxF : x ∈ usedPoints F := (mem_erase.mp (mem_erase.mp hx).2).2
  obtain ⟨S, hSF, hxS⟩ := mem_used.mp hxF
  by_cases huS : u ∈ S
  · have hvS : v ∉ S := fun hvS => hn (mem_nbr.mpr ⟨hne.symm, S, hSF, huS, hvS⟩)
    have hcard : 2 ≤ (S.erase u).card := by
      have := card_erase_add_one huS; have := hl S hSF; omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((S.erase u).erase x).card by
      have := card_erase_add_one (mem_erase.mpr ⟨hxu, hxS⟩); omega)
    have hyx : y ≠ x := (mem_erase.mp hy).1
    have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
    have hyS : y ∈ S := (mem_erase.mp (mem_erase.mp hy).2).2
    have hyv : y ≠ v := fun e => hvS (e ▸ hyS)
    have hmem : S.erase u ∈ F.memberSubfamily u := mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase huS], notMem_erase _ _⟩
    exact ⟨y, mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, in_used hSF hyS⟩⟩,
      mem_shadow.mpr ⟨card_pair hyx.symm, S.erase u, nonedge_section hne hn hmem,
        insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hxu, hxS⟩,
          singleton_subset_iff.mpr (mem_erase.mpr ⟨hyu, hyS⟩)⟩⟩⟩
  · by_cases hvS : v ∈ S
    · have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
      have hcard : 2 ≤ (S.erase v).card := by
        have := card_erase_add_one hvS; have := hl S hSF; omega
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((S.erase v).erase x).card by
        have := card_erase_add_one (mem_erase.mpr ⟨hxv, hxS⟩); omega)
      have hyx : y ≠ x := (mem_erase.mp hy).1
      have hyv : y ≠ v := (mem_erase.mp (mem_erase.mp hy).2).1
      have hyS : y ∈ S := (mem_erase.mp (mem_erase.mp hy).2).2
      have hyu : y ≠ u := fun e => huS (e ▸ hyS)
      have hmem : S.erase v ∈ F.memberSubfamily v := mem_memberSubfamily.mpr
        ⟨by rwa [insert_erase hvS], notMem_erase _ _⟩
      have hsec : S.erase v ∈ cut u v F := by rw [cut_comm]; exact nonedge_section hne.symm hn' hmem
      exact ⟨y, mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, in_used hSF hyS⟩⟩,
        mem_shadow.mpr ⟨card_pair hyx.symm, S.erase v, hsec,
          insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hxv, hxS⟩,
            singleton_subset_iff.mpr (mem_erase.mpr ⟨hyv, hyS⟩)⟩⟩⟩
    · have hcard : 3 ≤ S.card := hl S hSF
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S.erase x).card by
        have := card_erase_add_one hxS; omega)
      have hyx : y ≠ x := (mem_erase.mp hy).1
      have hyS : y ∈ S := (mem_erase.mp hy).2
      have hmem : S ∈ (F.nonMemberSubfamily u).nonMemberSubfamily v :=
        mem_nonMemberSubfamily.mpr ⟨mem_nonMemberSubfamily.mpr ⟨hSF, huS⟩, hvS⟩
      exact ⟨y, mem_erase.mpr ⟨fun e => hvS (e ▸ hyS),
          mem_erase.mpr ⟨fun e => huS (e ▸ hyS), in_used hSF hyS⟩⟩,
        mem_shadow.mpr ⟨card_pair hyx.symm, S, nonedge_c_sub u v F hmem,
          insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hyS⟩⟩⟩

variable [Fintype α]

theorem seven_link_le (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F) (hsize : (usedPoints F).card ≤ 7) :
    (F.memberSubfamily u).card ≤ (nbr u F).card := by
  by_contra! hh
  let W := ((usedPoints F).erase u).erase v
  let A := F.memberSubfamily u
  let B := F.memberSubfamily v
  let G := F.nonMemberSubfamily u
  let C := G.nonMemberSubfamily v
  let H := shadow 2 (cut u v F)
  let P := project v G
  have hW_le : W.card ≤ 5 := by
    have := card_erase_add_one hu
    have := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    unfold W; omega
  have hAu : usedPoints A ⊆ W := by unfold A; rw [link_support]; exact nonedge_sub hn
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have hBu : usedPoints B ⊆ W := by
    unfold B; rw [link_support]
    intro i hi
    have h1 := mem_erase.mp (nonedge_sub hn' hi)
    have h2 := mem_erase.mp h1.2
    exact mem_erase.mpr ⟨h2.1, mem_erase.mpr ⟨h1.1, h2.2⟩⟩
  have hCu : usedPoints C ⊆ W := (omit_used G v).trans (erase_subset_erase v (omit_used F u))
  have hGu : usedPoints P ⊆ W := by
    unfold P; rw [project_support]; exact erase_subset_erase v (omit_used F u)
  have hcnt : (nbr u F).card + (nbr v F).card + H.card = (shadow 2 F).card :=
    nonedge_pair_count hne hn
  have hAG : A.card + G.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily u F
  have hBC : B.card + C.card = G.card := by
    have h1 := card_memberSubfamily_add_card_nonMemberSubfamily v G
    have hBG : G.memberSubfamily v = B := by
      ext S; simp only [G, B, mem_memberSubfamily, mem_nonMemberSubfamily]
      constructor
      · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
      · rintro ⟨hSF, hnv⟩
        exact ⟨⟨hSF, fun huS => hn (mem_nbr.mpr
          ⟨hne.symm, insert v S, hSF, huS, mem_insert_self _ _⟩)⟩, hnv⟩
    rwa [hBG] at h1
  have hdv3 : 3 ≤ (nbr v F).card := by
    obtain ⟨S, hS, huS⟩ := mem_used.mp hu
    exact near_degree hac hv hl hgap hv' ⟨S, mem_nonMemberSubfamily.mpr
      ⟨hS, fun h => hn (mem_nbr.mpr ⟨hne.symm, S, hS, huS, h⟩)⟩⟩
  have hAH : shadow 2 A ⊆ H := shadow_mono (nonedge_section hne hn)
  have hBH : shadow 2 B ⊆ H := by
    change shadow 2 B ⊆ shadow 2 (cut u v F)
    rw [cut_comm]; exact shadow_mono (nonedge_section hne.symm hn')
  have hCH : shadow 2 C ⊆ H := shadow_mono (nonedge_c_sub u v F)
  obtain ⟨hAC_disj, _, _, _, _, _⟩ := three_way_shat hv hne hn
  have hPA_disj : Disjoint (shatteredPairs A) (shatteredPairs P) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1)
      (project_shat (mem_shatterer.mp (mem_filter.mp h2).1)).2
  have hPH : shatteredPairs P ⊆ H := by
    intro E hE
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hS
    exact mem_shadow.mpr ⟨hEc, _, mem_image_of_mem _ (omit_project F u hD), hSE⟩
  have hCac : IsAC C := hac.subfamily ((omit_sub G v).trans (omit_sub F u))
  have hCl : Large 2 C := hl.subfamily ((omit_sub G v).trans (omit_sub F u))
  have hH_sub_W : H ⊆ W.powersetCard 2 := fun E hE => by
    obtain ⟨hEc, S, hSC, hES⟩ := mem_shadow.mp hE
    refine mem_powersetCard.mpr ⟨hES.trans fun j hj => ?_, hEc⟩
    obtain ⟨hnv', h1⟩ := mem_project.mp hSC
    have hnu' : j ≠ u := by
      rcases h1 with h1 | h1
      · exact fun e => (mem_project.mp h1).1 (e ▸ hj)
      · exact fun e => (mem_project.mp h1).1 (mem_insert_of_mem (e ▸ hj))
    have hjF : j ∈ usedPoints F := by
      rcases h1 with h1 | h1
      · rcases (mem_project.mp h1).2 with h2 | h2
        · exact in_used h2 hj
        · exact in_used h2 (mem_insert_of_mem hj)
      · rcases (mem_project.mp h1).2 with h2 | h2
        · exact in_used h2 (mem_insert_of_mem hj)
        · exact in_used h2 (mem_insert_of_mem (mem_insert_of_mem hj))
    exact mem_erase.mpr ⟨fun e => hnv' (e ▸ hj), mem_erase.mpr ⟨hnu', hjF⟩⟩
  have hAC_sh_le : (shatteredPairs A).card + (shatteredPairs C).card ≤ H.card := by
    have h := card_le_card (union_subset
      ((shatteredPairs_sub_shadow A).trans hAH) ((shatteredPairs_sub_shadow C).trans hCH))
    rwa [card_union_of_disjoint hAC_disj] at h
  by_cases hdu4 : (nbr u F).card ≤ 4
  · -- Case deg(u) = 4, |A| ∈ {5, 6}
    have hAu_le4 : (usedPoints A).card ≤ 4 := by
      change (usedPoints (F.memberSubfamily u)).card ≤ 4
      rw [link_support]; exact hdu4
    have hltA : (usedPoints A).card < A.card := by
      change (usedPoints (F.memberSubfamily u)).card < (F.memberSubfamily u).card
      rw [link_support]; exact hh
    obtain ⟨hQ4, hAp⟩ := dense_four (link_ac hac u) (link_min hl u) hAu_le4 hltA
    let Q0 := nbr u F
    have hQ0_card : Q0.card = 4 := by
      change (nbr u F).card = 4; rw [← link_support]; exact hQ4
    have hdu4e : (nbr u F).card = 4 := hQ0_card
    have hAQ0 : usedPoints A ⊆ Q0 := by
      change usedPoints (F.memberSubfamily u) ⊆ nbr u F; rw [link_support]
    rw [link_support] at hAp
    have hA5 : 5 ≤ A.card := by change 5 ≤ (F.memberSubfamily u).card; omega
    have hA6 : A.card ≤ 6 := by
      have h := card_le_card hAp
      rw [card_powersetCard, hQ0_card, show Nat.choose 4 2 = 6 by decide] at h; exact h
    have hA_in_H : A ⊆ H := fun E hE =>
      hAH (mem_shadow.mpr ⟨(mem_powersetCard.mp (hAp hE)).2, E, hE, Subset.rfl⟩)
    by_cases hG5 : G.card ≤ 5
    · have := card_le_card hA_in_H; omega
    · have hW5 : W.card = 5 := by
        by_contra hne5
        have hW4 : W.card ≤ 4 := by omega
        have heq : Q0 = W := eq_of_subset_of_card_le (nonedge_sub hn) (by omega)
        have hG6' : 6 ≤ G.card := by omega
        have hGbd := project_pair_budget (hac.subfamily (omit_sub F u))
          (subfamily_vc hv (omit_sub F u)) (heq.symm ▸ hGu) hQ0_card hG6'
        have hpen := dense_penalty hAp hQ0_card hA5 hA_in_H hPH (fun E hE hsh =>
          no_common_trace hv (mem_filter.mp hE).2 hsh
            (project_shat (mem_shatterer.mp (mem_filter.mp hE).1)).2)
        change G.card ≤ 4 + (shatteredPairs P).card at hGbd
        change (shatteredPairs P).card + 2 * A.card ≤ H.card + 6 at hpen
        omega
      by_cases hG6 : G.card ≤ 6
      · have hH_le_A : H.card ≤ A.card := by omega
        have hH_eq_A : A = H := eq_of_subset_of_card_le hA_in_H hH_le_A
        obtain ⟨x0, hx0⟩ := card_pos.mp (show 0 < (W \ Q0).card by
          rw [card_sdiff_of_subset (nonedge_sub hn), hW5, hQ0_card]; decide)
        obtain ⟨y, _, hyH⟩ := pair_in_cut_of_mem_used hl hne hn (mem_sdiff.mp hx0).1
        change ({x0, y} : Finset α) ∈ H at hyH
        rw [← hH_eq_A] at hyH
        exact (mem_sdiff.mp hx0).2 ((mem_powersetCard.mp (hAp hyH)).1 (mem_insert_self _ _))
      have hH_le10 : H.card ≤ 10 := (card_le_card hH_sub_W).trans
        (by rw [card_powersetCard, hW5]; decide)
      have hG7' : 7 ≤ G.card := by omega
      have hGbd := pair_budget_five (hac.subfamily (omit_sub F u))
        (subfamily_vc hv (omit_sub F u)) hGu hW5 hG7'
      change G.card ≤ 5 + (shatteredPairs P).card at hGbd
      let G0 := shatteredPairs P ∩ Q0.powersetCard 2
      let G1 := shatteredPairs P \ Q0.powersetCard 2
      have hG_part : G0.card + G1.card = (shatteredPairs P).card := by
        have := card_sdiff_add_card_inter (shatteredPairs P) (Q0.powersetCard 2)
        rw [add_comm] at this; exact this
      let H0 := H ∩ Q0.powersetCard 2
      let H1 := H \ Q0.powersetCard 2
      have hH_part : H0.card + H1.card = H.card := by
        have := card_sdiff_add_card_inter H (Q0.powersetCard 2)
        rw [add_comm] at this; exact this
      have hA_in_H0 : A ⊆ H0 := subset_inter hA_in_H hAp
      have hG0_in_H0 : G0 ⊆ H0 := subset_inter (inter_subset_left.trans hPH) inter_subset_right
      have hG1_in_H1 : G1 ⊆ H1 := sdiff_subset_sdiff hPH Subset.rfl
      have hpen0 := dense_penalty hAp hQ0_card hA5 hA_in_H0 hG0_in_H0 (fun E hE hsh =>
        no_common_trace hv (mem_filter.mp (mem_inter.mp hE).1).2 hsh
          (project_shat (mem_shatterer.mp (mem_filter.mp (mem_inter.mp hE).1).1)).2)
      change G0.card + 2 * A.card ≤ H0.card + 6 at hpen0
      have hG1_le := card_le_card hG1_in_H1
      by_cases hA6e : A.card = 6
      · omega
      have hA5e : A.card = 5 := by omega
      have hdv3e : (nbr v F).card = 3 := by omega
      have hH_eq : H.card = G.card - 1 := by omega
      have hB3 : B.card ≤ 3 := small_ac (link_ac hac v)
        (by rw [link_support]; exact hdv3e.le)
      have hA_sh : 4 ≤ (shatteredPairs A).card :=
        (four_link_shatters (link_ac hac u) hAQ0 hQ0_card).2 hA5e
      have hC_hi : C.card ≤ 6 := by
        by_contra! h7
        have hC_cases : C.card = 7 ∨ 8 ≤ C.card := by omega
        rcases hC_cases with hc7 | hc8
        · have := five_shattered_seven hCac hCu hW5 hc7
          change (shatteredPairs A).card + (shatteredPairs C).card ≤ H.card at hAC_sh_le
          omega
        · have := (five_shattered_sharp hCac hCu hW5).2.2 hc8
          change (shatteredPairs A).card + (shatteredPairs C).card ≤ H.card at hAC_sh_le
          omega
      have hC_le4 : C.card ≤ 4 := by
        have hsg := five_shadow_gap_strong hCac hCl hCu hW5
        have hCH_le := card_le_card hCH
        by_contra! h5
        have hC56 : C.card = 5 ∨ C.card = 6 := by omega
        rcases hC56 with hc5 | hc6
        · have := hsg.1 hc5; omega
        · have := hsg.2.1 hc6; omega
      have hH_le6 : H.card ≤ 6 := by omega
      have hH0_ge5 : 5 ≤ H0.card := (by omega : 5 ≤ A.card).trans (card_le_card hA_in_H0)
      have hH1_le1 : H1.card ≤ 1 := by omega
      obtain ⟨x0, hx0⟩ := card_pos.mp (show 0 < (W \ Q0).card by
        rw [card_sdiff_of_subset (nonedge_sub hn), hW5, hQ0_card]; decide)
      have hx0W : x0 ∈ W := (mem_sdiff.mp hx0).1
      have hnx0Q : x0 ∉ Q0 := (mem_sdiff.mp hx0).2
      have hH1_ge1 : 1 ≤ H1.card := by
        obtain ⟨y, hyW, hyH⟩ := pair_in_cut_of_mem_used hl hne hn hx0W
        have hnot : ({x0, y} : Finset α) ∉ Q0.powersetCard 2 :=
          fun hm => hnx0Q ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))
        exact card_pos.mpr ⟨{x0, y}, mem_sdiff.mpr ⟨hyH, hnot⟩⟩
      have hH1_eq1 : H1.card = 1 := by omega
      have hB3e : B.card = 3 := by omega
      have hG7 : G.card = 7 := by omega
      have hC4e : C.card = 4 := by omega
      have hH6e : H.card = 6 := by omega
      have hH1_pair (y : α) (hy : ({x0, y} : Finset α) ∈ H) : ({x0, y} : Finset α) ∈ H1 :=
        mem_sdiff.mpr ⟨hy, fun hm => hnx0Q ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))⟩
      have hno_two_H (y1 y2 : α) (h1ne : y1 ≠ x0) (h2ne : y2 ≠ x0) (hy12 : y1 ≠ y2)
          (h1H : ({x0, y1} : Finset α) ∈ H) (h2H : ({x0, y2} : Finset α) ∈ H) : False := by
        have hEq := card_le_one.mp hH1_eq1.le _ (hH1_pair y1 h1H) _ (hH1_pair y2 h2H)
        have hm : y1 ∈ ({x0, y2} : Finset α) := by
          rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
        exact (mem_insert.mp hm).elim h1ne (fun e => hy12 (mem_singleton.mp e))
      have hx0_F : x0 ∈ usedPoints F := (mem_erase.mp (mem_erase.mp hx0W).2).2
      obtain ⟨S, hSF, hx0S⟩ := mem_used.mp hx0_F
      have hnuS : u ∉ S := fun huS => hnx0Q (mem_nbr.mpr
        ⟨fun e => (mem_erase.mp (mem_erase.mp hx0W).2).1 e, S, hSF, huS, hx0S⟩)
      by_cases hvS : v ∈ S
      · have hBsub_nv : usedPoints B ⊆ nbr v F := by
          change usedPoints (F.memberSubfamily v) ⊆ nbr v F; rw [link_support]
        have hB_eq : B = (nbr v F).powersetCard 2 := eq_of_subset_of_card_le
          (fun E hE => by
            have hlo := link_min hl v E hE
            have hhi : E.card ≤ 3 := hdv3e ▸ card_le_card ((in_used hE).trans hBsub_nv)
            have hne3 : E.card ≠ 3 := fun h3 => by
              have hEq := eq_of_subset_of_card_le ((in_used hE).trans hBsub_nv) (by omega)
              have h1 : B.card ≤ 1 := card_le_one.mpr fun X hx Y hy =>
                (link_ac hac v _ hx _ hE ((in_used hx).trans (hBsub_nv.trans hEq.symm.subset))).trans
                (link_ac hac v _ hy _ hE ((in_used hy).trans (hBsub_nv.trans hEq.symm.subset))).symm
              omega
            exact mem_powersetCard.mpr ⟨(in_used hE).trans hBsub_nv, by omega⟩)
          (by rw [card_powersetCard, hdv3e, hB3e]; decide)
        have hx0_nv : x0 ∈ nbr v F := mem_nbr.mpr
          ⟨fun e => (mem_erase.mp hx0W).1 e, S, hSF, hvS, hx0S⟩
        obtain ⟨y1, hy1⟩ := card_pos.mp (show 0 < ((nbr v F).erase x0).card by
          have := card_erase_add_one hx0_nv; omega)
        obtain ⟨y2, hy2⟩ := card_pos.mp (show 0 < (((nbr v F).erase x0).erase y1).card by
          have := card_erase_add_one hx0_nv; have := card_erase_add_one hy1; omega)
        have h1ne : y1 ≠ x0 := (mem_erase.mp hy1).1
        have h21 : y2 ≠ y1 := (mem_erase.mp hy2).1
        have h2ne : y2 ≠ x0 := (mem_erase.mp (mem_erase.mp hy2).2).1
        have h1B : ({x0, y1} : Finset α) ∈ B := by
          rw [hB_eq, mem_powersetCard]
          exact ⟨insert_subset_iff.mpr ⟨hx0_nv, singleton_subset_iff.mpr (mem_erase.mp hy1).2⟩,
            card_pair h1ne.symm⟩
        have h2B : ({x0, y2} : Finset α) ∈ B := by
          rw [hB_eq, mem_powersetCard]
          exact ⟨insert_subset_iff.mpr ⟨hx0_nv,
            singleton_subset_iff.mpr (mem_erase.mp (mem_erase.mp hy2).2).2⟩,
            card_pair h2ne.symm⟩
        exact hno_two_H y1 y2 h1ne h2ne h21.symm
          (hBH (mem_shadow.mpr ⟨card_pair h1ne.symm, _, h1B, Subset.rfl⟩))
          (hBH (mem_shadow.mpr ⟨card_pair h2ne.symm, _, h2B, Subset.rfl⟩))
      · have hSC : S ∈ C := mem_nonMemberSubfamily.mpr
          ⟨mem_nonMemberSubfamily.mpr ⟨hSF, hnuS⟩, hvS⟩
        have hS3 : 3 ≤ S.card := hl S hSF
        obtain ⟨y1, hy1⟩ := card_pos.mp (show 0 < (S.erase x0).card by
          have := card_erase_add_one hx0S; omega)
        obtain ⟨y2, hy2⟩ := card_pos.mp (show 0 < ((S.erase x0).erase y1).card by
          have := card_erase_add_one hx0S; have := card_erase_add_one hy1; omega)
        have h1ne : y1 ≠ x0 := (mem_erase.mp hy1).1
        have h21 : y2 ≠ y1 := (mem_erase.mp hy2).1
        have h2ne : y2 ≠ x0 := (mem_erase.mp (mem_erase.mp hy2).2).1
        exact hno_two_H y1 y2 h1ne h2ne h21.symm
          (hCH (mem_shadow.mpr ⟨card_pair h1ne.symm, S, hSC,
            insert_subset_iff.mpr ⟨hx0S, singleton_subset_iff.mpr (mem_erase.mp hy1).2⟩⟩))
          (hCH (mem_shadow.mpr ⟨card_pair h2ne.symm, S, hSC,
            insert_subset_iff.mpr ⟨hx0S,
              singleton_subset_iff.mpr (mem_erase.mp (mem_erase.mp hy2).2).2⟩⟩))
  · -- Case deg(u) = 5, |A| ≥ 6
    have hW_ge : (nbr u F).card ≤ W.card := card_le_card (nonedge_sub hn)
    have hdu5 : (nbr u F).card = 5 := by omega
    have hW5 : W.card = 5 := by omega
    have hA6 : 6 ≤ A.card := by change 6 ≤ (F.memberSubfamily u).card; omega
    have hA_sh_H : shatteredPairs A ⊆ H := (shatteredPairs_sub_shadow A).trans hAH
    have hH_le10 : H.card ≤ 10 := (card_le_card hH_sub_W).trans
      (by rw [card_powersetCard, hW5]; decide)
    have hAsh := five_shattered_sharp (link_ac hac u) hAu hW5
    change (6 ≤ A.card → 4 ≤ (shatteredPairs A).card) ∧
      (6 ≤ A.card → A.card ≤ (shatteredPairs A).card + 2) ∧
      (8 ≤ A.card → A.card ≤ (shatteredPairs A).card) at hAsh
    have hA_sh_ge4 : 4 ≤ (shatteredPairs A).card := hAsh.1 hA6
    have hA_sh_m2 : A.card ≤ (shatteredPairs A).card + 2 := hAsh.2.1 hA6
    have hA_le_H : A.card ≤ H.card :=
      (five_shadow_ge (link_ac hac u) (link_min hl u) hAu hW5).trans (card_le_card hAH)
    by_cases hG6 : G.card ≤ 6
    · omega
    have hG7' : 7 ≤ G.card := by omega
    have hGbd := pair_budget_five (hac.subfamily (omit_sub F u))
      (subfamily_vc hv (omit_sub F u)) hGu hW5 hG7'
    change G.card ≤ 5 + (shatteredPairs P).card at hGbd
    have hAP_le : (shatteredPairs A).card + (shatteredPairs P).card ≤ H.card := by
      have h := card_le_card (union_subset hA_sh_H hPH)
      rwa [card_union_of_disjoint hPA_disj] at h
    have hdv3e : (nbr v F).card = 3 := by omega
    have hA_le7 : A.card ≤ 7 := by
      by_contra! h8
      have := hAsh.2.2 h8; omega
    have hA6e : A.card = 6 := by
      by_contra hne6
      have hA7e : A.card = 7 := by omega
      have h6A := five_shattered_seven (link_ac hac u) hAu hW5 hA7e
      change 6 ≤ (shatteredPairs A).card at h6A
      omega
    have hG7 : 7 ≤ G.card := by omega
    have hH_eq : H.card = G.card - 1 := by omega
    have hB3 : B.card ≤ 3 := small_ac (link_ac hac v)
      (by rw [link_support]; exact hdv3e.le)
    have hC4 : 4 ≤ C.card := by omega
    have hC_hi : C.card ≤ 6 := by
      by_contra! h7
      have hC_cases : C.card = 7 ∨ 8 ≤ C.card := by omega
      rcases hC_cases with hc7 | hc8
      · have := five_shattered_seven hCac hCu hW5 hc7; omega
      · have := (five_shattered_sharp hCac hCu hW5).2.2 hc8; omega
    have hsg := five_shadow_gap_strong hCac hCl hCu hW5
    have hCH_le := card_le_card hCH
    have hC4e : C.card = 4 := by
      by_contra hne4
      have hC56 : C.card = 5 ∨ C.card = 6 := by omega
      rcases hC56 with hc5 | hc6
      · have := hsg.1 hc5; omega
      · have := hsg.2.1 hc6; omega
    have hH6e : H.card = 6 := by omega
    obtain ⟨Q, hQW, hQ4, hCsh_Q⟩ := hsg.2.2 hC4e (by omega)
    have hCsh_ge6 : 6 ≤ (shadow 2 C).card := by
      by_cases h4u : (usedPoints C).card ≤ 4
      · have := four_gap hCac hCl (card_pos.mp (by omega)) h4u; omega
      · have := large_two_five_gap hCac hCl hCu hW5 (by omega) (by omega); omega
    have hH_eq_Q : H = Q.powersetCard 2 := by
      have h1 : shadow 2 C = Q.powersetCard 2 := eq_of_subset_of_card_le hCsh_Q
        (by rw [card_powersetCard, hQ4, show Nat.choose 4 2 = 6 by decide]; exact hCsh_ge6)
      exact (eq_of_subset_of_card_le hCH (by omega)).symm.trans h1
    obtain ⟨x0, hx0⟩ := card_pos.mp (show 0 < (W \ Q).card by
      rw [card_sdiff_of_subset hQW, hW5, hQ4]; decide)
    obtain ⟨y, _, hyH⟩ := pair_in_cut_of_mem_used hl hne hn (mem_sdiff.mp hx0).1
    change ({x0, y} : Finset α) ∈ H at hyH
    rw [hH_eq_Q, mem_powersetCard] at hyH
    exact (mem_sdiff.mp hx0).2 (hyH.1 (mem_insert_self _ _))

omit [Fintype α] in
private theorem pair_kills_vc2 (hW5 : W.card = 5) (hnuW : u ∉ W) {T0 : Finset α}
    (hT0 : T0 ∈ W.powersetCard 3)
    (hCsub : W.powersetCard 3 \ {T0} ⊆ C) (hCF : C ⊆ F)
    (hEF : insert u E ∈ F) (hEW : E ⊆ W) (hEc : E.card = 2)
    (hnot_sub : ¬ E ⊆ T0) (hnot_comp : E ≠ W \ T0) :
    F.Shatters (W \ E) := by
  have hT0W := (mem_powersetCard.mp hT0).1
  have hT0c := (mem_powersetCard.mp hT0).2
  have hWEc : (W \ E).card = 3 := by rw [card_sdiff_of_subset hEW, hW5, hEc]
  intro S hS
  have hSW : S ⊆ W := hS.trans sdiff_subset
  have hSdisj : ∀ j ∈ S, j ∉ E := fun j hj => (mem_sdiff.mp (hS hj)).2
  have hSc_le : S.card ≤ 3 := hWEc ▸ card_le_card hS
  have hSc_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hSc_cases with h0 | h1 | h2 | h3
  · have hSe := card_eq_zero.mp h0
    subst hSe
    refine ⟨insert u E, hEF, ?_⟩
    ext j; simp only [mem_inter, mem_insert, mem_sdiff, notMem_empty, iff_false]
    rintro ⟨⟨hjW, hnj⟩, rfl | hjE⟩
    · exact hnuW hjW
    · exact hnj hjE
  · have hm : S ∪ E ∈ C := hCsub (mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hSW hEW, by
        rw [card_union_of_disjoint (disjoint_left.mpr hSdisj), h1, hEc]⟩,
      fun he => hnot_sub (subset_union_right.trans (mem_singleton.mp he).subset)⟩)
    refine ⟨S ∪ E, hCF hm, ?_⟩
    ext j; simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hnj⟩, hjS | hjE⟩
      · exact hjS
      · exact (hnj hjE).elim
    · intro hjS; exact ⟨⟨hSW hjS, hSdisj j hjS⟩, Or.inl hjS⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < E.card)
    have htry : insert a S ≠ T0 ∨ insert b S ≠ T0 := by
      by_contra! hboth
      have he : insert a S = insert b S := hboth.1.trans hboth.2.symm
      have hm : a ∈ insert b S := by rw [← he]; exact mem_insert_self _ _
      exact (mem_insert.mp hm).elim hab (hSdisj a · ha)
    rcases htry with hne | hne
    · have hm : insert a S ∈ C := hCsub (mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hEW ha, hSW⟩,
          by rw [card_insert_of_notMem (fun h => hSdisj a h ha), h2]⟩,
        fun he => hne (mem_singleton.mp he)⟩)
      refine ⟨insert a S, hCF hm, ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_sdiff]
      constructor
      · rintro ⟨⟨_, hnj⟩, rfl | hjS⟩
        · exact (hnj ha).elim
        · exact hjS
      · intro hjS; exact ⟨⟨hSW hjS, hSdisj j hjS⟩, Or.inr hjS⟩
    · have hm : insert b S ∈ C := hCsub (mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hEW hb, hSW⟩,
          by rw [card_insert_of_notMem (fun h => hSdisj b h hb), h2]⟩,
        fun he => hne (mem_singleton.mp he)⟩)
      refine ⟨insert b S, hCF hm, ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_sdiff]
      constructor
      · rintro ⟨⟨_, hnj⟩, rfl | hjS⟩
        · exact (hnj hb).elim
        · exact hjS
      · intro hjS; exact ⟨⟨hSW hjS, hSdisj j hjS⟩, Or.inr hjS⟩
  · have hSe : S = W \ E := eq_of_subset_of_card_le hS (by omega)
    subst hSe
    have hne : W \ E ≠ T0 := fun he => hnot_comp (by
      ext j; simp only [mem_sdiff]
      have h1 := Finset.ext_iff.mp he j
      simp only [mem_sdiff] at h1
      have := @hEW j; have := @hT0W j; tauto)
    have hm : W \ E ∈ C := hCsub (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, hWEc⟩,
      fun he => hne (mem_singleton.mp he)⟩)
    exact ⟨W \ E, hCF hm, inter_self _⟩

theorem seven_complete (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 7) :
    Complete F (usedPoints F) := by
  intro u hu v hv' hne
  by_contra hn
  have h1 := seven_link_le hac hv hl hgap hu hv' hne.symm hn hsize
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have h2 := seven_link_le hac hv hl hgap hv' hu hne hn' hsize
  let W := ((usedPoints F).erase u).erase v
  let A := F.memberSubfamily u
  let G := F.nonMemberSubfamily u
  let B := G.memberSubfamily v
  let C := G.nonMemberSubfamily v
  let H := shadow 2 (cut u v F)
  have hW_le : W.card ≤ 5 := by
    have := card_erase_add_one hu
    have := card_erase_add_one (mem_erase.mpr ⟨hne, hv'⟩)
    unfold W; omega
  have hCsub : C ⊆ F := (omit_sub G v).trans (omit_sub F u)
  have hCu : usedPoints C ⊆ W := (omit_used G v).trans (erase_subset_erase v (omit_used F u))
  have hGgap : (shadow 2 G).card ≤ G.card + 1 := near_delete hgap h1
  have hCgap : (shadow 2 C).card ≤ C.card + 1 := near_delete hGgap
    (by rw [nbr_omit hn' hne]; exact (card_le_card (fun S hS => by
      obtain ⟨hSG, hnv⟩ := mem_memberSubfamily.mp hS
      exact mem_memberSubfamily.mpr ⟨omit_sub F u hSG, hnv⟩)).trans h2)
  have hC_ne : C.Nonempty := by
    by_contra! hCe
    rw [hCe] at hCgap
    have hCG : B.card = G.card := by
      have := card_memberSubfamily_add_card_nonMemberSubfamily v G
      change B.card + C.card = G.card at this
      rw [hCe, card_empty] at this; omega
    have hGB_le : B.card ≤ (nbr v F).card :=
      (card_le_card (fun S hS => by
        obtain ⟨hSG, hnv⟩ := mem_memberSubfamily.mp hS
        exact mem_memberSubfamily.mpr ⟨omit_sub F u hSG, hnv⟩)).trans h2
    have hB_ge3 : 3 ≤ B.card := by
      have hGu_ne : G.Nonempty := by
        obtain ⟨S, hS, hvS⟩ := mem_used.mp hv'
        exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun huS => hn (mem_nbr.mpr
          ⟨hne, S, hS, huS, hvS⟩)⟩⟩
      have hdu3 := near_degree hac hv hl hgap hv' (by
        obtain ⟨S, hS, huS⟩ := mem_used.mp hu
        exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun hvS => hn' (mem_nbr.mpr
          ⟨hne.symm, S, hS, hvS, huS⟩)⟩⟩)
      have hmr := near_rows hac hv hl hgap hv' (by
        obtain ⟨S, hS, huS⟩ := mem_used.mp hu
        exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun hvS => hn' (mem_nbr.mpr
          ⟨hne.symm, S, hS, hvS, huS⟩)⟩⟩)
      have hBeq : B = F.memberSubfamily v := by
        ext S; simp only [B, G, mem_memberSubfamily, mem_nonMemberSubfamily]
        constructor
        · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
        · rintro ⟨hSF, hnv⟩
          exact ⟨⟨hSF, fun huS => hn (mem_nbr.mpr
            ⟨hne, insert v S, hSF, huS, mem_insert_self _ _⟩)⟩, hnv⟩
      rw [hBeq]; omega
    have hdu_ge : (nbr u F).card ≤ A.card := near_rows hac hv hl hgap hu (by
      obtain ⟨S, hS, hvS⟩ := mem_used.mp hv'
      exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun huS => hn (mem_nbr.mpr
        ⟨hne, S, hS, huS, hvS⟩)⟩⟩)
    have hpc := nonedge_pair_count hne.symm hn
    have hAG := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have hB_shadow : 3 ≤ H.card := by
      have hB_ne : B.Nonempty := card_pos.mp (by omega)
      obtain ⟨S, hS⟩ := hB_ne
      have hSl : 2 ≤ S.card := link_min hl v S (by
        obtain ⟨hSG, hnv⟩ := mem_memberSubfamily.mp hS
        exact mem_memberSubfamily.mpr ⟨omit_sub F u hSG, hnv⟩)
      have hBH : shadow 2 B ⊆ H := by
        change shadow 2 B ⊆ shadow 2 (cut u v F)
        rw [cut_comm]
        exact shadow_mono (fun T hT => by
          obtain ⟨hTG, hnv⟩ := mem_memberSubfamily.mp hT
          exact nonedge_section hne hn' (mem_memberSubfamily.mpr ⟨omit_sub F u hTG, hnv⟩))
      have hBsh := shadow_two_ge_three (link_ac (hac.subfamily (omit_sub F u)) v)
        (link_min (hl.subfamily (omit_sub F u)) v) hB_ge3
      change 3 ≤ (shadow 2 B).card at hBsh
      have hBsh_le := card_le_card hBH
      omega
    change A.card + G.card = F.card at hAG
    change (nbr u F).card + (nbr v F).card + H.card = (shadow 2 F).card at hpc
    change A.card ≤ (nbr u F).card at h1
    omega
  have hC_used5 : (usedPoints C).card = 5 := by
    by_contra hne5
    have hle4 : (usedPoints C).card ≤ 4 := by have := card_le_card hCu; omega
    exact hCgap.not_gt (four_gap (hac.subfamily hCsub) (hl.subfamily hCsub) hC_ne hle4)
  have hW5 : W.card = 5 := by have := card_le_card hCu; omega
  have hCW : usedPoints C = W := eq_of_subset_of_card_le hCu (by omega)
  have hC9 : 9 ≤ C.card := by
    by_contra! hlt
    have := large_two_five_gap (hac.subfamily hCsub) (hl.subfamily hCsub) hCu hW5
      (card_pos.mpr hC_ne) (by omega)
    omega
  have hC3 : C ⊆ W.powersetCard 3 := fun S hS => by
    have hlo := hl S (hCsub hS)
    have hhi : S.card ≤ 5 := hW5 ▸ card_le_card ((in_used hS).trans hCu)
    have hne5 : S.card ≠ 5 := fun h5 => by
      have htop := eq_of_subset_of_card_le ((in_used hS).trans hCu) (by omega)
      have hle1 : C.card ≤ 1 := card_le_one.mpr fun X hx Y hy =>
        (hac _ (hCsub hx) _ (hCsub hS) (((in_used hx).trans hCu).trans htop.symm.subset)).trans
        (hac _ (hCsub hy) _ (hCsub hS) (((in_used hy).trans hCu).trans htop.symm.subset)).symm
      omega
    have hne4 : S.card ≠ 4 := fun h4 => by
      obtain ⟨_, _, _, _, hle7, _⟩ := four_set_blocks (hac.subfamily hCsub) hCu hW5 hS h4
      omega
    exact mem_powersetCard.mpr ⟨(in_used hS).trans hCu, by omega⟩
  have hmiss : (W.powersetCard 3 \ C).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hC3
    rw [card_powersetCard, hW5, show Nat.choose 5 3 = 10 by decide] at this; omega
  obtain ⟨T0, hT0, hCsubT0⟩ : ∃ T0 ∈ W.powersetCard 3, W.powersetCard 3 \ {T0} ⊆ C := by
    rcases (W.powersetCard 3 \ C).eq_empty_or_nonempty with hem | ⟨T0, hT0m⟩
    · obtain ⟨T0, hT0⟩ := card_pos.mp (show 0 < (W.powersetCard 3).card by
        rw [card_powersetCard, hW5]; decide)
      exact ⟨T0, hT0, fun S hS => by
        by_contra hnC
        have : S ∈ W.powersetCard 3 \ C := mem_sdiff.mpr ⟨(mem_sdiff.mp hS).1, hnC⟩
        simp [hem] at this⟩
    · have heq : W.powersetCard 3 \ C = {T0} := eq_of_subset_of_card_le
        (by intro S hS; exact mem_singleton.mpr (card_le_one.mp hmiss _ hS _ hT0m))
        (by rw [card_singleton]; exact card_pos.mpr ⟨T0, hT0m⟩)
      refine ⟨T0, (mem_sdiff.mp hT0m).1, fun S hS => ?_⟩
      by_contra hnC
      have : S ∈ W.powersetCard 3 \ C := mem_sdiff.mpr ⟨(mem_sdiff.mp hS).1, hnC⟩
      rw [heq, mem_singleton] at this
      exact (mem_sdiff.mp hS).2 (mem_singleton.mpr this)
  have hAu_sub : usedPoints A ⊆ W := by unfold A; rw [link_support]; exact nonedge_sub hn
  have hA_ge : (nbr u F).card ≤ A.card := near_rows hac hv hl hgap hu (by
    obtain ⟨S, hS, hvS⟩ := mem_used.mp hv'
    exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun huS => hn (mem_nbr.mpr
      ⟨hne, S, hS, huS, hvS⟩)⟩⟩)
  have hdu3 : 3 ≤ (nbr u F).card := near_degree hac hv hl hgap hu (by
    obtain ⟨S, hS, hvS⟩ := mem_used.mp hv'
    exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hS, fun huS => hn (mem_nbr.mpr
      ⟨hne, S, hS, huS, hvS⟩)⟩⟩)
  have hA_eq_du : A.card = (nbr u F).card := by
    change A.card ≤ (nbr u F).card at h1; omega
  have hE_form (E : Finset α) (hEA : E ∈ A) : E.card = 2 ∨ E = T0 := by
    have hEW : E ⊆ W := (in_used hEA).trans hAu_sub
    have hlo : 2 ≤ E.card := link_min hl u E hEA
    by_cases h2e : E.card = 2
    · exact Or.inl h2e
    refine Or.inr ?_
    obtain ⟨T1, hT1E, hT1c⟩ := exists_subset_card_eq (by omega : 3 ≤ E.card)
    have hT1p : T1 ∈ W.powersetCard 3 := mem_powersetCard.mpr ⟨hT1E.trans hEW, hT1c⟩
    have hT1_eq : T1 = T0 := by
      by_contra hne0
      have hT1C : T1 ∈ C := hCsubT0 (mem_sdiff.mpr ⟨hT1p, fun h => hne0 (mem_singleton.mp h)⟩)
      have hEq := hac _ (hCsub hT1C) _ (mem_memberSubfamily.mp hEA).1
        (hT1E.trans (subset_insert u E))
      exact ((by simp [W] : u ∉ W) (hEW (hT1E (hEq.symm ▸ mem_insert_self u E)))).elim
    by_contra hEne
    have hlt : 3 < E.card := by
      by_contra! hle3
      exact hEne ((eq_of_subset_of_card_le hT1E (by omega)).symm.trans hT1_eq)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (E \ T0).card by
      rw [card_sdiff_of_subset (hT1_eq ▸ hT1E), (mem_powersetCard.mp hT0).2]; omega)
    obtain ⟨hxE, hnxT⟩ := mem_sdiff.mp hx
    obtain ⟨P, hPT0, hPc⟩ := exists_subset_card_eq (show 2 ≤ T0.card by
      rw [(mem_powersetCard.mp hT0).2]; decide)
    have hT2p : insert x P ∈ W.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hEW hxE, hPT0.trans (mem_powersetCard.mp hT0).1⟩,
        by rw [card_insert_of_notMem (fun h => hnxT (hPT0 h)), hPc]⟩
    have hT2C : insert x P ∈ C := hCsubT0 (mem_sdiff.mpr ⟨hT2p, fun h =>
      hnxT ((mem_singleton.mp h) ▸ mem_insert_self x P)⟩)
    have hEq := hac _ (hCsub hT2C) _ (mem_memberSubfamily.mp hEA).1
      (insert_subset_iff.mpr ⟨mem_insert_of_mem hxE,
        hPT0.trans ((hT1_eq ▸ hT1E).trans (subset_insert u E))⟩)
    have : u ∈ insert x P := hEq.symm ▸ mem_insert_self u E
    exact ((by simp [W] : u ∉ W) ((mem_powersetCard.mp hT2p).1 this)).elim
  have hnuW : u ∉ W := by simp [W]
  have hpair_contra (E : Finset α) (hEA : E ∈ A) (hEc : E.card = 2)
      (hns : ¬ E ⊆ T0) (hnc : E ≠ W \ T0) : False := by
    have hEW : E ⊆ W := (in_used hEA).trans hAu_sub
    have hsh := pair_kills_vc2 hW5 hnuW hT0 hCsubT0 hCsub (mem_memberSubfamily.mp hEA).1
      hEW hEc hns hnc
    -- Fix u ∉ W \ E for empty trace inside pair_kills_vc2? Already ensured by hnuW!
    have := hsh.card_le_vcDim.trans hv
    rw [card_sdiff_of_subset hEW, hW5, hEc] at this
    omega
  by_cases hT0A : T0 ∈ A
  · have hrest : 2 ≤ (A.erase T0).card := by
      have := card_erase_add_one hT0A; omega
    have hpick : ∃ E ∈ A.erase T0, E ≠ W \ T0 := by
      by_contra! hall
      have h1 : (A.erase T0).card ≤ 1 := card_le_one.mpr fun X hx Y hy =>
        (hall X hx).trans (hall Y hy).symm
      omega
    obtain ⟨E, hEm, hnc⟩ := hpick
    have hEA := (mem_erase.mp hEm).2
    have hEc : E.card = 2 := (hE_form E hEA).resolve_right (mem_erase.mp hEm).1
    have hns : ¬ E ⊆ T0 := fun hs' => (mem_erase.mp hEm).1
      (link_ac hac u _ hEA _ hT0A hs')
    exact hpair_contra E hEA hEc hns hnc
  · have hA_sub : A ⊆ insert (W \ T0) (T0.powersetCard 2) := by
      intro E hEA
      have hEc : E.card = 2 := (hE_form E hEA).resolve_right (fun e => hT0A (e ▸ hEA))
      by_cases hcomp : E = W \ T0
      · exact hcomp ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_powersetCard.mpr ⟨?_, hEc⟩)
        by_contra hns
        exact hpair_contra E hEA hEc hns hcomp
    by_cases hcompA : W \ T0 ∈ A
    · have hrest : A.erase (W \ T0) ⊆ T0.powersetCard 2 := fun E hE =>
        (mem_insert.mp (hA_sub (mem_erase.mp hE).2)).resolve_left (mem_erase.mp hE).1
      have hT0_card : (T0.powersetCard 2).card = 3 := by
        rw [card_powersetCard, (mem_powersetCard.mp hT0).2]; decide
      have hrest_c : 2 ≤ (A.erase (W \ T0)).card := by
        have := card_erase_add_one hcompA; omega
      have hT0_used : T0 ⊆ usedPoints (A.erase (W \ T0)) := by
        obtain ⟨E1, h1⟩ := card_pos.mp (by omega : 0 < (A.erase (W \ T0)).card)
        obtain ⟨E2, h2⟩ := card_pos.mp (show 0 < ((A.erase (W \ T0)).erase E1).card by
          have := card_erase_add_one h1; omega)
        have h2m := (mem_erase.mp h2).2
        have h12 := (mem_erase.mp h2).1.symm
        have h1p := mem_powersetCard.mp (hrest h1)
        have h2p := mem_powersetCard.mp (hrest h2m)
        have hgt : 2 < (E1 ∪ E2).card := by
          by_contra! hle
          exact h12 ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
            (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
        have hEq := eq_of_subset_of_card_le (union_subset h1p.1 h2p.1)
          (by rw [(mem_powersetCard.mp hT0).2]; omega)
        intro j hj
        rw [← hEq] at hj
        exact (mem_union.mp hj).elim (in_used h1 ·) (in_used h2m ·)
      have hW_sub : W ⊆ usedPoints A := fun j hj => by
        by_cases hjT : j ∈ T0
        · exact mem_used.mpr (let ⟨E, hE, hjE⟩ := mem_used.mp (hT0_used hjT)
            ⟨E, (mem_erase.mp hE).2, hjE⟩)
        · exact in_used hcompA (mem_sdiff.mpr ⟨hj, hjT⟩)
      have hdu5 : (nbr u F).card = 5 := by
        have h1W : W.card ≤ (usedPoints A).card := card_le_card hW_sub
        have h2W : (usedPoints A).card ≤ W.card := card_le_card hAu_sub
        have hEqA : (usedPoints A).card = (nbr u F).card := by
          change (usedPoints (F.memberSubfamily u)).card = (nbr u F).card; rw [link_support]
        omega
      have hA_le4 : A.card ≤ 4 := (card_le_card hA_sub).trans
        ((card_insert_le _ _).trans (by rw [hT0_card]))
      omega
    · have hA_in_T0 : A ⊆ T0.powersetCard 2 := fun E hE =>
        (mem_insert.mp (hA_sub hE)).resolve_left (fun e => hcompA (e ▸ hE))
      have hT0_card : (T0.powersetCard 2).card = 3 := by
        rw [card_powersetCard, (mem_powersetCard.mp hT0).2]; decide
      have hA_eq : A = T0.powersetCard 2 :=
        eq_of_subset_of_card_le hA_in_T0 (by omega)
      have hT0W := (mem_powersetCard.mp hT0).1
      have hT0c := (mem_powersetCard.mp hT0).2
      obtain ⟨a, haT0⟩ := card_pos.mp (by omega : 0 < T0.card)
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (T0.erase a).card by
        have := card_erase_add_one haT0; omega)
      have hbT0 := (mem_erase.mp hb).2
      have hba := (mem_erase.mp hb).1
      let S := insert a (W \ T0)
      have hSc : S.card = 3 := by
        rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 haT0),
          card_sdiff_of_subset hT0W, hW5, hT0c]
      have hsh : F.Shatters S := by
        intro P hP
        by_cases hP0 : P = ∅
        · subst hP0
          have hm : T0.erase a ∈ A := by
            rw [hA_eq, mem_powersetCard]
            exact ⟨erase_subset _ _, by have := card_erase_add_one haT0; omega⟩
          refine ⟨insert u (T0.erase a), (mem_memberSubfamily.mp hm).1, ?_⟩
          ext j; simp only [mem_inter, mem_insert, S, mem_sdiff, notMem_empty, iff_false]
          rintro ⟨hS', rfl | hjE⟩
          · exact hnuW (hS'.elim (fun e => e ▸ hT0W haT0) And.left)
          · rcases hS' with rfl | ⟨_, hnjT⟩
            · exact (mem_erase.mp hjE).1 rfl
            · exact hnjT (mem_of_mem_erase hjE)
        · by_cases hPa : P = {a}
          · subst hPa
            have hm : ({a, b} : Finset α) ∈ A := by
              rw [hA_eq, mem_powersetCard]
              exact ⟨insert_subset_iff.mpr ⟨haT0, singleton_subset_iff.mpr hbT0⟩, card_pair hba.symm⟩
            refine ⟨insert u {a, b}, (mem_memberSubfamily.mp hm).1, ?_⟩
            ext j; simp only [mem_inter, mem_insert, mem_singleton, S, mem_sdiff]
            constructor
            · rintro ⟨hjS, hju⟩
              rcases hjS with rfl | ⟨hjW, hnjT⟩
              · rcases hju with h | h | h
                · exact (hnuW (h ▸ hT0W haT0)).elim
                · exact h
                · exact (hba h.symm).elim
              · rcases hju with h | h | h
                · exact (hnuW (h ▸ hjW)).elim
                · exact (hnjT (h ▸ haT0)).elim
                · exact (hnjT (h ▸ hbT0)).elim
            · rintro rfl; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · have hPc_le : P.card ≤ 3 := hSc ▸ card_le_card hP
            have hPc_pos : 1 ≤ P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hP0)
            have hPW : P ⊆ W := hP.trans (insert_subset_iff.mpr ⟨hT0W haT0, sdiff_subset⟩)
            have hPhit : (P ∩ (W \ T0)).Nonempty := by
              by_contra hem
              rw [not_nonempty_iff_eq_empty] at hem
              have hPsub : P ⊆ {a} := fun j hj => by
                rcases mem_insert.mp (hP hj) with rfl | hjW
                · exact mem_singleton_self _
                · have : j ∈ P ∩ (W \ T0) := mem_inter.mpr ⟨hj, hjW⟩
                  simp [hem] at this
              exact hPa (eq_of_subset_of_card_le hPsub (by
                have := card_le_card hPsub; rw [card_singleton] at this ⊢; omega))
            obtain ⟨d, hd⟩ := hPhit
            have hdnT : d ∉ T0 := (mem_sdiff.mp (mem_inter.mp hd).2).2
            have hdP : d ∈ P := (mem_inter.mp hd).1
            have hP_cases : P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
            rcases hP_cases with h1 | h2 | h3
            · have hPd : P = {d} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hdP)
                (by rw [card_singleton, h1])).symm
              subst hPd
              have hm : insert d (T0.erase a) ∈ C := hCsubT0 (mem_sdiff.mpr ⟨mem_powersetCard.mpr
                ⟨insert_subset_iff.mpr ⟨hPW hdP, (erase_subset _ _).trans hT0W⟩,
                  by rw [card_insert_of_notMem (fun h => hdnT (mem_of_mem_erase h))];
                     have := card_erase_add_one haT0; omega⟩,
                fun h => hdnT ((mem_singleton.mp h) ▸ mem_insert_self _ _)⟩)
              refine ⟨insert d (T0.erase a), hCsub hm, ?_⟩
              ext j; simp only [mem_inter, mem_insert, mem_singleton, S, mem_sdiff]
              constructor
              · rintro ⟨rfl | ⟨_, hnjT⟩, rfl | hjE⟩
                · exact (hdnT haT0).elim
                · exact ((mem_erase.mp hjE).1 rfl).elim
                · rfl
                · exact (hnjT (mem_of_mem_erase hjE)).elim
              · rintro rfl; exact ⟨Or.inr (mem_sdiff.mp (mem_inter.mp hd).2), Or.inl rfl⟩
            · have hm : insert b P ∈ C := hCsubT0 (mem_sdiff.mpr ⟨mem_powersetCard.mpr
                ⟨insert_subset_iff.mpr ⟨hT0W hbT0, hPW⟩,
                  by rw [card_insert_of_notMem (fun hbP => by
                       rcases mem_insert.mp (hP hbP) with rfl | hbW
                       · exact hba rfl
                       · exact (mem_sdiff.mp hbW).2 hbT0), h2]⟩,
                fun h => hdnT ((mem_singleton.mp h) ▸ mem_insert_of_mem hdP)⟩)
              refine ⟨insert b P, hCsub hm, ?_⟩
              ext j; simp only [mem_inter, mem_insert, S, mem_sdiff]
              constructor
              · rintro ⟨rfl | ⟨_, hnjT⟩, rfl | hjP⟩
                · exact (hba rfl).elim
                · exact hjP
                · exact (hnjT hbT0).elim
                · exact hjP
              · intro hjP; exact ⟨(mem_insert.mp (hP hjP)).imp_right mem_sdiff.mp, Or.inr hjP⟩
            · have hPS : P = S := eq_of_subset_of_card_le hP (by omega)
              subst hPS
              have hm : S ∈ C := hCsubT0 (mem_sdiff.mpr ⟨mem_powersetCard.mpr
                ⟨hPW, hSc⟩, fun h => hdnT ((mem_singleton.mp h) ▸ hdP)⟩)
              exact ⟨S, hCsub hm, inter_self _⟩
      have := hsh.card_le_vcDim.trans hv
      omega

end VCShadow.Sections
#print axioms VCShadow.Sections.five_shattered_sharp
#print axioms VCShadow.Sections.five_shadow_ge
#print axioms VCShadow.Sections.large_two_five_gap
#print axioms VCShadow.Sections.seven_link_le
#print axioms VCShadow.Sections.seven_complete
