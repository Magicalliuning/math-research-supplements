import SixClassify
import SevenGap

/-!
# No dimension-three counterexample uses at most nine points

Combining `Lubell.five_petals` (FanNine) with `Sections.six_gap_one_classify`
(SixClassify) rules out all `Failure3` configurations on at most nine used points.
This raises the support lower bound for any residual `d = 3` family from 9 to 10.
-/
namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

omit [Fintype α] in
private theorem missing_eq_of_gaps {x y z : α} (_hx : x ∈ usedPoints F) (_hy : y ∈ usedPoints F)
    (hxy : x ≠ y) (hz : z ∈ usedPoints F) (hzx : z ≠ x) (hzy : z ≠ y)
    (hg : gaps 3 F {x, y} = {z}) : missingLink F x y = {z} := by
  ext i
  rw [in_missing, mem_singleton]
  constructor
  · rintro ⟨hi, hix, hiy, hhole⟩
    have hmem : i ∈ gaps 3 F {x, y} := mem_filter.mpr
      ⟨hi, by simp [hix, hiy], by
        have hns := (hole_iff (F := F) hxy hix hiy).mp hhole
        have heq : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
        rwa [heq]⟩
    rw [hg, mem_singleton] at hmem
    exact hmem
  · rintro rfl
    have hmem : i ∈ gaps 3 F {x, y} := hg ▸ mem_singleton_self _
    have hns : insert i ({x, y} : Finset α) ∉ shadow 3 F := (mem_filter.mp hmem).2.2
    refine ⟨hz, hzx, hzy, (hole_iff hxy hzx hzy).mpr ?_⟩
    have heq : insert i ({x, y} : Finset α) = {x, y, i} := by ext j; simp; tauto
    rwa [← heq]

omit [Fintype α] in
/-- From `Q.powersetCard 4 \ {W4}` (with `Q = T ∪ W4`, `|T| = 3`, `|W4| = 4`, disjoint),
every trace on a 3-subset `E ⊆ Q` with `E ≠ T` is realized. -/
private theorem base_shatters_triple {Q T W4 E : Finset α}
    (hQT : Q = T ∪ W4) (hTc : T.card = 3) (hW4c : W4.card = 4)
    (hdisj : Disjoint T W4)
    (hEQ : E ⊆ Q) (hEc : E.card = 3) (hEneT : E ≠ T)
    (hF : Q.powersetCard 4 \ {W4} ⊆ F) : F.Shatters E := by
  have hq : Q.card = 7 := by rw [hQT, card_union_of_disjoint hdisj, hTc, hW4c]
  intro S hSE
  have hQE : (Q \ E).card = 4 := by rw [card_sdiff_of_subset hEQ, hq, hEc]
  have hSc_le : S.card ≤ 3 := hEc ▸ card_le_card hSE
  by_cases hS0 : S = ∅
  · subst hS0
    have hneW4 : Q \ E ≠ W4 := fun heq => hEneT (by
      ext i
      constructor
      · intro hiE
        by_contra hinT
        have hiW : i ∈ W4 := (mem_union.mp (hQT ▸ hEQ hiE)).resolve_left hinT
        exact (mem_sdiff.mp (heq ▸ hiW)).2 hiE
      · intro hiT
        by_contra hinE
        have hiW : i ∈ W4 := heq ▸ mem_sdiff.mpr ⟨hQT ▸ mem_union_left _ hiT, hinE⟩
        exact disjoint_left.mp hdisj hiT hiW)
    refine ⟨Q \ E, hF (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, hQE⟩,
      fun h => hneW4 (mem_singleton.mp h)⟩), inter_sdiff_self E Q⟩
  have hSc_pos : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
  have hcard : 2 ≤ ((Q \ E).powersetCard (4 - S.card)).card := by
    rw [card_powersetCard, hQE]
    interval_cases h : S.card <;> decide
  have h1lt : 1 < ((Q \ E).powersetCard (4 - S.card)).card := by omega
  obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp h1lt
  have hmk (R : Finset α) (hR : R ∈ (Q \ E).powersetCard (4 - S.card)) :
      S ∪ R ∈ Q.powersetCard 4 ∧ E ∩ (S ∪ R) = S := by
    obtain ⟨hRQ, hRc⟩ := mem_powersetCard.mp hR
    have hdisj : Disjoint S R := disjoint_left.mpr fun i hiS hiR =>
      (mem_sdiff.mp (hRQ hiR)).2 (hSE hiS)
    refine ⟨mem_powersetCard.mpr ⟨union_subset (hSE.trans hEQ) (hRQ.trans sdiff_subset), by
      rw [card_union_of_disjoint hdisj, hRc]; omega⟩, ?_⟩
    ext i; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hiE, hiS | hiR⟩
      · exact hiS
      · exact ((mem_sdiff.mp (hRQ hiR)).2 hiE).elim
    · intro hiS; exact ⟨hSE hiS, Or.inl hiS⟩
  have hne_sr (h1 : S ∪ R1 = W4) (h2 : S ∪ R2 = W4) : False := hne (by
    have h1' := (mem_powersetCard.mp hR1).1
    have h2' := (mem_powersetCard.mp hR2).1
    ext i
    have hi := Finset.ext_iff.mp (h1.trans h2.symm) i
    simp only [mem_union] at hi
    constructor
    · intro hr1; exact (hi.mp (Or.inr hr1)).resolve_left fun hs => (mem_sdiff.mp (h1' hr1)).2 (hSE hs)
    · intro hr2; exact (hi.mpr (Or.inr hr2)).resolve_left fun hs => (mem_sdiff.mp (h2' hr2)).2 (hSE hs))
  by_cases h1 : S ∪ R1 = W4
  · exact ⟨S ∪ R2, hF (mem_sdiff.mpr ⟨(hmk R2 hR2).1, fun h => hne_sr h1 (mem_singleton.mp h)⟩),
      (hmk R2 hR2).2⟩
  · exact ⟨S ∪ R1, hF (mem_sdiff.mpr ⟨(hmk R1 hR1).1, fun h => h1 (mem_singleton.mp h)⟩),
      (hmk R1 hR1).2⟩

omit [Fintype α] in
/-- From `Q.powersetCard 4 \ {W4}` (with `Q = T ∪ W4`, `|T| = 3`, `|W4| = 4`, disjoint),
every nonempty trace on `insert q T` (for `q ∈ W4`) except `{q}` is realized. -/
private theorem base_shatters_Tq_except {Q T W4 : Finset α} {q : α}
    (hQT : Q = T ∪ W4) (hTc : T.card = 3) (hW4c : W4.card = 4)
    (hdisj : Disjoint T W4) (hqW : q ∈ W4)
    (hF : Q.powersetCard 4 \ {W4} ⊆ F)
    {S : Finset α} (hSTq : S ⊆ insert q T) (hSne : S.Nonempty) (hSneq : S ≠ {q}) :
    ∃ Y ∈ F, insert q T ∩ Y = S := by
  have hQ7 : Q.card = 7 := by rw [hQT, card_union_of_disjoint hdisj, hTc, hW4c]
  have hqnotT : q ∉ T := fun h => disjoint_left.mp hdisj h hqW
  have hTqQ : insert q T ⊆ Q := by
    rw [hQT]; exact insert_subset_iff.mpr ⟨mem_union_right _ hqW, subset_union_left⟩
  have hTqc : (insert q T).card = 4 := by rw [card_insert_of_notMem hqnotT, hTc]
  have hQdiff : Q \ insert q T = W4.erase q := by
    ext i; simp only [hQT, mem_sdiff, mem_union, mem_insert, mem_erase]
    constructor
    · rintro ⟨hiT | hiW, hnot⟩
      · exact (hnot (Or.inr hiT)).elim
      · exact ⟨fun e => hnot (Or.inl e), hiW⟩
    · rintro ⟨hne, hiW⟩
      exact ⟨Or.inr hiW, fun h => h.elim hne (fun hiT => disjoint_left.mp hdisj hiT hiW)⟩
  have hQTqc : (Q \ insert q T).card = 3 := by rw [hQdiff, card_erase_of_mem hqW, hW4c]
  have hSc_pos : 1 ≤ S.card := card_pos.mpr hSne
  have hSc_le : S.card ≤ 4 := hTqc ▸ card_le_card hSTq
  have hne_W4 (R : Finset α) (hR : R ⊆ Q \ insert q T) : S ∪ R ≠ W4 := by
    intro heq
    have hST : (S ∩ T).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have hSq : S ⊆ {q} := fun i hiS => by
        rcases mem_insert.mp (hSTq hiS) with rfl | hiT
        · exact mem_singleton_self _
        · have : i ∈ S ∩ T := mem_inter.mpr ⟨hiS, hiT⟩
          simp [hem] at this
      exact hSneq (eq_of_subset_of_card_le hSq (by rw [card_singleton]; omega))
    obtain ⟨t, ht⟩ := hST
    have htW : t ∈ W4 := heq ▸ mem_union_left _ (mem_inter.mp ht).1
    exact disjoint_left.mp hdisj (mem_inter.mp ht).2 htW
  have hneed : 4 - S.card ≤ (Q \ insert q T).card := by omega
  obtain ⟨R, hRQ, hRc⟩ := exists_subset_card_eq hneed
  have hdisjSR : Disjoint S R := disjoint_left.mpr fun i hiS hiR =>
    (mem_sdiff.mp (hRQ hiR)).2 (hSTq hiS)
  have hmem : S ∪ R ∈ Q.powersetCard 4 \ {W4} :=
    mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hSTq.trans hTqQ) (hRQ.trans sdiff_subset), by
      rw [card_union_of_disjoint hdisjSR, hRc]; omega⟩, fun h => hne_W4 R hRQ (mem_singleton.mp h)⟩
  refine ⟨S ∪ R, hF hmem, ?_⟩
  ext i; simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hiT, hiS | hiR⟩
    · exact hiS
    · exact ((mem_sdiff.mp (hRQ hiR)).2 hiT).elim
  · intro hiS; exact ⟨hSTq hiS, Or.inl hiS⟩

omit [Fintype α] in
/-- On `U.powersetCard 4` (or minus `X`), with `U = insert t W` (`|W| = 5`, `t ∉ W`),
and all five sets `insert i T ∈ F` for `i ∈ W`, some 4-set `S ⊆ W` is shattered by `F`. -/
private theorem kill_size_six_twin {T W U X : Finset α} {x y t : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 3) (hW5 : W.card = 5) (htW : t ∉ W)
    (hU : U = insert t W) (hxU : x ∉ U) (hyU : y ∉ U) (hxy : x ≠ y)
    (hT_eq : T = {x, y, t}) (hpet : ∀ i ∈ W, insert i T ∈ F)
    (hDsub : U.powersetCard 4 \ {X} ⊆ twins x y F)
    (hX : X ∈ U.powersetCard 4) : False := by
  have hsubX (hcase : t ∈ X ∨ t ∉ X) : False := by
    have hex_S : ∃ S ∈ W.powersetCard 4, ∃ e ∈ W, W = insert e S ∧
        S ≠ X ∧ (t ∈ X → e ∉ X) := by
      rcases hcase with htX | htnX
      · have hXc : X.card = 4 := (mem_powersetCard.mp hX).2
        have hXe : (X.erase t).card = 3 := by rw [card_erase_of_mem htX, hXc]
        have hWdiff : (W \ X.erase t).Nonempty := sdiff_nonempty.mpr fun hs => by
          have := card_le_card hs; omega
        obtain ⟨e, he⟩ := hWdiff
        obtain ⟨heW, heX⟩ := mem_sdiff.mp he
        have henX : e ∉ X := fun h => heX (mem_erase.mpr ⟨fun hh => htW (hh ▸ heW), h⟩)
        refine ⟨W.erase e, mem_powersetCard.mpr ⟨erase_subset _ _, by
          rw [card_erase_of_mem heW, hW5]⟩, e, heW, (insert_erase heW).symm,
          fun hh => htW (erase_subset _ _ (hh ▸ htX)),
          fun _ => henX⟩
      · have hW4c : (W.powersetCard 4).card = 5 := by rw [card_powersetCard, hW5]; decide
        obtain ⟨S1, hS1, S2, hS2, hne⟩ := one_lt_card.mp (show 1 < (W.powersetCard 4).card by omega)
        have hpick : ∃ S ∈ W.powersetCard 4, S ≠ X :=
          if h1 : S1 = X then ⟨S2, hS2, fun h2 => hne (h1.trans h2.symm)⟩ else ⟨S1, hS1, h1⟩
        obtain ⟨S, hSW4, hSneX⟩ := hpick
        obtain ⟨hSW, hSc⟩ := mem_powersetCard.mp hSW4
        have hcard1 : (W \ S).card = 1 := by rw [card_sdiff_of_subset hSW, hW5, hSc]
        obtain ⟨e, he⟩ := card_eq_one.mp hcard1
        have heWS : e ∈ W \ S := he ▸ mem_singleton_self e
        have heW : e ∈ W := (mem_sdiff.mp heWS).1
        have hWe : W = insert e S := by
          ext i; simp only [mem_insert]
          constructor
          · intro hiW
            by_cases hiS : i ∈ S
            · exact Or.inr hiS
            · exact Or.inl (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hiW, hiS⟩))
          · rintro (rfl | hiS); exact heW; exact hSW hiS
        exact ⟨S, hSW4, e, heW, hWe, hSneX, fun hh => (htnX hh).elim⟩
    obtain ⟨S, hSW4, e, heW, hWe, hSneX, he_avoid⟩ := hex_S
    obtain ⟨hSW, hSc⟩ := mem_powersetCard.mp hSW4
    have heS : e ∉ S := fun h => by
      have hcard := congrArg card hWe
      rw [insert_eq_of_mem h, hW5, hSc] at hcard; omega
    have hdisj_xyS : ∀ i ∈ S, i ≠ x ∧ i ≠ y ∧ i ≠ t := fun i hiS => by
      have hiU : i ∈ U := hU ▸ mem_insert_of_mem (hSW hiS)
      exact ⟨fun h => hxU (h ▸ hiU), fun h => hyU (h ▸ hiU), fun h => htW (h ▸ hSW hiS)⟩
    have hlift (A : Finset α) (hA : A ∈ U.powersetCard 4) (hAneX : A ≠ X) :
        insert x A ∈ F :=
      (twins_lift hac (hDsub (mem_sdiff.mpr ⟨hA, fun h => hAneX (mem_singleton.mp h)⟩))).2.2.1
    have hsh : F.Shatters S := by
      intro R hRS
      have hRc_le : R.card ≤ 4 := hSc ▸ card_le_card hRS
      have hcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · have hRe : R = ∅ := card_eq_zero.mp h0
        subst hRe
        refine ⟨insert e T, hpet e heW, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton, hT_eq, notMem_empty, iff_false]
        rintro ⟨hiS, rfl | rfl | rfl | rfl⟩
        · exact heS hiS
        · exact (hdisj_xyS i hiS).1 rfl
        · exact (hdisj_xyS i hiS).2.1 rfl
        · exact (hdisj_xyS i hiS).2.2 rfl
      · obtain ⟨p, rfl⟩ := card_eq_one.mp h1
        have hpS : p ∈ S := singleton_subset_iff.mp hRS
        refine ⟨insert p T, hpet p (hSW hpS), ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton, hT_eq]
        constructor
        · rintro ⟨hiS, hmem⟩
          rcases hmem with hip | hix | hiy | hit
          · exact hip
          · exact ((hdisj_xyS i hiS).1 hix).elim
          · exact ((hdisj_xyS i hiS).2.1 hiy).elim
          · exact ((hdisj_xyS i hiS).2.2 hit).elim
        · intro hip; rw [hip]; exact ⟨hpS, Or.inl rfl⟩
      · let A := insert t (insert e R)
        have htR : t ∉ R := fun h => (hdisj_xyS t (hRS h)).2.2 rfl
        have heR : e ∉ R := fun h => heS (hRS h)
        have hte : t ≠ e := fun h => htW (h ▸ heW)
        have hAU : A ∈ U.powersetCard 4 := mem_powersetCard.mpr ⟨by
          rw [hU]
          exact insert_subset_iff.mpr ⟨mem_insert_self _ _,
            insert_subset_iff.mpr ⟨mem_insert_of_mem heW,
              (hRS.trans hSW).trans (subset_insert _ _)⟩⟩, by
          change (insert t (insert e R)).card = 4
          rw [card_insert_of_notMem (by simp [hte, htR]), card_insert_of_notMem heR, h2]⟩
        have hAneX : A ≠ X := by
          by_cases htX : t ∈ X
          · intro hAX; exact he_avoid htX (hAX ▸ mem_insert_of_mem (mem_insert_self _ _))
          · intro hAX; exact htX (hAX ▸ mem_insert_self _ _)
        refine ⟨insert x A, hlift A hAU hAneX, ?_⟩
        ext i; simp only [mem_inter, mem_insert, A]
        constructor
        · rintro ⟨hiS, rfl | rfl | rfl | hiR⟩
          · exact ((hdisj_xyS i hiS).1 rfl).elim
          · exact ((hdisj_xyS i hiS).2.2 rfl).elim
          · exact (heS hiS).elim
          · exact hiR
        · intro hiR; exact ⟨hRS hiR, Or.inr (Or.inr (Or.inr hiR))⟩
      · let A1 := insert t R
        let A2 := insert e R
        have htR : t ∉ R := fun h => (hdisj_xyS t (hRS h)).2.2 rfl
        have heR : e ∉ R := fun h => heS (hRS h)
        have hte : t ≠ e := fun h => htW (h ▸ heW)
        have hA1U : A1 ∈ U.powersetCard 4 := mem_powersetCard.mpr ⟨by
          rw [hU]; exact insert_subset_iff.mpr ⟨mem_insert_self _ _,
            (hRS.trans hSW).trans (subset_insert _ _)⟩,
          by rw [card_insert_of_notMem htR, h3]⟩
        have hA2U : A2 ∈ U.powersetCard 4 := mem_powersetCard.mpr ⟨by
          rw [hU]; exact insert_subset_iff.mpr ⟨mem_insert_of_mem heW,
            (hRS.trans hSW).trans (subset_insert _ _)⟩,
          by rw [card_insert_of_notMem heR, h3]⟩
        have hne12 : A1 ≠ A2 := fun h => by
          dsimp only [A1, A2] at h
          have hm : t ∈ insert e R := by rw [← h]; exact mem_insert_self _ _
          exact (mem_insert.mp hm).elim hte htR
        by_cases h1X : A1 = X
        · refine ⟨insert x A2, hlift A2 hA2U (fun h2X => hne12 (h1X.trans h2X.symm)), ?_⟩
          ext i; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hiS, rfl | hiA2⟩
            · exact ((hdisj_xyS i hiS).1 rfl).elim
            · rcases mem_insert.mp hiA2 with rfl | hiR
              · exact (heS hiS).elim
              · exact hiR
          · intro hiR; exact ⟨hRS hiR, Or.inr (mem_insert_of_mem hiR)⟩
        · refine ⟨insert x A1, hlift A1 hA1U h1X, ?_⟩
          ext i; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hiS, rfl | hiA1⟩
            · exact ((hdisj_xyS i hiS).1 rfl).elim
            · rcases mem_insert.mp hiA1 with rfl | hiR
              · exact ((hdisj_xyS i hiS).2.2 rfl).elim
              · exact hiR
          · intro hiR; exact ⟨hRS hiR, Or.inr (mem_insert_of_mem hiR)⟩
      · have hRS' : R = S := eq_of_subset_of_card_le hRS (by omega)
        rw [hRS']
        have hSU : S ∈ U.powersetCard 4 := mem_powersetCard.mpr ⟨by
          rw [hU]; exact hSW.trans (subset_insert _ _), hSc⟩
        refine ⟨insert x S, hlift S hSU hSneX, ?_⟩
        ext i; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hiS, _⟩; exact hiS
        · intro hiS; exact ⟨hiS, Or.inr hiS⟩
    have := hsh.card_le_vcDim.trans hv
    omega
  exact hsubX (em (t ∈ X))

/-- Each pair `{x, y} ⊂ T` (with third point `t`) in the 5-petal 9-point configuration
has double section `D = U.powersetCard 3` with `U = insert t (W.erase w)` for a unique `w ∈ W`,
and `K = twins x y (shadow 3 F) = U.powersetCard 2 ∪ {{t, w}}`. -/
private theorem petal_pair_structure {T W : Finset α} {x y t z : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 3 F)
    (hbad : (shadow 3 F).card ≤ F.card)
    (_hQ9 : (usedPoints F).card = 9)
    (hW5 : W.card = 5) (hT_eq : T = {x, y, t})
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (hxQ : x ∈ usedPoints F) (hyQ : y ∈ usedPoints F) (htQ : t ∈ usedPoints F)
    (hzQ : z ∈ usedPoints F) (hzT : z ∉ T)
    (hW_eq : W = usedPoints F \ insert z T)
    (hg : gaps 3 F {x, y} = {z})
    (hg_xt : gaps 3 F {x, t} = {z})
    (hpet : ∀ i ∈ W, insert i T ∈ F) :
    ∃ w ∈ W,
      twins x y F = (insert t (W.erase w)).powersetCard 3 ∧
      twins x y (shadow 3 F) = (insert t (W.erase w)).powersetCard 2 ∪ {{t, w}} := by
  have htW : t ∉ W := fun h => (mem_sdiff.mp (hW_eq ▸ h)).2 (mem_insert_of_mem (by simp [hT_eq]))
  have hxW : x ∉ W := fun h => (mem_sdiff.mp (hW_eq ▸ h)).2 (mem_insert_of_mem (by simp [hT_eq]))
  have hyW : y ∉ W := fun h => (mem_sdiff.mp (hW_eq ▸ h)).2 (mem_insert_of_mem (by simp [hT_eq]))
  have hzW : z ∉ W := fun h => (mem_sdiff.mp (hW_eq ▸ h)).2 (mem_insert_self _ _)
  have hzx : z ≠ x := fun h => hzT (h ▸ by simp [hT_eq])
  have hzy : z ≠ y := fun h => hzT (h ▸ by simp [hT_eq])
  have hzt : z ≠ t := fun h => hzT (h ▸ by simp [hT_eq])
  have hmiss : missingLink F x y = {z} := missing_eq_of_gaps hxQ hyQ hxy hzQ hzx hzy hg
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  have htw_mem (i : α) (hiW : i ∈ W) : ({t, i} : Finset α) ∈ K := by
    have hti : t ≠ i := fun h => htW (h ▸ hiW)
    have hxi : x ≠ i := fun h => hxW (h ▸ hiW)
    have hyi : y ≠ i := fun h => hyW (h ▸ hiW)
    have hA : insert i T ∈ F := hpet i hiW
    rw [swap_pair_iff hxy hxt.symm hyt.symm hxi.symm hyi.symm hti]
    exact ⟨fun hh => hh ⟨insert i T, hA, by simp [hT_eq], by simp [hT_eq], mem_insert_self _ _⟩,
      fun hh => hh ⟨insert i T, hA, by simp [hT_eq], by simp [hT_eq], mem_insert_self _ _⟩⟩
  have hK5 : 5 ≤ K.card := by
    have hsub : W.image (fun i => ({t, i} : Finset α)) ⊆ K := by
      intro E hE; obtain ⟨i, hiW, rfl⟩ := mem_image.mp hE; exact htw_mem i hiW
    have hinj : Set.InjOn (fun i => ({t, i} : Finset α)) W := by
      intro i hi j hj hij
      change ({t, i} : Finset α) = {t, j} at hij
      have hm : i ∈ ({t, j} : Finset α) := hij ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun h => htW (h ▸ hi))
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, hW5] at hc; exact hc
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hmiss
  have hDne : D.Nonempty := by
    by_contra! hDe
    have hs : (cut x y F).card ≤ (cut x y (shadow 3 F)).card + (allowance 3 F x y).card :=
      cut_allowance (by decide : 2 ≤ 3) hac hv hl x y
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
    rw [hDe, card_empty] at h1
    have hallow' := hallow
    omega
  have hs := strict_allowance (by decide : 3 ≤ 3) hac hv hl hDne
  have hKgap : K.card ≤ D.card + 1 := by
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
    omega
  have hDgap : (shadow 2 D).card ≤ D.card + 1 :=
    (card_le_card (shadow_twins hac x y)).trans hKgap
  have hDac : IsAC D := twins_ac hac x y
  have hDvc : D.vcDim ≤ 2 := double_vc (project_vc hv x) y
  have hDl : Large 2 D := twins_rank (k := 2) hac hl x y
  let U := usedPoints D
  have hU_sub_all : U ⊆ insert z (insert t W) := by
    intro i hi
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨_, _, hxA, _⟩ := twins_lift hac hA
    have hiQ : i ∈ usedPoints F := in_used hxA (mem_insert_of_mem hiA)
    have hix : i ≠ x := fun h => (twins_lift hac hA).1 (h ▸ hiA)
    have hiy : i ≠ y := fun h => (twins_lift hac hA).2.1 (h ▸ hiA)
    by_cases hiz : i = z
    · exact hiz ▸ mem_insert_self _ _
    by_cases hit : i = t
    · exact mem_insert_of_mem (hit ▸ mem_insert_self _ _)
    · apply mem_insert_of_mem; apply mem_insert_of_mem
      rw [hW_eq]
      exact mem_sdiff.mpr ⟨hiQ, by simp [hT_eq, hiz, hix, hiy, hit]⟩
  have hU_le7 : U.card ≤ 7 := (card_le_card hU_sub_all).trans (by
    have h1 := card_insert_le z (insert t W)
    have h2 : (insert t W).card = 6 := by rw [card_insert_of_notMem htW, hW5]
    omega)
  have hmiss_xt : missingLink F x t = {z} := missing_eq_of_gaps hxQ htQ hxt hzQ hzx hzt hg_xt
  have hno_tz : ¬ (t ∈ U ∧ z ∈ U) := fun ⟨htU, hzU⟩ => by
    have hcomp7 : Complete D U := seven_complete hDac hDvc hDl hDgap hU_le7
    obtain ⟨_, A, hA, htA, hzA⟩ := mem_nbr.mp (hcomp7 t htU z hzU hzt)
    obtain ⟨_, _, hxA, _⟩ := twins_lift hac hA
    have hhole_xt := (in_missing.mp (hmiss_xt ▸ mem_singleton_self z)).2.2.2
    exact hhole_xt ⟨insert x A, hxA, mem_insert_self _ _, mem_insert_of_mem htA,
      mem_insert_of_mem hzA⟩
  have htU : t ∈ U := by
    by_contra hntU
    have hdisj : Disjoint (shadow 2 D) (W.image (fun i => ({t, i} : Finset α))) :=
      disjoint_left.mpr fun E hE1 hE2 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hE2
        obtain ⟨_, A, hA, hEA⟩ := mem_shadow.mp hE1
        exact hntU (in_used hA (hEA (mem_insert_self _ _)))
    have hsubK : shadow 2 D ∪ W.image (fun i => ({t, i} : Finset α)) ⊆ K :=
      union_subset (shadow_twins hac x y) (fun E hE => by
        obtain ⟨i, hiW, rfl⟩ := mem_image.mp hE; exact htw_mem i hiW)
    have hinj : Set.InjOn (fun i => ({t, i} : Finset α)) W := by
      intro i hi j _ hij
      change ({t, i} : Finset α) = {t, j} at hij
      have hm : i ∈ ({t, j} : Finset α) := hij ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun h => htW (h ▸ hi))
    have hcard := card_le_card hsubK
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hW5] at hcard
    have hDle := (dimension_two_shadow hDne hDac hDvc hDl).1
    omega
  have hz_not_U : z ∉ U := fun hzU => hno_tz ⟨htU, hzU⟩
  have hU_sub : U ⊆ insert t W := fun i hi =>
    (mem_insert.mp (hU_sub_all hi)).resolve_left (fun h => hz_not_U (h ▸ hi))
  have hU_le6 : U.card ≤ 6 := (card_le_card hU_sub).trans
    (by rw [card_insert_of_notMem htW, hW5])
  have hU_ge5 : 5 ≤ U.card := by
    by_contra! hlt
    exact hDgap.not_gt (four_gap hDac hDl hDne (show (usedPoints D).card ≤ 4 by
      change U.card ≤ 4; omega))
  -- Exclude |U| = 6 via six_gap_one_classify + kill_size_six_twin.
  have hU5 : U.card = 5 := by
    by_contra hne5
    have hU6 : U.card = 6 := by omega
    have hUeq : U = insert t W := eq_of_subset_of_card_le hU_sub
      (by rw [card_insert_of_notMem htW, hW5, hU6])
    have hxU : x ∉ U := fun h => by
      rw [hUeq, mem_insert] at h; exact h.elim hxt hxW
    have hyU : y ∉ U := fun h => by
      rw [hUeq, mem_insert] at h; exact h.elim hyt hyW
    have hcls := six_gap_one_classify hDne hDac hDvc hDl hDgap hU_le6
    rcases hcls with ⟨r, Q', hr, hQ', hDeq⟩ | ⟨r, X, hr, hUr, hXU, hDeq⟩
    · have hQ'U : Q' = U := by
        ext i; constructor
        · intro hiQ'
          obtain ⟨A, hAi, hAQ', hAc⟩ := exists_subsuperset_card_eq (n := r)
            (singleton_subset_iff.mpr hiQ') (by rw [card_singleton]; omega) (by rw [hQ']; omega)
          exact in_used (hDeq.symm ▸ mem_powersetCard.mpr ⟨hAQ', hAc⟩) (hAi (mem_singleton_self i))
        · intro hiU
          obtain ⟨A, hA, hiA⟩ := mem_used.mp hiU
          exact (mem_powersetCard.mp (hDeq ▸ hA)).1 hiA
      have hr4 : r = 4 := by rw [hQ'U, hU6] at hQ'; omega
      subst hr4; rw [hQ'U] at hDeq
      obtain ⟨X, hXU⟩ := card_pos.mp (show 0 < (U.powersetCard 4).card by
        rw [card_powersetCard, hU6]; decide)
      exact kill_size_six_twin hac hv hW5 htW hUeq hxU hyU hxy hT_eq hpet
        (sdiff_subset.trans hDeq.symm.subset) hXU
    · have hr4 : r = 4 := by rw [hU6] at hUr; omega
      subst hr4
      exact kill_size_six_twin hac hv hW5 htW hUeq hxU hyU hxy hT_eq hpet
        hDeq.symm.subset hXU
  -- Now |U| = 5! Show U = insert t (W.erase w) for some w ∈ W, D = U.powersetCard 3,
  -- and K = U.powersetCard 2 ∪ {{t, w}}.
  have hdiff1 : ((insert t W) \ U).card = 1 := by
    rw [card_sdiff_of_subset hU_sub, card_insert_of_notMem htW, hW5, hU5]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hdiff1
  have hw_mem : w ∈ insert t W \ U := hw_eq ▸ mem_singleton_self w
  have hUeq : U = (insert t W).erase w := by
    ext i; simp only [mem_erase]
    constructor
    · intro hiU
      exact ⟨fun e => (mem_sdiff.mp hw_mem).2 (e ▸ hiU), hU_sub hiU⟩
    · rintro ⟨hne, hi⟩
      by_contra hniU
      exact hne (mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hi, hniU⟩))
  have hsh2D : shadow 2 D = U.powersetCard 2 := by
    have hcomp := six_complete hDac hDvc hDl hDgap hU_le6
    ext E; rw [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hEc, A, hA, hEA⟩; exact ⟨hEA.trans (in_used hA), hEc⟩
    · rintro ⟨hEU, hEc⟩
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hEc
      have hpU : p ∈ U := hEU (mem_insert_self _ _)
      have hqU : q ∈ U := hEU (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨_, A, hA, hpA, hqA⟩ := mem_nbr.mp (hcomp p hpU q hqU hpq.symm)
      exact ⟨card_pair hpq, A, hA, insert_subset_iff.mpr ⟨hpA, singleton_subset_iff.mpr hqA⟩⟩
  have hsh2_card : (shadow 2 D).card = 10 := by
    rw [hsh2D, card_powersetCard, hU5]; decide
  have hD_ge9 : 9 ≤ D.card := by omega
  have hD_le10 : D.card ≤ 10 := by
    have := (card_le_card (shadow_twins hac x y)).trans hKgap
    exact (dimension_two_shadow hDne hDac hDvc hDl).1.trans (by omega)
  -- w must belong to W (if w = t, all 5 pairs {t, i} avoid U.powersetCard 2, giving |K| ≥ 15 > 11).
  have hwW : w ∈ W := by
    by_contra hwnW
    have hwt : w = t := (mem_insert.mp (mem_sdiff.mp hw_mem).1).resolve_right hwnW
    subst w
    have hdisjK : Disjoint (shadow 2 D) (W.image (fun i => ({t, i} : Finset α))) :=
      disjoint_left.mpr fun E hE1 hE2 => by
        obtain ⟨i, hiW, rfl⟩ := mem_image.mp hE2
        have htU : t ∈ U := (mem_powersetCard.mp (hsh2D ▸ hE1)).1 (mem_insert_self _ _)
        exact (mem_sdiff.mp hw_mem).2 htU
    have hsubK : shadow 2 D ∪ W.image (fun i => ({t, i} : Finset α)) ⊆ K :=
      union_subset (shadow_twins hac x y) (fun E hE => by
        obtain ⟨i, hiW, rfl⟩ := mem_image.mp hE; exact htw_mem i hiW)
    have hinj : Set.InjOn (fun i => ({t, i} : Finset α)) W := by
      intro i hi j _ hij
      change ({t, i} : Finset α) = {t, j} at hij
      have hm : i ∈ ({t, j} : Finset α) := hij ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left fun h => htW (h ▸ hi))
    have h15 := card_le_card hsubK
    rw [card_union_of_disjoint hdisjK, hsh2_card, card_image_of_injOn hinj, hW5] at h15
    omega
  have hwt : w ≠ t := fun h => htW (h ▸ hwW)
  have hUeq' : U = insert t (W.erase w) := by
    rw [hUeq]; ext i; simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨hiw, rfl | hiW⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hiw, hiW⟩
    · rintro (rfl | ⟨hiw, hiW⟩)
      · exact ⟨hwt.symm, Or.inl rfl⟩
      · exact ⟨hiw, Or.inr hiW⟩
  have htw_notin : ({t, w} : Finset α) ∉ shadow 2 D := fun h => by
    have hwU : w ∈ U := (mem_powersetCard.mp (hsh2D ▸ h)).1 (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_sdiff.mp hw_mem).2 hwU
  have hKsub : insert ({t, w} : Finset α) (shadow 2 D) ⊆ K :=
    insert_subset_iff.mpr ⟨htw_mem w hwW, shadow_twins hac x y⟩
  have hKge11 : 11 ≤ K.card := by
    have := card_le_card hKsub
    rw [card_insert_of_notMem htw_notin, hsh2_card] at this; exact this
  have hD10 : D.card = 10 := by omega
  have hK11 : K.card = 11 := by omega
  have hKeq : K = U.powersetCard 2 ∪ {{t, w}} := by
    have he := eq_of_subset_of_card_le hKsub (by rw [card_insert_of_notMem htw_notin, hsh2_card, hK11])
    rw [← he, hsh2D, insert_eq, union_comm]
  have hDeq : D = U.powersetCard 3 := by
    have hcls := six_gap_one_classify hDne hDac hDvc hDl hDgap hU_le6
    rcases hcls with ⟨r, Q', hr, hQ', hD'⟩ | ⟨r, X, _, hUeq_r, hXmem, hD'⟩
    · have hQ'U : Q' = U := by
        ext i; constructor
        · intro hiQ'
          obtain ⟨A, hAi, hAQ', hAc⟩ := exists_subsuperset_card_eq (n := r)
            (singleton_subset_iff.mpr hiQ') (by rw [card_singleton]; omega) (by rw [hQ']; omega)
          exact in_used (hD'.symm ▸ mem_powersetCard.mpr ⟨hAQ', hAc⟩) (hAi (mem_singleton_self i))
        · intro hiU
          obtain ⟨A, hA, hiA⟩ := mem_used.mp hiU
          exact (mem_powersetCard.mp (hD' ▸ hA)).1 hiA
      have hr3 : r = 3 := by rw [hQ'U, hU5] at hQ'; omega
      subst hr3; rwa [hQ'U] at hD'
    · exfalso
      have hc := congrArg card hD'
      rw [hD10, card_sdiff_of_subset (singleton_subset_iff.mpr hXmem),
        card_powersetCard, hU5, card_singleton] at hc
      have : r = 3 := by change U.card = r + 2 at hUeq_r; omega
      subst this; norm_num [Nat.choose] at hc
  exact ⟨w, hwW, hUeq' ▸ hDeq, hUeq' ▸ hKeq⟩

set_option maxHeartbeats 400000 in
/-- In the 9-point 5-petal configuration, no dimension-three failure exists. -/
theorem nine_no_failure (h : Failure3 F) (hq : (usedPoints F).card ≤ 9) : False := by
  obtain ⟨hQ9, T, hTsh, z, hzQ, hzT, hgaps, hpet'⟩ := five_petals h hq
  have hTc : T.card = 3 := (mem_shadow.mp hTsh).1
  have hTQ : T ⊆ usedPoints F := by
    obtain ⟨_, A, hA, hTA⟩ := mem_shadow.mp hTsh; exact hTA.trans (in_used hA)
  obtain ⟨a, b, c, hab, hac', hbc, hTeq⟩ := card_eq_three.mp hTc
  let W := usedPoints F \ insert z T
  have hW5 : W.card = 5 := by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hzQ, hTQ⟩),
      card_insert_of_notMem hzT, hQ9, hTc]
  have hpet (i : α) (hiW : i ∈ W) : insert i T ∈ F := by
    obtain ⟨hiQ, hni⟩ := mem_sdiff.mp hiW
    exact hpet' i hiQ (fun hiT => hni (mem_insert_of_mem hiT))
      (fun hiz => hni (hiz ▸ mem_insert_self _ _))
  have haQ : a ∈ usedPoints F := hTQ (by simp [hTeq])
  have hbQ : b ∈ usedPoints F := hTQ (by simp [hTeq])
  have hcQ : c ∈ usedPoints F := hTQ (by simp [hTeq])
  have hza : z ≠ a := fun e => hzT (e ▸ by simp [hTeq])
  have hzb : z ≠ b := fun e => hzT (e ▸ by simp [hTeq])
  have hzc : z ≠ c := fun e => hzT (e ▸ by simp [hTeq])
  have hTab : T = {a, b, c} := hTeq
  have hTac : T = {a, c, b} := by rw [hTeq]; ext i; simp; tauto
  have hTbc : T = {b, c, a} := by rw [hTeq]; ext i; simp; tauto
  obtain ⟨wab, hwab, hDab, hKab⟩ := petal_pair_structure h.ac h.vc h.large h.bad hQ9 hW5 hTab
    hab hac' hbc haQ hbQ hcQ hzQ hzT rfl
    (hgaps {a, b} (by simp [hTeq]) (card_pair hab))
    (hgaps {a, c} (by simp [hTeq]) (card_pair hac')) hpet
  obtain ⟨wac, hwac, hDac, hKac⟩ := petal_pair_structure h.ac h.vc h.large h.bad hQ9 hW5 hTac
    hac' hab hbc.symm haQ hcQ hbQ hzQ hzT rfl
    (hgaps {a, c} (by simp [hTeq]) (card_pair hac'))
    (hgaps {a, b} (by simp [hTeq]) (card_pair hab)) hpet
  obtain ⟨wbc, hwbc, hDbc, hKbc⟩ := petal_pair_structure h.ac h.vc h.large h.bad hQ9 hW5 hTbc
    hbc hab.symm hac'.symm hbQ hcQ haQ hzQ hzT rfl
    (hgaps {b, c} (by simp [hTeq]) (card_pair hbc))
    (hgaps {b, a} (by intro i hi; simp [hTeq] at hi ⊢; tauto) (card_pair hab.symm)) hpet
  -- Show wab = wac = wbc.
  have hW_disjT : ∀ i ∈ W, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ z := fun i hiW => by
    have hni := (mem_sdiff.mp hiW).2
    exact ⟨fun e => hni (mem_insert_of_mem (by simp [hTeq, e])),
      fun e => hni (mem_insert_of_mem (by simp [hTeq, e])),
      fun e => hni (mem_insert_of_mem (by simp [hTeq, e])),
      fun e => hni (e ▸ mem_insert_self _ _)⟩
  have hmem_D_to_K {x y t u1 u2 : α} {w0 : α} (hxy : x ≠ y) (hT0 : T = {x, y, t})
      (hD0 : twins x y F = (insert t (W.erase w0)).powersetCard 3)
      (hp1 : u1 ∈ W.erase w0) (hp2 : u2 ∈ W.erase w0) (hne : u1 ≠ u2) :
      ({u1, u2} : Finset α) ∈ twins x t (shadow 3 F) := by
    have hS : ({t, u1, u2} : Finset α) ∈ twins x y F := by
      rw [hD0, mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hp1
        · exact mem_insert_of_mem hp2
      · have ht1 : t ≠ u1 := fun e =>
          (mem_sdiff.mp (mem_of_mem_erase hp1)).2 (mem_insert_of_mem (by simp [hT0, e]))
        have ht2 : t ≠ u2 := fun e =>
          (mem_sdiff.mp (mem_of_mem_erase hp2)).2 (mem_insert_of_mem (by simp [hT0, e]))
        rw [card_insert_of_notMem (by simp [ht1, ht2]), card_pair hne]
    have hxA : insert x ({t, u1, u2} : Finset α) ∈ F := (twins_lift h.ac hS).2.2.1
    have hxt : x ≠ t := by
      have hcard3 : ({x, y, t} : Finset α).card = 3 := hT0 ▸ hTc
      intro e; subst e
      have hle : ({x, y, x} : Finset α).card ≤ 2 := by
        have heq : ({x, y, x} : Finset α) = {x, y} := by ext j; simp; tauto
        rw [heq]; exact card_le_two
      omega
    have h1 := hW_disjT u1 (mem_of_mem_erase hp1)
    have h2 := hW_disjT u2 (mem_of_mem_erase hp2)
    have hxT : x ∈ T := by simp [hT0]
    have htT : t ∈ T := by simp [hT0]
    have hnot_in (q : α) (hq : q ∈ W) (r : α) (hr : r ∈ T) : q ≠ r := fun e =>
      (mem_sdiff.mp hq).2 (mem_insert_of_mem (e ▸ hr))
    rw [swap_pair_iff hxt (hnot_in u1 (mem_of_mem_erase hp1) x hxT)
      (hnot_in u1 (mem_of_mem_erase hp1) t htT)
      (hnot_in u2 (mem_of_mem_erase hp2) x hxT)
      (hnot_in u2 (mem_of_mem_erase hp2) t htT) hne]
    exact ⟨fun hh => hh ⟨insert x {t, u1, u2}, hxA, by simp, by simp, by simp⟩,
      fun hh => hh ⟨insert x {t, u1, u2}, hxA, by simp, by simp, by simp⟩⟩
  have heq_w {x y t w1 w2 : α} (hxy : x ≠ y) (hxt : x ≠ t) (hT0 : T = {x, y, t})
      (hw1 : w1 ∈ W) (hw2 : w2 ∈ W)
      (hD1 : twins x y F = (insert t (W.erase w1)).powersetCard 3)
      (hK2 : twins x t (shadow 3 F) = (insert y (W.erase w2)).powersetCard 2 ∪ {{y, w2}}) :
      w1 = w2 := by
    by_contra hne
    have hp : ∃ p ∈ (W.erase w1).erase w2, True := by
      have hc1 : (W.erase w1).card = 4 := by rw [card_erase_of_mem hw1, hW5]
      have hc2 : ((W.erase w1).erase w2).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hw2⟩), hc1]
      obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < ((W.erase w1).erase w2).card)
      exact ⟨p, hp, trivial⟩
    obtain ⟨p, hp, _⟩ := hp
    obtain ⟨hpw2, hpw1⟩ := mem_erase.mp hp
    have hmemK := hmem_D_to_K hxy hT0 hD1 hpw1 (mem_erase.mpr ⟨Ne.symm hne, hw2⟩) hpw2
    rw [hK2, mem_union, mem_powersetCard, mem_singleton] at hmemK
    rcases hmemK with ⟨hsub, _⟩ | heq
    · have hw2_in : w2 ∈ insert y (W.erase w2) := hsub (mem_insert_of_mem (mem_singleton_self _))
      rcases mem_insert.mp hw2_in with rfl | hbad
      · exact (mem_sdiff.mp hw2).2 (mem_insert_of_mem (by simp [hT0]))
      · exact (mem_erase.mp hbad).1 rfl
    · have hpw2' : p ∈ ({y, w2} : Finset α) := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp hpw2' with rfl | hpw2''
      · exact (mem_sdiff.mp (mem_of_mem_erase hpw1)).2 (mem_insert_of_mem (by simp [hT0]))
      · exact hpw2 (mem_singleton.mp hpw2'')
  have hw12 : wab = wac := heq_w hab hac' hTab hwab hwac hDab hKac
  have htwins_comm (G : Finset (Finset α)) (hG : IsAC G) (p q : α) :
      twins p q G = twins q p G := by
    ext S; rw [twins_iff hG, twins_iff hG]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, h5.symm⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, h5.symm⟩⟩
  have hw_bc_eq : wab = wbc := heq_w hab.symm hbc (by rw [hTeq]; ext i; simp; tauto) hwab hwbc
    (by rw [htwins_comm F h.ac]; exact hDab) hKbc
  subst hw12; subst hw_bc_eq
  -- Set w := wab, W4 := W.erase w, Q := T ∪ W4.
  let w := wab
  let W4 := W.erase w
  let Q := T ∪ W4
  have hW4c : W4.card = 4 := by rw [card_erase_of_mem hwab, hW5]
  have hdisjTW4 : Disjoint T W4 := disjoint_left.mpr fun i hiT hiW4 =>
    (mem_sdiff.mp (mem_of_mem_erase hiW4)).2 (mem_insert_of_mem hiT)
  have hQ7 : Q.card = 7 := by rw [card_union_of_disjoint hdisjTW4, hTc, hW4c]
  have hwQ : w ∉ Q := fun h => by
    rcases mem_union.mp h with hwT | hwW4
    · exact (mem_sdiff.mp hwab).2 (mem_insert_of_mem hwT)
    · exact (mem_erase.mp hwW4).1 rfl
  have hzQ' : z ∉ Q := fun h => by
    rcases mem_union.mp h with hzT' | hzW4
    · exact hzT hzT'
    · exact (mem_sdiff.mp (mem_of_mem_erase hzW4)).2 (mem_insert_self _ _)
  have hzw : z ≠ w := fun e => (mem_sdiff.mp hwab).2 (e ▸ mem_insert_self _ _)
  have hused_eq : usedPoints F = insert z (insert w Q) := by
    have hsub : insert z (insert w Q) ⊆ usedPoints F := by
      refine insert_subset_iff.mpr ⟨hzQ, insert_subset_iff.mpr ⟨(mem_sdiff.mp hwab).1,
        union_subset hTQ ((erase_subset _ _).trans sdiff_subset)⟩⟩
    exact (eq_of_subset_of_card_le hsub (by
      rw [card_insert_of_notMem (by simp [hzw, hzQ']), card_insert_of_notMem hwQ, hQ7, hQ9])).symm
  -- All 34 four-sets of Q \ {W4} belong to F!
  have hbase_sub : Q.powersetCard 4 \ {W4} ⊆ F := by
    intro A hA
    obtain ⟨hApow, hAneW4⟩ := mem_sdiff.mp hA
    obtain ⟨hAQ, hAc⟩ := mem_powersetCard.mp hApow
    have hAT_le : (A ∩ T).card ≤ 3 := hTc ▸ card_le_card inter_subset_right
    have hAW_le : (A ∩ W4).card ≤ 4 := hW4c ▸ card_le_card inter_subset_right
    have hA_sum : (A ∩ T).card + (A ∩ W4).card = 4 := by
      have hu : (A ∩ T) ∪ (A ∩ W4) = A := by rw [← inter_union_distrib_left, inter_eq_left.mpr hAQ]
      have hd : Disjoint (A ∩ T) (A ∩ W4) := hdisjTW4.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hd, hu, hAc]
    have hAT_pos : 1 ≤ (A ∩ T).card := by
      by_contra! h0
      have hAe : A ∩ T = ∅ := card_eq_zero.mp (by omega)
      have hAW4 : A ⊆ W4 := fun i hi => (mem_union.mp (hAQ hi)).resolve_left fun hiT => by
        have : i ∈ A ∩ T := mem_inter.mpr ⟨hi, hiT⟩; simp [hAe] at this
      exact hAneW4 (mem_singleton.mpr (eq_of_subset_of_card_le hAW4 (by rw [hW4c, hAc])))
    have hcases : (A ∩ T).card = 3 ∨ (A ∩ T).card = 2 ∨ (A ∩ T).card = 1 := by omega
    rcases hcases with h3 | h2 | h1
    · have hTA : T ⊆ A := (eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := T))
        (by rw [h3, hTc])) ▸ inter_subset_left
      have hAW1 : (A ∩ W4).card = 1 := by omega
      obtain ⟨i, hi⟩ := card_eq_one.mp hAW1
      have hiAW : i ∈ A ∩ W4 := hi ▸ mem_singleton_self i
      have hiT_not : i ∉ T := fun h => disjoint_left.mp hdisjTW4 h (mem_inter.mp hiAW).2
      have hAeq : A = insert i T := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨(mem_inter.mp hiAW).1, hTA⟩)
        (by rw [card_insert_of_notMem hiT_not, hTc]; exact hAc.le)).symm
      exact hAeq ▸ hpet i (mem_of_mem_erase (mem_inter.mp hiAW).2)
    · have hAW2 : (A ∩ W4).card = 2 := by omega
      have hAT_eq : A ∩ T = {a, b} ∨ A ∩ T = {a, c} ∨ A ∩ T = {b, c} := by
        obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp h2
        have hAT_sub : A ∩ T ⊆ {a, b, c} := fun i hi => by
          rw [← hTeq]; exact (mem_inter.mp hi).2
        have hpT : p ∈ ({a, b, c} : Finset α) := hAT_sub (by
          have : p ∈ ({p, q} : Finset α) := mem_insert_self p {q}
          rwa [← he] at this)
        have hqT : q ∈ ({a, b, c} : Finset α) := hAT_sub (by
          have : q ∈ ({p, q} : Finset α) := mem_insert_of_mem (mem_singleton_self q)
          rwa [← he] at this)
        have he' : ∀ {u v : α}, p = u → q = v → A ∩ T = {u, v} := fun h1 h2 => by rw [he, h1, h2]
        have he'' : ∀ {u v : α}, p = v → q = u → A ∩ T = {u, v} := fun h1 h2 => by
          rw [he, h1, h2, Finset.pair_comm]
        simp only [mem_insert, mem_singleton] at hpT hqT
        rcases hpT with h1 | h1 | h1 <;> rcases hqT with h2 | h2 | h2
        · exact (hpq (h1.trans h2.symm)).elim
        · exact Or.inl (he' h1 h2)
        · exact Or.inr (Or.inl (he' h1 h2))
        · exact Or.inl (he'' h1 h2)
        · exact (hpq (h1.trans h2.symm)).elim
        · exact Or.inr (Or.inr (he' h1 h2))
        · exact Or.inr (Or.inl (he'' h1 h2))
        · exact Or.inr (Or.inr (he'' h1 h2))
        · exact (hpq (h1.trans h2.symm)).elim
      have lift_two {x y t : α} (hT0 : T = {x, y, t})
          (hD0 : twins x t F = (insert y W4).powersetCard 3)
          (hAT0 : A ∩ T = {x, y}) : A ∈ F := by
        have hS : insert y (A ∩ W4) ∈ twins x t F := by
          rw [hD0, mem_powersetCard]
          have hynot : y ∉ A ∩ W4 := fun h => disjoint_left.mp hdisjTW4
            (by simp [hT0]) (mem_inter.mp h).2
          exact ⟨insert_subset_iff.mpr ⟨mem_insert_self _ _,
            inter_subset_right.trans (subset_insert _ _)⟩,
            by rw [card_insert_of_notMem hynot, hAW2]⟩
        have hxF := (twins_lift h.ac hS).2.2.1
        have hAeq : A = insert x (insert y (A ∩ W4)) := by
          ext i; constructor
          · intro hiA
            rcases mem_union.mp (hAQ hiA) with hiT | hiW
            · have : i ∈ ({x, y} : Finset α) := hAT0 ▸ mem_inter.mpr ⟨hiA, hiT⟩
              rcases mem_insert.mp this with rfl | hi'
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp hi')))
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hiA, hiW⟩))
          · intro hi; simp only [mem_insert] at hi
            rcases hi with rfl | rfl | hiAW
            · exact (mem_inter.mp (hAT0 ▸ mem_insert_self _ _)).1
            · exact (mem_inter.mp (hAT0 ▸ mem_insert_of_mem (mem_singleton_self _))).1
            · exact (mem_inter.mp hiAW).1
        exact hAeq ▸ hxF
      rcases hAT_eq with he | he | he
      · exact lift_two hTab hDac he
      · exact lift_two hTac hDab he
      · exact lift_two (by rw [hTeq]; ext i; simp; tauto)
          (by rw [htwins_comm F h.ac]; exact hDab) he
    · obtain ⟨t, ht⟩ := card_eq_one.mp h1
      have htAT : t ∈ A ∩ T := ht ▸ mem_singleton_self t
      have htT : t ∈ T := (mem_inter.mp htAT).2
      have hAW3 : (A ∩ W4).card = 3 := by omega
      have lift_one {x y u : α} (hDx : twins x y F = (insert u W4).powersetCard 3)
          (hpos : t = x ∨ t = y) : A ∈ F := by
        have hS : A ∩ W4 ∈ twins x y F := by
          rw [hDx, mem_powersetCard]
          exact ⟨inter_subset_right.trans (subset_insert _ _), hAW3⟩
        have hAeq : A = insert t (A ∩ W4) := by
          ext i; constructor
          · intro hiA
            rcases mem_union.mp (hAQ hiA) with hiT | hiW
            · exact mem_insert.mpr (Or.inl (mem_singleton.mp (ht ▸ mem_inter.mpr ⟨hiA, hiT⟩)))
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hiA, hiW⟩)
          · intro hi; rcases mem_insert.mp hi with rfl | hiAW
            · exact (mem_inter.mp htAT).1
            · exact (mem_inter.mp hiAW).1
        rcases hpos with rfl | rfl
        · exact hAeq ▸ (twins_lift h.ac hS).2.2.1
        · exact hAeq ▸ (twins_lift h.ac hS).2.2.2
      simp only [hTeq, mem_insert, mem_singleton] at htT
      rcases htT with hta | htb | htc
      · subst hta; exact lift_one hDab (Or.inl rfl)
      · subst htb; exact lift_one hDbc (Or.inl rfl)
      · subst htc; exact lift_one hDac (Or.inr rfl)
  -- No member R ∈ F can contain W4 (else W4 is shattered by base + insert w T + R).
  have hno_W4 (R : Finset α) (hR : R ∈ F) : ¬ W4 ⊆ R := fun hW4R => by
    have hsh : F.Shatters W4 := by
      intro S hSW4
      by_cases hS0 : S = ∅
      · subst hS0
        exact ⟨insert w T, hpet w hwab, by
          ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false]
          rintro ⟨hiW4, rfl | hiT⟩
          · exact (mem_erase.mp hiW4).1 rfl
          · exact disjoint_left.mp hdisjTW4 hiT hiW4⟩
      · by_cases hS4 : S = W4
        · subst hS4; exact ⟨R, hR, inter_eq_left.mpr hW4R⟩
        · have hSc_pos : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
          have hSc_le : S.card ≤ 3 := by
            have := card_le_card hSW4; rw [hW4c] at this
            by_contra! hgt; exact hS4 (eq_of_subset_of_card_le hSW4 (by omega))
          have hneed : 4 - S.card ≤ T.card := by omega
          obtain ⟨P, hPT, hPc⟩ := exists_subset_card_eq hneed
          have hdisjSP : Disjoint S P := hdisjTW4.symm.mono hSW4 hPT
          have hmem : S ∪ P ∈ Q.powersetCard 4 \ {W4} :=
            mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hSW4.trans subset_union_right)
              (hPT.trans subset_union_left), by rw [card_union_of_disjoint hdisjSP, hPc]; omega⟩,
              fun heq => by
                have hPne : P.Nonempty := card_pos.mp (by omega)
                obtain ⟨p, hp⟩ := hPne
                exact disjoint_left.mp hdisjTW4 (hPT hp) (mem_singleton.mp heq ▸ mem_union_right _ hp)⟩
          refine ⟨S ∪ P, hbase_sub hmem, ?_⟩
          ext i; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hiW4, hiS | hiP⟩
            · exact hiS
            · exact (disjoint_left.mp hdisjTW4 (hPT hiP) hiW4).elim
          · intro hiS; exact ⟨hSW4 hiS, Or.inl hiS⟩
    have := hsh.card_le_vcDim.trans h.vc; omega
  -- Every member R ∈ F containing z or w satisfies |R ∩ Q| ≤ 3.
  have hRQ_le3 (R : Finset α) (hR : R ∈ F) (hout : z ∈ R ∨ w ∈ R) : (R ∩ Q).card ≤ 3 := by
    by_contra! hge
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hge
    have hAQ : A ⊆ Q := hA.trans inter_subset_right
    have hAR : A ⊆ R := hA.trans inter_subset_left
    by_cases hAW4 : A = W4
    · exact hno_W4 R hR (hAW4 ▸ hAR)
    · have hAF : A ∈ F := hbase_sub (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hAQ, hAc⟩,
        fun h => hAW4 (mem_singleton.mp h)⟩)
      have heq := h.ac A hAF R hR hAR
      rcases hout with hzR | hwR
      · exact hzQ' (hAQ (heq.symm ▸ hzR))
      · exact hwQ (hAQ (heq.symm ▸ hwR))
  -- Partition F into F_rest, {insert w T}, G8', and F_z.
  let Frest := F.filter fun R => z ∉ R ∧ w ∉ R
  let G8' := (F.filter fun R => z ∉ R ∧ w ∈ R).erase (insert w T)
  let Fz := F.filter fun R => z ∈ R
  have hFrest_eq : Frest = Q.powersetCard 4 \ {W4} := by
    ext R; constructor
    · intro hR
      obtain ⟨hRF, hnz, hnw⟩ := mem_filter.mp hR
      have hRQ : R ⊆ Q := fun i hi => by
        have := in_used hRF hi; rw [hused_eq] at this
        simp only [mem_insert] at this
        exact this.resolve_left (fun e => hnz (e ▸ hi)) |>.resolve_left (fun e => hnw (e ▸ hi))
      have hR4 : R.card = 4 := by
        by_contra hne4
        have hgt : 4 < R.card := by have := h.large R hRF; omega
        obtain ⟨A, hAR, hAc⟩ := exists_subset_card_eq (n := 4) (by omega : 4 ≤ R.card)
        have hcard2 : 2 ≤ (R.powersetCard 4).card := by
          rw [card_powersetCard]
          calc 2 ≤ (5 : ℕ).choose 4 := by decide
            _ ≤ R.card.choose 4 := Nat.choose_le_choose 4 (by omega)
        obtain ⟨A1, hA1, A2, hA2, hne⟩ := one_lt_card.mp (show 1 < (R.powersetCard 4).card by omega)
        have hpick : ∃ B ∈ R.powersetCard 4, B ≠ W4 :=
          if h1 : A1 = W4 then ⟨A2, hA2, fun h2 => hne (h1.trans h2.symm)⟩ else ⟨A1, hA1, h1⟩
        obtain ⟨B, hBR4, hBne⟩ := hpick
        obtain ⟨hBR, hBc⟩ := mem_powersetCard.mp hBR4
        have hBF : B ∈ F := hbase_sub (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hBR.trans hRQ, hBc⟩,
          fun h => hBne (mem_singleton.mp h)⟩)
        have heq := h.ac B hBF R hRF hBR
        rw [← heq, hBc] at hgt; omega
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hRQ, hR4⟩, fun h => hno_W4 R hRF (mem_singleton.mp h ▸ Subset.rfl)⟩
    · intro hR
      have hRQ := (mem_powersetCard.mp (mem_sdiff.mp hR).1).1
      exact mem_filter.mpr ⟨hbase_sub hR, fun h => hzQ' (hRQ h), fun h => hwQ (hRQ h)⟩
  have hFrest_card : Frest.card = 34 := by
    rw [hFrest_eq, card_sdiff_of_subset (singleton_subset_iff.mpr (mem_powersetCard.mpr
      ⟨subset_union_right, hW4c⟩)), card_powersetCard, hQ7, card_singleton]
    decide
  have hF_part : F.card = 35 + G8'.card + Fz.card := by
    have h1 := card_filter_add_card_filter_not (s := F) (fun R => z ∈ R)
    have hno_z : F.filter (fun R => z ∉ R) = Frest ∪ insert (insert w T) G8' := by
      ext R; simp only [mem_filter, mem_union, Frest, G8', mem_insert, mem_erase]
      constructor
      · rintro ⟨hRF, hnz⟩
        by_cases hwR : w ∈ R
        · right
          by_cases he : R = insert w T
          · exact Or.inl he
          · exact Or.inr ⟨he, hRF, hnz, hwR⟩
        · exact Or.inl ⟨hRF, hnz, hwR⟩
      · rintro (⟨hRF, hnz, _⟩ | rfl | ⟨_, hRF, hnz, _⟩)
        · exact ⟨hRF, hnz⟩
        · exact ⟨hpet w hwab, fun h => hzT ((mem_insert.mp h).resolve_left hzw)⟩
        · exact ⟨hRF, hnz⟩
    have hd1 : Disjoint Frest (insert (insert w T) G8') := disjoint_left.mpr fun R h1 h2 => by
      have hnw := (mem_filter.mp h1).2.2
      rcases mem_insert.mp h2 with rfl | h2'
      · exact hnw (mem_insert_self _ _)
      · exact hnw (mem_filter.mp (mem_of_mem_erase h2')).2.2
    have hnot_in : insert w T ∉ G8' := notMem_erase _ _
    rw [hno_z, card_union_of_disjoint hd1, card_insert_of_notMem hnot_in, hFrest_card] at h1
    change Fz.card + (34 + (G8'.card + 1)) = F.card at h1
    omega
  -- Shadow part 1: H_base := Q.powersetCard 3 ∪ {{a,b,w}, {a,c,w}, {b,c,w}}, card 38.
  let Htw : Finset (Finset α) := {{a, b, w}, {a, c, w}, {b, c, w}}
  let Hbase := Q.powersetCard 3 ∪ Htw
  have hHtw_sub : Htw ⊆ shadow 3 F := by
    intro E hE; simp only [Htw, mem_insert, mem_singleton] at hE
    have hmem_w : insert w T ∈ F := hpet w hwab
    have hwa := (hW_disjT w hwab).1
    have hwb := (hW_disjT w hwab).2.1
    have hwc := (hW_disjT w hwab).2.2.1
    rcases hE with rfl | rfl | rfl
    · exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem (by simp [hab, hwa.symm]), card_pair hwb.symm],
        insert w T, hmem_w, fun i hi => by
          rw [hTeq]; simp only [mem_insert, mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl⟩
    · exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem (by simp [hac', hwa.symm]), card_pair hwc.symm],
        insert w T, hmem_w, fun i hi => by
          rw [hTeq]; simp only [mem_insert, mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl⟩
    · exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem (by simp [hbc, hwb.symm]), card_pair hwc.symm],
        insert w T, hmem_w, fun i hi => by
          rw [hTeq]; simp only [mem_insert, mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl⟩
  have hQ3_sub : Q.powersetCard 3 ⊆ shadow 3 F := by
    intro E hE
    obtain ⟨hEQ, hEc⟩ := mem_powersetCard.mp hE
    have hQE4 : (Q \ E).card = 4 := by rw [card_sdiff_of_subset hEQ, hQ7, hEc]
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp (show 1 < (Q \ E).card by omega)
    have hpick : ∃ x ∈ Q \ E, insert x E ≠ W4 := by
      by_cases h1 : insert x1 E = W4
      · refine ⟨x2, hx2, fun h2 => hne ?_⟩
        have hm : x1 ∈ insert x2 E := by rw [h2, ← h1]; exact mem_insert_self _ _
        exact (mem_insert.mp hm).resolve_right (mem_sdiff.mp hx1).2
      · exact ⟨x1, hx1, h1⟩
    obtain ⟨x, hx, hneW4⟩ := hpick
    obtain ⟨hxQ, hxE⟩ := mem_sdiff.mp hx
    exact mem_shadow.mpr ⟨hEc, insert x E, hbase_sub (mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hxQ, hEQ⟩, by rw [card_insert_of_notMem hxE, hEc]⟩,
        fun h => hneW4 (mem_singleton.mp h)⟩), subset_insert _ _⟩
  have hHtw_card : Htw.card = 3 := by
    have h1 : ({a, b, w} : Finset α) ≠ {a, c, w} := fun h => by
      have hm : b ∈ ({a, c, w} : Finset α) := h ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp [hab.symm, hbc, (hW_disjT w hwab).2.1.symm] at hm
    have h2 : ({a, b, w} : Finset α) ≠ {b, c, w} := fun h => by
      have hm : a ∈ ({b, c, w} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, hac', (hW_disjT w hwab).1.symm] at hm
    have h3 : ({a, c, w} : Finset α) ≠ {b, c, w} := fun h => by
      have hm : a ∈ ({b, c, w} : Finset α) := h ▸ mem_insert_self _ _
      simp [hab, hac', (hW_disjT w hwab).1.symm] at hm
    rw [card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩),
      card_insert_of_notMem (by simp only [mem_singleton]; exact h3), card_singleton]
  have hdisj_Q3_Htw : Disjoint (Q.powersetCard 3) Htw := disjoint_left.mpr fun E h1 h2 => by
    have hEQ := (mem_powersetCard.mp h1).1
    simp only [Htw, mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl <;> exact hwQ (hEQ (by simp))
  have hHbase_card : Hbase.card = 38 := by
    rw [card_union_of_disjoint hdisj_Q3_Htw, card_powersetCard, hQ7, hHtw_card]; decide
  -- Shadow part 2: L8 := G8'.memberSubfamily w gives |L8| = |G8'| new triples containing w.
  let L8 := G8'.memberSubfamily w
  have hG8'_sub : G8' ⊆ F := (erase_subset _ _).trans (filter_subset _ _)
  have hL8_card : L8.card = G8'.card := by
    unfold L8 memberSubfamily
    have hall : G8'.filter (fun R => w ∈ R) = G8' := by
      ext R; simp only [mem_filter, and_iff_left_iff_imp]
      intro hR; exact (mem_filter.mp (mem_of_mem_erase hR)).2.2
    rw [hall]
    apply card_image_of_injOn
    intro A hA B hB he
    have hwA : w ∈ A := (mem_filter.mp (mem_of_mem_erase hA)).2.2
    have hwB : w ∈ B := (mem_filter.mp (mem_of_mem_erase hB)).2.2
    change A.erase w = B.erase w at he
    exact (insert_erase hwA).symm.trans ((congrArg (insert w) he).trans (insert_erase hwB))
  have hL8_subQ : ∀ B ∈ L8, B ⊆ Q := fun B hB => by
    obtain ⟨hBG8, hnw⟩ := mem_memberSubfamily.mp hB
    have hnz : z ∉ insert w B := (mem_filter.mp (mem_of_mem_erase hBG8)).2.1
    intro i hiB
    have := in_used (hG8'_sub hBG8) (mem_insert_of_mem hiB)
    rw [hused_eq] at this; simp only [mem_insert] at this
    exact this.resolve_left (fun e => hnz (mem_insert_of_mem (e ▸ hiB)))
      |>.resolve_left (fun e => hnw (e ▸ hiB))
  have hL8_no_pair (B : Finset α) (hBL8 : B ∈ L8) :
      ¬ ({a, b} ⊆ B ∨ {a, c} ⊆ B ∨ {b, c} ⊆ B) := by
    have hBQ : B ⊆ Q := hL8_subQ B hBL8
    have hBneT : B ≠ T := fun he => (mem_erase.mp (mem_memberSubfamily.mp hBL8).1).1 (he ▸ rfl)
    have hB3 : 3 ≤ B.card := by
      have := h.large (insert w B) (hG8'_sub (mem_memberSubfamily.mp hBL8).1)
      rw [card_insert_of_notMem (mem_memberSubfamily.mp hBL8).2] at this; omega
    have hBq : (B ∩ W4).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have hBT : B ⊆ T := fun i hi => (mem_union.mp (hBQ hi)).resolve_right fun hiW => by
        have : i ∈ B ∩ W4 := mem_inter.mpr ⟨hi, hiW⟩; simp [hem] at this
      exact hBneT (eq_of_subset_of_card_le hBT (by rw [hTc]; omega))
    obtain ⟨q, hqBW⟩ := hBq
    have hqB : q ∈ B := (mem_inter.mp hqBW).1
    have hqW4 : q ∈ W4 := (mem_inter.mp hqBW).2
    have hBF : insert w B ∈ F := hG8'_sub (mem_memberSubfamily.mp hBL8).1
    have kill_p {x y t : α} (hT0 : T = {x, y, t}) (hxy : x ≠ y)
        (hK0 : twins x y (shadow 3 F) = (insert t W4).powersetCard 2 ∪ {{t, w}})
        (hsub : ({x, y} : Finset α) ⊆ B) : False := by
      have hxB : x ∈ B := hsub (mem_insert_self _ _)
      have hyB : y ∈ B := hsub (mem_insert_of_mem (mem_singleton_self _))
      have hqw : q ≠ w := fun e => (mem_erase.mp hqW4).1 e
      have hqx : q ≠ x := fun e => disjoint_left.mp hdisjTW4 (by simp [hT0]) (e ▸ hqW4)
      have hqy : q ≠ y := fun e => disjoint_left.mp hdisjTW4 (by simp [hT0]) (e ▸ hqW4)
      have hwx : w ≠ x := fun e => hwQ (mem_union_left _ (by simp [hT0, e.symm]))
      have hwy : w ≠ y := fun e => hwQ (mem_union_left _ (by simp [hT0, e.symm]))
      have hmemK : ({q, w} : Finset α) ∈ twins x y (shadow 3 F) := by
        rw [swap_pair_iff hxy hqx hqy hwx hwy hqw]
        exact ⟨fun hh => hh ⟨insert w B, hBF, mem_insert_of_mem hxB, mem_insert_of_mem hqB, mem_insert_self _ _⟩,
          fun hh => hh ⟨insert w B, hBF, mem_insert_of_mem hyB, mem_insert_of_mem hqB, mem_insert_self _ _⟩⟩
      rw [hK0, mem_union, mem_powersetCard, mem_singleton] at hmemK
      rcases hmemK with ⟨hsub', _⟩ | heq
      · have hwU : w ∈ insert t W4 := hsub' (mem_insert_of_mem (mem_singleton_self _))
        exact (mem_insert.mp hwU).elim
          (fun e => hwQ (mem_union_left _ (by simp [hT0, e])))
          (fun h => (mem_erase.mp h).1 rfl)
      · have hqt : q ∈ ({t, w} : Finset α) := heq ▸ mem_insert_self _ _
        exact (mem_insert.mp hqt).elim
          (fun e => disjoint_left.mp hdisjTW4 (by simp [hT0]) (e ▸ hqW4))
          (fun e => hqw (mem_singleton.mp e))
    rintro (h1 | h2 | h3)
    · exact kill_p hTab hab hKab h1
    · exact kill_p hTac hac' hKac h2
    · exact kill_p hTbc hbc hKbc h3
  have hL8_vc : L8.vcDim ≤ 2 := by
    apply vc_iff.mpr; intro E hE
    by_contra! hgt
    obtain ⟨E', hE'E, hE'c⟩ := exists_subset_card_eq (n := 3) (by omega : 3 ≤ E.card)
    have hsh1 : L8.Shatters E' := hE.mono_right hE'E
    obtain ⟨B0, hB0, hE'B0⟩ := hsh1.exists_superset
    have hE'neT : E' ≠ T := fun he =>
      hL8_no_pair B0 hB0 (Or.inl (by intro i hi; exact hE'B0 (he ▸ by simp [hTeq] at hi ⊢; tauto)))
    have hE'Q : E' ⊆ Q := hE'B0.trans (hL8_subQ B0 hB0)
    have hwE' : w ∉ E' := fun h => hwQ (hE'Q h)
    have hsh0 : Frest.Shatters E' := base_shatters_triple rfl hTc hW4c hdisjTW4 hE'Q hE'c hE'neT
      (hFrest_eq ▸ Subset.rfl)
    have hshF : F.Shatters (insert w E') := by
      intro S hS
      by_cases hwS : w ∈ S
      · obtain ⟨B, hBL8, hBS⟩ := hsh1 (subset_insert_iff.mp hS)
        refine ⟨insert w B, hG8'_sub (mem_memberSubfamily.mp hBL8).1, ?_⟩
        rw [inter_comm, ← insert_inter_distrib, inter_comm, hBS, insert_erase hwS]
      · obtain ⟨B, hB0', hBS⟩ := hsh0 (fun i hi => (mem_insert.mp (hS hi)).resolve_left fun e => hwS (e ▸ hi))
        have hnwB : w ∉ B := (mem_filter.mp hB0').2.2
        refine ⟨B, (mem_filter.mp hB0').1, ?_⟩
        rw [inter_comm, inter_insert_of_notMem hnwB, inter_comm, hBS]
    have := hshF.card_le_vcDim.trans h.vc
    rw [card_insert_of_notMem hwE', hE'c] at this; omega
  have hL8_large : Large 2 L8 := fun B hB => by
    have := h.large (insert w B) (hG8'_sub (mem_memberSubfamily.mp hB).1)
    rw [card_insert_of_notMem (mem_memberSubfamily.mp hB).2] at this; omega
  have hL8_sh : L8.card ≤ (shadow 2 L8).card := by
    rcases L8.eq_empty_or_nonempty with he | hne
    · simp [he]
    · exact (dimension_two_shadow hne (link_ac (h.ac.subfamily hG8'_sub) w) hL8_vc hL8_large).1
  let H8 := (shadow 2 L8).image (insert w)
  have hH8_card : H8.card = (shadow 2 L8).card := by
    apply card_image_of_injOn
    intro A hA B hB he
    have hwA : w ∉ A := fun h => hwQ (hL8_subQ _ (mem_shadow.mp hA).2.choose_spec.1
      ((mem_shadow.mp hA).2.choose_spec.2 h))
    have hwB : w ∉ B := fun h => hwQ (hL8_subQ _ (mem_shadow.mp hB).2.choose_spec.1
      ((mem_shadow.mp hB).2.choose_spec.2 h))
    simpa [erase_insert hwA, erase_insert hwB] using congrArg (fun S => S.erase w) he
  have hH8_sub : H8 ⊆ shadow 3 F := by
    intro E hE
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hE
    obtain ⟨hPc, B, hBL8, hPB⟩ := mem_shadow.mp hP
    have hwP : w ∉ P := fun h => hwQ (hL8_subQ B hBL8 (hPB h))
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem hwP, hPc], insert w B,
      hG8'_sub (mem_memberSubfamily.mp hBL8).1, insert_subset_insert w hPB⟩
  have hdisj_H8 : Disjoint Hbase H8 := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨P, hP, rfl⟩ := mem_image.mp h2
    obtain ⟨_, B, hBL8, hPB⟩ := mem_shadow.mp hP
    rcases mem_union.mp h1 with hQ3 | htw
    · exact hwQ ((mem_powersetCard.mp hQ3).1 (mem_insert_self _ _))
    · have hBQ : B ⊆ Q := hL8_subQ B hBL8
      have hP_from_ins {x y : α} (hE : insert w P = {x, y, w}) (hxw : x ≠ w) (hyw : y ≠ w) :
          ({x, y} : Finset α) ⊆ B := by
        have hwP : w ∉ P := fun h => hwQ (hBQ (hPB h))
        have h := congrArg (fun S => S.erase w) hE
        rw [erase_insert hwP] at h
        intro i hi; apply hPB; rw [h]; simp only [mem_erase, mem_insert, mem_singleton] at hi ⊢
        rcases hi with rfl | rfl
        · exact ⟨hxw, Or.inl rfl⟩
        · exact ⟨hyw, Or.inr (Or.inl rfl)⟩
      simp only [Htw, mem_insert, mem_singleton] at htw
      have hwa := (hW_disjT w hwab).1.symm
      have hwb := (hW_disjT w hwab).2.1.symm
      have hwc := (hW_disjT w hwab).2.2.1.symm
      rcases htw with hE | hE | hE
      · exact hL8_no_pair B hBL8 (Or.inl (hP_from_ins hE hwa hwb))
      · exact hL8_no_pair B hBL8 (Or.inr (Or.inl (hP_from_ins hE hwa hwc)))
      · exact hL8_no_pair B hBL8 (Or.inr (Or.inr (hP_from_ins hE hwb hwc)))
  -- Shadow part 3: G3 := F.memberSubfamily z gives ≥ |G3| - 1 new triples containing z.
  let G3 := F.memberSubfamily z
  have hG3_card : G3.card = Fz.card := by
    unfold G3 Fz memberSubfamily
    apply card_image_of_injOn
    intro A hA B hB he
    have hzA := (mem_filter.mp hA).2; have hzB := (mem_filter.mp hB).2
    change A.erase z = B.erase z at he
    exact (insert_erase hzA).symm.trans ((congrArg (insert z) he).trans (insert_erase hzB))
  have hG3_sub : ∀ B ∈ G3, B ⊆ insert w Q := fun B hB => by
    obtain ⟨hBF, hnz⟩ := mem_memberSubfamily.mp hB
    intro i hiB
    have := in_used hBF (mem_insert_of_mem hiB); rw [hused_eq] at this
    exact (mem_insert.mp this).resolve_left fun e => hnz (e ▸ hiB)
  have hG3_BT_le1 : ∀ B ∈ G3, (B ∩ T).card ≤ 1 := fun B hB => by
    by_contra! hge
    obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq hge
    have hPT : P ⊆ T := hP.trans inter_subset_right
    have hPB : P ⊆ B := hP.trans inter_subset_left
    have hznotP : z ∉ P := fun h => hzT (hPT h)
    have hmem : insert z P ∈ shadow 3 F := mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hznotP, hPc], insert z B,
        (mem_memberSubfamily.mp hB).1, insert_subset_insert z hPB⟩
    have hgP : gaps 3 F P = {z} := hgaps P hPT hPc
    have hzin : z ∈ gaps 3 F P := hgP ▸ mem_singleton_self z
    exact (mem_filter.mp hzin).2.2 hmem
  have hG3_no_pair {x y t q : α} (hT0 : T = {x, y, t}) (hxy : x ≠ y)
      (hK0 : twins x y (shadow 3 F) = (insert t W4).powersetCard 2 ∪ {{t, w}})
      (hqW4 : q ∈ W4) (B1 : Finset α) (hB1 : B1 ∈ G3) (hx1 : x ∈ B1) (hq1 : q ∈ B1)
      (B2 : Finset α) (hB2 : B2 ∈ G3) (hy2 : y ∈ B2) (hq2 : q ∈ B2) : False := by
    have hqx : q ≠ x := fun e => disjoint_left.mp hdisjTW4 (by simp [hT0]) (e ▸ hqW4)
    have hqy : q ≠ y := fun e => disjoint_left.mp hdisjTW4 (by simp [hT0]) (e ▸ hqW4)
    have hzx' : z ≠ x := fun e => hzT (e ▸ by simp [hT0])
    have hzy' : z ≠ y := fun e => hzT (e ▸ by simp [hT0])
    have hzq' : z ≠ q := fun e => hzQ' (mem_union_right _ (e ▸ hqW4))
    have hmemK : ({q, z} : Finset α) ∈ twins x y (shadow 3 F) := by
      rw [swap_pair_iff hxy hqx hqy hzx' hzy' hzq'.symm]
      exact ⟨fun hh => hh ⟨insert z B1, (mem_memberSubfamily.mp hB1).1,
          mem_insert_of_mem hx1, mem_insert_of_mem hq1, mem_insert_self _ _⟩,
        fun hh => hh ⟨insert z B2, (mem_memberSubfamily.mp hB2).1,
          mem_insert_of_mem hy2, mem_insert_of_mem hq2, mem_insert_self _ _⟩⟩
    rw [hK0, mem_union, mem_powersetCard, mem_singleton] at hmemK
    rcases hmemK with ⟨hsub, _⟩ | heq
    · have hzU : z ∈ insert t W4 := hsub (mem_insert_of_mem (mem_singleton_self _))
      exact (mem_insert.mp hzU).elim (fun e => hzT (e ▸ by simp [hT0]))
        (fun h => hzQ' (mem_union_right _ h))
    · have hzt' : z ∈ ({t, w} : Finset α) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact (mem_insert.mp hzt').elim (fun e => hzT (e ▸ by simp [hT0]))
        (fun e => hzw (mem_singleton.mp e))
  have hG3_unique_t {q t1 t2 : α} (hqW4 : q ∈ W4) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T)
      {B1 B2 : Finset α} (hB1 : B1 ∈ G3) (h1 : t1 ∈ B1) (hq1 : q ∈ B1)
      (hB2 : B2 ∈ G3) (h2 : t2 ∈ B2) (hq2 : q ∈ B2) : t1 = t2 := by
    by_contra hne
    rw [hTeq] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl
    · exact hne rfl
    · exact hG3_no_pair hTab hab hKab hqW4 B1 hB1 h1 hq1 B2 hB2 h2 hq2
    · exact hG3_no_pair hTac hac' hKac hqW4 B1 hB1 h1 hq1 B2 hB2 h2 hq2
    · exact hG3_no_pair hTab hab hKab hqW4 B2 hB2 h2 hq2 B1 hB1 h1 hq1
    · exact hne rfl
    · exact hG3_no_pair hTbc hbc hKbc hqW4 B1 hB1 h1 hq1 B2 hB2 h2 hq2
    · exact hG3_no_pair hTac hac' hKac hqW4 B2 hB2 h2 hq2 B1 hB1 h1 hq1
    · exact hG3_no_pair hTbc hbc hKbc hqW4 B2 hB2 h2 hq2 B1 hB1 h1 hq1
    · exact hne rfl
  let G30 := G3.filter fun B => Disjoint B T
  let G31 := G3.filter fun B => ¬ Disjoint B T ∧ (B ∩ W4).card = 2
  let G32 := G3.filter fun B => ¬ Disjoint B T ∧ (B ∩ W4).card = 1
  have hG30_le1 : G30.card ≤ 1 := by
    refine card_le_one.mpr fun B1 hB1 B2 hB2 => ?_
    by_contra hne
    obtain ⟨hB1G, hd1⟩ := mem_filter.mp hB1
    obtain ⟨hB2G, hd2⟩ := mem_filter.mp hB2
    have hsubW (B : Finset α) (hB : B ∈ G3) (hd : Disjoint B T) : B ⊆ insert w W4 := fun i hi => by
      have hi' := hG3_sub B hB hi
      rcases mem_insert.mp hi' with rfl | hiQ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((mem_union.mp hiQ).resolve_left fun hiT => disjoint_left.mp hd hi hiT)
    have hdiff_W4 : B1 ∩ W4 ≠ B2 ∩ W4 := fun he => by
      have h1' : B1 ⊆ insert w (B1 ∩ W4) := fun i hi =>
        (mem_insert.mp (hsubW B1 hB1G hd1 hi)).elim (fun e => e ▸ mem_insert_self _ _)
          (fun hw' => mem_insert_of_mem (mem_inter.mpr ⟨hi, hw'⟩))
      have h2' : B2 ⊆ insert w (B2 ∩ W4) := fun i hi =>
        (mem_insert.mp (hsubW B2 hB2G hd2 hi)).elim (fun e => e ▸ mem_insert_self _ _)
          (fun hw' => mem_insert_of_mem (mem_inter.mpr ⟨hi, hw'⟩))
      have hB1_cases : B1 = B1 ∩ W4 ∨ B1 = insert w (B1 ∩ W4) := by
        by_cases hw1 : w ∈ B1
        · right; exact eq_of_subset_of_card_le h1'
            (card_le_card (insert_subset_iff.mpr ⟨hw1, inter_subset_left⟩))
        · left; exact eq_of_subset_of_card_le (fun i hi =>
            (mem_insert.mp (h1' hi)).resolve_left fun e => hw1 (e ▸ hi))
            (card_le_card inter_subset_left)
      have hB2_cases : B2 = B2 ∩ W4 ∨ B2 = insert w (B2 ∩ W4) := by
        by_cases hw2 : w ∈ B2
        · right; exact eq_of_subset_of_card_le h2'
            (card_le_card (insert_subset_iff.mpr ⟨hw2, inter_subset_left⟩))
        · left; exact eq_of_subset_of_card_le (fun i hi =>
            (mem_insert.mp (h2' hi)).resolve_left fun e => hw2 (e ▸ hi))
            (card_le_card inter_subset_left)
      rcases hB1_cases with h1e | h1e <;> rcases hB2_cases with h2e | h2e
      · exact hne (h1e.trans (he.trans h2e.symm))
      · exact hne (link_ac h.ac z B1 hB1G B2 hB2G (by rw [h1e, h2e, he]; exact subset_insert _ _))
      · exact hne (link_ac h.ac z B2 hB2G B1 hB1G (by rw [h1e, h2e, he]; exact subset_insert _ _)).symm
      · exact hne (h1e.trans (by rw [he]; exact h2e.symm))
    have hex_q : ∃ q ∈ W4, (q ∈ B1 ∧ q ∉ B2) ∨ (q ∈ B2 ∧ q ∉ B1) := by
      by_contra! hall
      apply hdiff_W4; ext i; simp only [mem_inter]
      exact ⟨fun ⟨h1, hW⟩ => ⟨((hall i hW).1 h1), hW⟩, fun ⟨h2, hW⟩ => ⟨((hall i hW).2 h2), hW⟩⟩
    obtain ⟨q, hqW4, hxor⟩ := hex_q
    have hsh : F.Shatters (insert q T) := by
      intro S hS
      have hqnotT : q ∉ T := fun h => disjoint_left.mp hdisjTW4 h hqW4
      by_cases hS0 : S = ∅
      · subst hS0
        rcases hxor with ⟨_, hn2⟩ | ⟨_, hn1⟩
        · exact ⟨insert z B2, (mem_memberSubfamily.mp hB2G).1, by
            ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false]
            rintro ⟨rfl | hiT, rfl | hi2⟩
            · exact hzQ' (mem_union_right _ hqW4)
            · exact hn2 hi2
            · exact hzT hiT
            · exact disjoint_left.mp hd2 hi2 hiT⟩
        · exact ⟨insert z B1, (mem_memberSubfamily.mp hB1G).1, by
            ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false]
            rintro ⟨rfl | hiT, rfl | hi1⟩
            · exact hzQ' (mem_union_right _ hqW4)
            · exact hn1 hi1
            · exact hzT hiT
            · exact disjoint_left.mp hd1 hi1 hiT⟩
      · by_cases hSq : S = {q}
        · subst hSq
          rcases hxor with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact ⟨insert z B1, (mem_memberSubfamily.mp hB1G).1, by
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | hiT, rfl | hi1⟩
                · exact (hzQ' (mem_union_right _ hqW4)).elim
                · rfl
                · exact (hzT hiT).elim
                · exact (disjoint_left.mp hd1 hi1 hiT).elim
              · rintro rfl; exact ⟨Or.inl rfl, Or.inr h1⟩⟩
          · exact ⟨insert z B2, (mem_memberSubfamily.mp hB2G).1, by
              ext i; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | hiT, rfl | hi2⟩
                · exact (hzQ' (mem_union_right _ hqW4)).elim
                · rfl
                · exact (hzT hiT).elim
                · exact (disjoint_left.mp hd2 hi2 hiT).elim
              · rintro rfl; exact ⟨Or.inl rfl, Or.inr h2⟩⟩
        · exact base_shatters_Tq_except rfl hTc hW4c hdisjTW4 hqW4 hbase_sub hS
            (nonempty_iff_ne_empty.mpr hS0) hSq
    have := hsh.card_le_vcDim.trans h.vc
    rw [card_insert_of_notMem (fun h => disjoint_left.mp hdisjTW4 h hqW4), hTc] at this; omega
  have hG3_cov : G3 ⊆ G30 ∪ G31 ∪ G32 := by
    intro B hBG
    by_cases hd : Disjoint B T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hBG, hd⟩))
    · have hBT1 : (B ∩ T).card = 1 := by
        have h1 := hG3_BT_le1 B hBG
        have hpos : 0 < (B ∩ T).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
        omega
      have hBQ3 : (B ∩ Q).card ≤ 3 := by
        have := hRQ_le3 (insert z B) (mem_memberSubfamily.mp hBG).1 (Or.inl (mem_insert_self _ _))
        rw [insert_inter_of_notMem hzQ'] at this; exact this
      have hsumQ : (B ∩ T).card + (B ∩ W4).card = (B ∩ Q).card := by
        have hu : (B ∩ T) ∪ (B ∩ W4) = B ∩ Q := (inter_union_distrib_left B T W4).symm
        rw [← card_union_of_disjoint (hdisjTW4.mono inter_subset_right inter_subset_right), hu]
      have hB3 : 3 ≤ B.card := by
        have := h.large (insert z B) (mem_memberSubfamily.mp hBG).1
        rw [card_insert_of_notMem (mem_memberSubfamily.mp hBG).2] at this; omega
      have hB_le : B.card ≤ (B ∩ Q).card + 1 := by
        have hsub : B ⊆ insert w (B ∩ Q) := fun i hi =>
          (mem_insert.mp (hG3_sub B hBG hi)).elim (fun e => e ▸ mem_insert_self _ _)
            (fun hiQ => mem_insert_of_mem (mem_inter.mpr ⟨hi, hiQ⟩))
        exact (card_le_card hsub).trans (card_insert_le _ _)
      have hcases : (B ∩ W4).card = 2 ∨ (B ∩ W4).card = 1 := by omega
      rcases hcases with h2 | h1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hBG, hd, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hBG, hd, h1⟩)
  have hG31_le : G31.card ≤ (shadow 2 G3 ∩ W4.powersetCard 2).card := by
    refine card_le_card_of_injOn (fun B => B ∩ W4) ?_ ?_
    · intro B hB
      obtain ⟨hBG, _, hc2⟩ := mem_filter.mp hB
      exact mem_inter.mpr ⟨mem_shadow.mpr ⟨hc2, B, hBG, inter_subset_left⟩,
        mem_powersetCard.mpr ⟨inter_subset_right, hc2⟩⟩
    · intro B1 hB1 B2 hB2 he
      change B1 ∩ W4 = B2 ∩ W4 at he
      obtain ⟨hB1G, hd1, hc1⟩ := mem_filter.mp hB1
      obtain ⟨hB2G, hd2, hc2⟩ := mem_filter.mp hB2
      obtain ⟨t1, ht1⟩ := not_disjoint_iff.mp hd1
      obtain ⟨t2, ht2⟩ := not_disjoint_iff.mp hd2
      obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (B1 ∩ W4).card by omega)
      have ht_eq : t1 = t2 := hG3_unique_t (mem_inter.mp hq).2 ht1.2 ht2.2
        hB1G ht1.1 (mem_inter.mp hq).1 hB2G ht2.1 (mem_inter.mp (he ▸ hq)).1
      subst ht_eq
      have hBT1 : B1 ∩ T = {t1} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ht1)) (by rw [card_singleton]; exact hG3_BT_le1 B1 hB1G)
        |>.symm
      have hBT2 : B2 ∩ T = {t1} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ht2)) (by rw [card_singleton]; exact hG3_BT_le1 B2 hB2G)
        |>.symm
      have hBQ_eq : B1 ∩ Q = B2 ∩ Q := by
        change B1 ∩ (T ∪ W4) = B2 ∩ (T ∪ W4)
        rw [inter_union_distrib_left, inter_union_distrib_left, hBT1, hBT2, he]
      have hrep (B : Finset α) (hB : B ∈ G3) : B = B ∩ Q ∨ B = insert w (B ∩ Q) := by
        have hsub : B ⊆ insert w (B ∩ Q) := fun i hi =>
          (mem_insert.mp (hG3_sub B hB hi)).elim (fun e => e ▸ mem_insert_self _ _)
            (fun hiQ => mem_insert_of_mem (mem_inter.mpr ⟨hi, hiQ⟩))
        by_cases hwB : w ∈ B
        · right; exact eq_of_subset_of_card_le hsub
            (card_le_card (insert_subset_iff.mpr ⟨hwB, inter_subset_left⟩))
        · left; exact eq_of_subset_of_card_le (fun i hi =>
            (mem_insert.mp (hsub hi)).resolve_left fun e => hwB (e ▸ hi))
            (card_le_card inter_subset_left)
      rcases hrep B1 hB1G with h1' | h1' <;> rcases hrep B2 hB2G with h2' | h2'
      · exact h1'.trans (hBQ_eq.trans h2'.symm)
      · exact link_ac h.ac z B1 hB1G B2 hB2G (by rw [h1', h2', hBQ_eq]; exact subset_insert _ _)
      · exact (link_ac h.ac z B2 hB2G B1 hB1G (by rw [h1', h2', hBQ_eq]; exact subset_insert _ _)).symm
      · exact h1'.trans (by rw [hBQ_eq]; exact h2'.symm)
  let H3w := W4.image fun q => ({w, q} : Finset α)
  have hG32_le : G32.card ≤ (shadow 2 G3 ∩ H3w).card := by
    have hmem_w (B : Finset α) (hB : B ∈ G32) : w ∈ B := by
      obtain ⟨hBG, hd, hc1⟩ := mem_filter.mp hB
      have hB3 : 3 ≤ B.card := by
        have := h.large (insert z B) (mem_memberSubfamily.mp hBG).1
        rw [card_insert_of_notMem (mem_memberSubfamily.mp hBG).2] at this; omega
      have hBT1 := hG3_BT_le1 B hBG
      by_contra hnw
      have hBQ : B ⊆ Q := fun i hi => (mem_insert.mp (hG3_sub B hBG hi)).resolve_left fun e => hnw (e ▸ hi)
      have hu : (B ∩ T) ∪ (B ∩ W4) = B := by rw [← inter_union_distrib_left, inter_eq_left.mpr hBQ]
      rw [← hu, card_union_of_disjoint (hdisjTW4.mono inter_subset_right inter_subset_right)] at hB3
      omega
    refine card_le_card_of_injOn (fun B => insert w (B ∩ W4)) ?_ ?_
    · intro B hB
      obtain ⟨hBG, _, hc1⟩ := mem_filter.mp hB
      obtain ⟨q, hq⟩ := card_eq_one.mp hc1
      have hqW4 : q ∈ W4 := (mem_inter.mp (hq ▸ mem_singleton_self q)).2
      have hqw : w ≠ q := fun e => (mem_erase.mp hqW4).1 e.symm
      refine mem_inter.mpr ⟨mem_shadow.mpr ⟨by
          change (insert w (B ∩ W4)).card = 2; rw [hq, card_pair hqw], B, hBG,
        insert_subset_iff.mpr ⟨hmem_w B hB, inter_subset_left⟩⟩,
        mem_image.mpr ⟨q, hqW4, ?_⟩⟩
      change ({w, q} : Finset α) = insert w (B ∩ W4)
      rw [hq]
    · intro B1 hB1 B2 hB2 he
      change insert w (B1 ∩ W4) = insert w (B2 ∩ W4) at he
      obtain ⟨hB1G, hd1, hc1⟩ := mem_filter.mp hB1
      obtain ⟨hB2G, hd2, hc2⟩ := mem_filter.mp hB2
      have hw_not (B : Finset α) : w ∉ B ∩ W4 := fun h => (mem_erase.mp (mem_inter.mp h).2).1 rfl
      have hW_eq' : B1 ∩ W4 = B2 ∩ W4 := by
        have := congrArg (fun S => S.erase w) he
        rwa [erase_insert (hw_not B1), erase_insert (hw_not B2)] at this
      obtain ⟨t1, ht1⟩ := not_disjoint_iff.mp hd1
      obtain ⟨t2, ht2⟩ := not_disjoint_iff.mp hd2
      obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (B1 ∩ W4).card by omega)
      have ht_eq : t1 = t2 := hG3_unique_t (mem_inter.mp hq).2 ht1.2 ht2.2
        hB1G ht1.1 (mem_inter.mp hq).1 hB2G ht2.1 (mem_inter.mp (hW_eq' ▸ hq)).1
      subst ht_eq
      have hBT1 : B1 ∩ T = {t1} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ht1)) (by rw [card_singleton]; exact hG3_BT_le1 B1 hB1G)).symm
      have hBT2 : B2 ∩ T = {t1} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ht2)) (by rw [card_singleton]; exact hG3_BT_le1 B2 hB2G)).symm
      have hrep (B : Finset α) (hB : B ∈ G32) (hBT : B ∩ T = {t1}) :
          B = insert w (B ∩ T ∪ B ∩ W4) := by
        have hsub : B ⊆ insert w (B ∩ T ∪ B ∩ W4) := fun i hi => by
          rcases mem_insert.mp (hG3_sub B (mem_filter.mp hB).1 hi) with rfl | hiQ
          · exact mem_insert_self _ _
          · rcases mem_union.mp hiQ with hiT | hiW
            · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hi, hiT⟩))
            · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hi, hiW⟩))
        exact eq_of_subset_of_card_le hsub (card_le_card (insert_subset_iff.mpr
          ⟨hmem_w B hB, union_subset inter_subset_left inter_subset_left⟩))
      rw [hrep B1 hB1 hBT1, hrep B2 hB2 hBT2, hBT1, hBT2, hW_eq']
  have hdisj_31_32 : Disjoint (shadow 2 G3 ∩ W4.powersetCard 2) (shadow 2 G3 ∩ H3w) :=
    disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨q, _, rfl⟩ := mem_image.mp (mem_inter.mp h2).2
      have hwW4 : w ∈ W4 := (mem_powersetCard.mp (mem_inter.mp h1).2).1 (mem_insert_self _ _)
      exact (mem_erase.mp hwW4).1 rfl
  have hG3_sh : G3.card ≤ (shadow 2 G3).card + 1 := by
    have hcov := (card_le_card hG3_cov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have hsh : ((shadow 2 G3 ∩ W4.powersetCard 2) ∪ (shadow 2 G3 ∩ H3w)).card ≤ (shadow 2 G3).card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint hdisj_31_32] at hsh
    omega
  let Hz := (shadow 2 G3).image (insert z)
  have hHz_card : Hz.card = (shadow 2 G3).card := by
    apply card_image_of_injOn
    intro A hA B hB he
    have hzA : z ∉ A := fun h => by
      have hm := hG3_sub _ (mem_shadow.mp hA).2.choose_spec.1 ((mem_shadow.mp hA).2.choose_spec.2 h)
      exact (mem_insert.mp hm).elim hzw hzQ'
    have hzB : z ∉ B := fun h => by
      have hm := hG3_sub _ (mem_shadow.mp hB).2.choose_spec.1 ((mem_shadow.mp hB).2.choose_spec.2 h)
      exact (mem_insert.mp hm).elim hzw hzQ'
    simpa [erase_insert hzA, erase_insert hzB] using congrArg (fun S => S.erase z) he
  have hHz_sub : Hz ⊆ shadow 3 F := by
    intro E hE
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hE
    obtain ⟨hPc, B, hBG, hPB⟩ := mem_shadow.mp hP
    have hzP : z ∉ P := fun h => by
      have hm := hG3_sub B hBG (hPB h); exact (mem_insert.mp hm).elim hzw hzQ'
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem hzP, hPc], insert z B,
      (mem_memberSubfamily.mp hBG).1, insert_subset_insert z hPB⟩
  have hdisj_Hz : Disjoint (Hbase ∪ H8) Hz := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨P, _, rfl⟩ := mem_image.mp h2
    rcases mem_union.mp h1 with hB | hH8'
    · rcases mem_union.mp hB with hQ3 | htw
      · exact hzQ' ((mem_powersetCard.mp hQ3).1 (mem_insert_self _ _))
      · simp only [Htw, mem_insert, mem_singleton] at htw
        rcases htw with he | he | he <;>
          (have : z ∈ _ := he ▸ mem_insert_self z P; simp [hza, hzb, hzc, hzw] at this)
    · obtain ⟨P', hP', he⟩ := mem_image.mp hH8'
      have hzP' : z ∈ insert w P' := he.symm ▸ mem_insert_self z P
      rcases mem_insert.mp hzP' with rfl | hzP''
      · exact hzw rfl
      · obtain ⟨_, B, hBL8, hP'B⟩ := mem_shadow.mp hP'
        exact hzQ' (hL8_subQ B hBL8 (hP'B hzP''))
  have htotal := card_le_card (union_subset (union_subset (union_subset hQ3_sub hHtw_sub) hH8_sub) hHz_sub)
  rw [card_union_of_disjoint hdisj_Hz, card_union_of_disjoint hdisj_H8,
    hHbase_card, hH8_card, hHz_card] at htotal
  have := h.bad
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.nine_no_failure
