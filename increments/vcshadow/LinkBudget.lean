import SixGap

/-!
# General link-budget and deletion-into-layer-minus-one theorems for gap-one pair shadows

All results here hold on arbitrary ground sets (no bound on `|usedPoints F|`).

1. `shadow_two_ge_card_of_large_one`: For any VC-dimension at most two antichain
   with all member sizes at least two, `A.card ≤ (shadow 2 A).card`.
2. `nonedge_shattered_deficit`: For any gap-one VC-two antichain with all member
   sizes at least three and any nonedge `u ≁ v`, either `v` is deletable
   (`|F_v| ≤ |nbr v F|`), or
   `|shatteredPairs (F_u)| + |nbr u F| + |nbr v F| ≤ |F_u| + |W| + 1`
   (and in fact `|(shadow 2 (F_u)) \ shatteredPairs (project v (F \ F_u))| + |nbr u F| + |nbr v F| ≤ |F_u| + |W| + 1`).
3. `no_deletable_into_layer_minus_one`: If deleting a support point `u` leaves
   `Q.powersetCard r \ {X}` (`r ≥ 3`, `|Q| = r + 2`, `X ∈ Q.powersetCard r`),
   with `|F_u| ≤ |nbr u F|` and `|shadow 2 F| ≤ |F| + 1`, then `u` must be adjacent
   in `shadow 2 F` to every point of `Q`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F A G : Finset (Finset α)}
  {Q X T : Finset α} {u v : α} {r : ℕ}

/-- Every VC-dimension at most two antichain with all member sizes at least two
satisfies `|A| ≤ |shadow 2 A|`. -/
theorem shadow_two_ge_card_of_large_one [Fintype α] (hac : IsAC A) (hv : A.vcDim ≤ 2)
    (hl : Large 1 A) : A.card ≤ (shadow 2 A).card := by
  let A2 := A.filter fun S => S.card = 2
  let A3 := A.filter fun S => 3 ≤ S.card
  have hpart : A2.card + A3.card = A.card := by
    have he : A3 = A.filter fun S => ¬ S.card = 2 := by
      ext S; simp only [A3, mem_filter]
      exact ⟨fun ⟨h, hc⟩ => ⟨h, by omega⟩,
        fun ⟨h, hne⟩ => ⟨h, by have := hl S h; omega⟩⟩
    rw [he]
    exact card_filter_add_card_filter_not (fun S : Finset α => S.card = 2)
  have hsub2 : A2 ⊆ shadow 2 A := fun S hS => by
    obtain ⟨hSA, hSc⟩ := mem_filter.mp hS
    exact mem_shadow.mpr ⟨hSc, S, hSA, Subset.rfl⟩
  have hsub3 : shadow 2 A3 ⊆ shadow 2 A := shadow_mono (filter_subset _ _)
  have hdisj : Disjoint A2 (shadow 2 A3) := disjoint_left.mpr fun S hS2 hS3 => by
    obtain ⟨hSA, hSc⟩ := mem_filter.mp hS2
    obtain ⟨_, B, hBA3, hSB⟩ := mem_shadow.mp hS3
    obtain ⟨hBA, hBc⟩ := mem_filter.mp hBA3
    have he := hac S hSA B hBA hSB
    rw [he] at hSc; omega
  have h3 : A3.card ≤ (shadow 2 A3).card := by
    rcases A3.eq_empty_or_nonempty with he | hne
    · simp [he]
    · exact (dimension_two_shadow hne (hac.subfamily (filter_subset _ _))
        (subfamily_vc hv (filter_subset _ _)) (fun S hS => (mem_filter.mp hS).2)).1
  have hu := card_le_card (union_subset hsub2 hsub3)
  rw [card_union_of_disjoint hdisj] at hu
  omega

/-- General two-point projection budget on an arbitrary ground set. -/
theorem project_pair_budget_gen [Fintype α] (hac : IsAC G) (hv : G.vcDim ≤ 2)
    {W : Finset α} (hu : usedPoints (project v G) ⊆ W) :
    G.card = (project v G).card ∧
    ((project v G).vcDim ≤ 1 ∨
      G.card ≤ W.card + (shatteredPairs (project v G)).card) := by
  let P := project v G
  have he : P.card = G.card := ac_project hac v
  have hvc : P.vcDim ≤ 2 := project_vc hv v
  refine ⟨he.symm, ?_⟩
  by_cases hfull : P.card = P.shatterer.card
  · exact Or.inl (cube_chain hfull (no_long_chain hac v))
  · right
    have hlt : P.card < P.shatterer.card := lt_of_le_of_ne (card_le_card_shatterer _) hfull
    have hsub : P.shatterer ⊆ insert ∅ (W.image (fun i => ({i} : Finset α))) ∪ shatteredPairs P := by
      intro S hS
      have hsh := mem_shatterer.mp hS
      have hc := hsh.card_le_vcDim.trans hvc
      by_cases hh : S.card = 2
      · exact mem_union_right _ (mem_filter.mpr ⟨hS, hh⟩)
      apply mem_union_left
      rcases S.eq_empty_or_nonempty with rfl | hn
      · exact mem_insert_self _ _
      have := card_pos.mpr hn
      obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      obtain ⟨B, hB, hBi⟩ := hsh.exists_superset
      exact mem_insert_of_mem (mem_image_of_mem _ (hu (in_used hB (singleton_subset_iff.mp hBi))))
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h1 := (card_insert_le (∅ : Finset α) (W.image (fun i => ({i} : Finset α)))).trans
      (Nat.add_le_add_right card_image_le 1)
    have hleP : P.shatterer.card ≤ W.card + (shatteredPairs P).card + 1 := by
      calc P.shatterer.card
          ≤ (insert (∅ : Finset α) (W.image (fun i => ({i} : Finset α)))).card +
              (shatteredPairs P).card := h
        _ ≤ (W.card + 1) + (shatteredPairs P).card := Nat.add_le_add_right h1 _
        _ = W.card + (shatteredPairs P).card + 1 := by omega
    have hlt' : G.card < P.shatterer.card := he ▸ hlt
    change G.card ≤ W.card + (shatteredPairs P).card
    omega

/-- For any gap-one VC-two antichain with sizes ≥ 3 and any nonedge `u ≁ v`,
either `v` can be deleted (`|F_v| ≤ |nbr v F|`), or every non-deletable pair
satisfies the universal shattered-pair deficit bound on `F_u`. -/
theorem nonedge_shattered_deficit [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hne : u ≠ v) (hn : v ∉ nbr u F) :
    let W := ((usedPoints F).erase u).erase v
    let A := F.memberSubfamily u
    let P := project v (F.nonMemberSubfamily u)
    (F.memberSubfamily v).card ≤ (nbr v F).card ∨
    ((shadow 2 A \ shatteredPairs P).card + (nbr u F).card + (nbr v F).card ≤ A.card + W.card + 1 ∧
     (shatteredPairs A).card + (nbr u F).card + (nbr v F).card ≤ A.card + W.card + 1) := by
  intro W A P
  let G := F.nonMemberSubfamily u
  have hGu : usedPoints P ⊆ W := by
    unfold P; rw [project_support]; exact erase_subset_erase v (omit_used F u)
  obtain ⟨_, hcase⟩ := project_pair_budget_gen
    (hac.subfamily (omit_sub F u)) (subfamily_vc hv (omit_sub F u)) hGu
  rcases hcase with hvc1 | hbud
  · left
    have hsubB : F.memberSubfamily v ⊆ P := by
      intro S hS
      obtain ⟨hSF, hnv⟩ := mem_memberSubfamily.mp hS
      have hnu : u ∉ insert v S := fun huS => by
        rcases mem_insert.mp huS with rfl | huS'
        · exact hne rfl
        · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS', mem_insert_self _ _⟩)
      exact mem_project.mpr ⟨hnv, Or.inr (mem_nonMemberSubfamily.mpr ⟨hSF, hnu⟩)⟩
    have hBvc : (F.memberSubfamily v).vcDim ≤ 1 := subfamily_vc hvc1 hsubB
    rcases (F.memberSubfamily v).eq_empty_or_nonempty with he | hBne
    · simp [he]
    · have hgap1 : NoGap 1 (F.memberSubfamily v) := fun S μ h => by
        have := card_pos.mpr h.1; have := h.2.1; omega
      have hle := (noGap_shadow (by decide) hBne (link_ac hac v) hBvc (link_min hl v) hgap1).1
      rw [singletons, link_support] at hle
      exact hle
  · right
    let H := shadow 2 (cut u v F)
    have hPH : shatteredPairs P ⊆ H := by
      intro E hE
      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
      obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hS
      exact mem_shadow.mpr ⟨hEc, _, mem_image_of_mem _ (omit_project F u hB), hSE⟩
    have hAH : shadow 2 A ⊆ H := shadow_mono (nonedge_section hne hn)
    have hdisj1 : Disjoint (shadow 2 A \ shatteredPairs P) (shatteredPairs P) :=
      disjoint_sdiff_self_left
    have hH1 : ((shadow 2 A \ shatteredPairs P) ∪ shatteredPairs P).card ≤ H.card :=
      card_le_card (union_subset (sdiff_subset.trans hAH) hPH)
    rw [card_union_of_disjoint hdisj1] at hH1
    have hcnt := nonedge_pair_count hne hn
    have hAG : A.card + G.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have hmain : (shadow 2 A \ shatteredPairs P).card + (nbr u F).card + (nbr v F).card ≤
        A.card + W.card + 1 := by
      change G.card ≤ W.card + (shatteredPairs P).card at hbud
      change (nbr u F).card + (nbr v F).card + H.card = (shadow 2 F).card at hcnt
      omega
    have hshA_sub : shatteredPairs A ⊆ shadow 2 A \ shatteredPairs P := by
      intro E hE
      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
      refine mem_sdiff.mpr ⟨?_, fun hEP => no_common_trace hv hEc (mem_shatterer.mp hsh)
        (project_shat (mem_shatterer.mp (mem_filter.mp hEP).1)).2⟩
      obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
      exact mem_shadow.mpr ⟨hEc, S, hS, hSE⟩
    have hle := card_le_card hshA_sub
    exact ⟨hmain, by omega⟩

/-- On `Q.powersetCard r \ {X}` (`r ≥ 3`, `|Q| = r + 2`), every nonempty trace on a triple
`T ⊆ Q` is realized unless `(Q \ X ⊆ T ∧ S = T \ (Q \ X))` or `(r = 3 ∧ T = X ∧ S = X)`. -/
private theorem layer_minus_one_trace (hr : 3 ≤ r) (hq : Q.card = r + 2)
    (hX : X ∈ Q.powersetCard r) (hTQ : T ⊆ Q) (hTc : T.card = 3)
    {S : Finset α} (hST : S ⊆ T) (hSne : S.Nonempty)
    (hnot1 : ¬ (Q \ X ⊆ T ∧ S = T \ (Q \ X)))
    (hnot2 : ¬ (r = 3 ∧ T = X ∧ S = X)) :
    ∃ Y ∈ Q.powersetCard r \ {X}, T ∩ Y = S := by
  obtain ⟨hXQ, hXc⟩ := mem_powersetCard.mp hX
  have hSc_pos : 1 ≤ S.card := card_pos.mpr hSne
  have hSc_le : S.card ≤ 3 := hTc ▸ card_le_card hST
  have hQT : (Q \ T).card = r - 1 := by rw [card_sdiff_of_subset hTQ, hq, hTc]; omega
  have hmatch (R : Finset α) (hR : R ⊆ Q \ T) : T ∩ (S ∪ R) = S := by
    ext i; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hiT, hiS | hiR⟩
      · exact hiS
      · exact ((mem_sdiff.mp (hR hiR)).2 hiT).elim
    · intro hiS; exact ⟨hST hiS, Or.inl hiS⟩
  have hmem_pow (R : Finset α) (hR : R ⊆ Q \ T) (hRc : R.card = r - S.card) :
      S ∪ R ∈ Q.powersetCard r := by
    have hdisj : Disjoint S R := disjoint_left.mpr fun i hiS hiR =>
      (mem_sdiff.mp (hR hiR)).2 (hST hiS)
    exact mem_powersetCard.mpr ⟨union_subset (hST.trans hTQ) (hR.trans sdiff_subset), by
      rw [card_union_of_disjoint hdisj, hRc]; omega⟩
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · refine ⟨S ∪ (Q \ T), mem_sdiff.mpr ⟨hmem_pow (Q \ T) Subset.rfl (by omega), ?_⟩,
      hmatch (Q \ T) Subset.rfl⟩
    intro heq
    have hYX : S ∪ (Q \ T) = X := mem_singleton.mp heq
    have hMX : Q \ X = T \ S := by
      ext i; simp only [← hYX, mem_sdiff, mem_union]
      have := @hTQ i; have := @hST i; tauto
    apply hnot1
    refine ⟨hMX ▸ sdiff_subset, ?_⟩
    ext i; simp only [hMX, mem_sdiff]
    have := @hST i; tauto
  · have hcard : ((Q \ T).powersetCard (r - 2)).card = r - 1 := by
      rw [card_powersetCard, hQT,
        ← Nat.choose_symm (by omega : r - 2 ≤ r - 1),
        show r - 1 - (r - 2) = 1 by omega, Nat.choose_one_right]
    have htwo : 2 ≤ ((Q \ T).powersetCard (r - 2)).card := by omega
    have h1lt : 1 < ((Q \ T).powersetCard (r - 2)).card := by linarith
    obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp h1lt
    have hmk_ne (h1X : S ∪ R1 = X) (h2X : S ∪ R2 = X) : False := hne (by
      have h1' := (mem_powersetCard.mp hR1).1
      have h2' := (mem_powersetCard.mp hR2).1
      ext i
      have hi := Finset.ext_iff.mp (h1X.trans h2X.symm) i
      simp only [mem_union] at hi
      constructor
      · intro hr1
        exact (hi.mp (Or.inr hr1)).resolve_left fun hiS => (mem_sdiff.mp (h1' hr1)).2 (hST hiS)
      · intro hr2
        exact (hi.mpr (Or.inr hr2)).resolve_left fun hiS => (mem_sdiff.mp (h2' hr2)).2 (hST hiS))
    by_cases h1X : S ∪ R1 = X
    · exact ⟨S ∪ R2, mem_sdiff.mpr ⟨hmem_pow R2 (mem_powersetCard.mp hR2).1
        (by rw [(mem_powersetCard.mp hR2).2, h2]), fun h => hmk_ne h1X (mem_singleton.mp h)⟩,
        hmatch R2 (mem_powersetCard.mp hR2).1⟩
    · exact ⟨S ∪ R1, mem_sdiff.mpr ⟨hmem_pow R1 (mem_powersetCard.mp hR1).1
        (by rw [(mem_powersetCard.mp hR1).2, h2]), fun h => h1X (mem_singleton.mp h)⟩,
        hmatch R1 (mem_powersetCard.mp hR1).1⟩
  · have hSTeq : S = T := eq_of_subset_of_card_le hST (by omega)
    rw [hSTeq] at hnot2 ⊢
    by_cases hr3 : r = 3
    · subst hr3
      refine ⟨T, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hTQ, hTc⟩, fun h =>
        hnot2 ⟨rfl, mem_singleton.mp h, mem_singleton.mp h⟩⟩, inter_self _⟩
    · have hr4 : 4 ≤ r := by omega
      have hcard : 2 ≤ ((Q \ T).powersetCard (r - 3)).card := by
        rw [card_powersetCard, hQT]
        have heq : (r - 1).choose (r - 3) = (r - 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : r - 3 ≤ r - 1)]
          congr 1; omega
        rw [heq]
        calc 2 ≤ (3 : ℕ).choose 2 := by decide
          _ ≤ (r - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h1lt : 1 < ((Q \ T).powersetCard (r - 3)).card := by linarith
      obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp h1lt
      have hmk_ne (h1X : T ∪ R1 = X) (h2X : T ∪ R2 = X) : False := hne (by
        have h1' := (mem_powersetCard.mp hR1).1
        have h2' := (mem_powersetCard.mp hR2).1
        ext i
        have hi := Finset.ext_iff.mp (h1X.trans h2X.symm) i
        simp only [mem_union] at hi
        constructor
        · intro hr1
          exact (hi.mp (Or.inr hr1)).resolve_left fun hiT => (mem_sdiff.mp (h1' hr1)).2 hiT
        · intro hr2
          exact (hi.mpr (Or.inr hr2)).resolve_left fun hiT => (mem_sdiff.mp (h2' hr2)).2 hiT)
      by_cases h1X : T ∪ R1 = X
      · exact ⟨T ∪ R2, mem_sdiff.mpr ⟨hSTeq ▸ hmem_pow R2 (mem_powersetCard.mp hR2).1
          (by rw [(mem_powersetCard.mp hR2).2, h3]), fun h => hmk_ne h1X (mem_singleton.mp h)⟩,
          hSTeq ▸ hmatch R2 (mem_powersetCard.mp hR2).1⟩
      · exact ⟨T ∪ R1, mem_sdiff.mpr ⟨hSTeq ▸ hmem_pow R1 (mem_powersetCard.mp hR1).1
          (by rw [(mem_powersetCard.mp hR1).2, h3]), fun h => h1X (mem_singleton.mp h)⟩,
          hSTeq ▸ hmatch R1 (mem_powersetCard.mp hR1).1⟩

private theorem layer_minus_one_shadow (hr : 3 ≤ r) (hq : Q.card = r + 2)
    (hX : X ∈ Q.powersetCard r) :
    shadow 2 (Q.powersetCard r \ {X}) = Q.powersetCard 2 := by
  obtain ⟨hXQ, hXc⟩ := mem_powersetCard.mp hX
  ext E
  rw [mem_shadow, mem_powersetCard]
  constructor
  · rintro ⟨hEc, Y, hY, hEY⟩
    exact ⟨hEY.trans (mem_powersetCard.mp (mem_sdiff.mp hY).1).1, hEc⟩
  · rintro ⟨hEQ, hEc⟩
    have hQE : (Q \ E).card = r := by rw [card_sdiff_of_subset hEQ, hq, hEc]; omega
    have hcard : 2 ≤ ((Q \ E).powersetCard (r - 2)).card := by
      rw [card_powersetCard, hQE]
      have heq : r.choose (r - 2) = r.choose 2 := by
        rw [← Nat.choose_symm (by omega : r - 2 ≤ r)]
        congr 1; omega
      rw [heq]
      calc 2 ≤ (3 : ℕ).choose 2 := by decide
        _ ≤ r.choose 2 := Nat.choose_le_choose 2 hr
    have h1lt : 1 < ((Q \ E).powersetCard (r - 2)).card := by linarith
    obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp h1lt
    have hmk (R : Finset α) (hR : R ∈ (Q \ E).powersetCard (r - 2)) :
        E ∪ R ∈ Q.powersetCard r ∧ E ⊆ E ∪ R := by
      obtain ⟨hRQ, hRc⟩ := mem_powersetCard.mp hR
      have hdisj : Disjoint E R := disjoint_left.mpr fun i hiE hiR =>
        (mem_sdiff.mp (hRQ hiR)).2 hiE
      exact ⟨mem_powersetCard.mpr ⟨union_subset hEQ (hRQ.trans sdiff_subset), by
        rw [card_union_of_disjoint hdisj, hEc, hRc]; omega⟩, subset_union_left⟩
    have hmk_ne (h1X : E ∪ R1 = X) (h2X : E ∪ R2 = X) : False := hne (by
      have h1' := (mem_powersetCard.mp hR1).1
      have h2' := (mem_powersetCard.mp hR2).1
      ext i
      have hi := Finset.ext_iff.mp (h1X.trans h2X.symm) i
      simp only [mem_union] at hi
      constructor
      · intro hr1
        exact (hi.mp (Or.inr hr1)).resolve_left fun hiE => (mem_sdiff.mp (h1' hr1)).2 hiE
      · intro hr2
        exact (hi.mpr (Or.inr hr2)).resolve_left fun hiE => (mem_sdiff.mp (h2' hr2)).2 hiE)
    by_cases h1X : E ∪ R1 = X
    · exact ⟨hEc, E ∪ R2, mem_sdiff.mpr ⟨(hmk R2 hR2).1, fun h => hmk_ne h1X (mem_singleton.mp h)⟩,
        (hmk R2 hR2).2⟩
    · exact ⟨hEc, E ∪ R1, mem_sdiff.mpr ⟨(hmk R1 hR1).1, fun h => h1X (mem_singleton.mp h)⟩,
        (hmk R1 hR1).2⟩

/-- Deleting a support point `u` from a gap-one VC-two antichain with sizes ≥ 3
cannot land on `Q.powersetCard r \ {X}` (`r ≥ 3`, `|Q| = r + 2`) if `u` misses
any neighbor in `Q`. -/
theorem no_deletable_into_layer_minus_one [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hr : 3 ≤ r) (hq : Q.card = r + 2) (hX : X ∈ Q.powersetCard r)
    (hu_used : u ∈ usedPoints F) (hu_out : u ∉ Q)
    (hGeq : F.nonMemberSubfamily u = Q.powersetCard r \ {X})
    (hdel : (F.memberSubfamily u).card ≤ (nbr u F).card)
    (hvQ : v ∈ Q) : v ∈ nbr u F := by
  by_contra hnv
  let G := F.nonMemberSubfamily u
  let A := F.memberSubfamily u
  obtain ⟨hXQ, hXc⟩ := mem_powersetCard.mp hX
  let M := Q \ X
  have hMc : M.card = 2 := by rw [card_sdiff_of_subset hXQ, hq, hXc]; omega
  have hGne : G.Nonempty := by
    have hc : G.card = Q.card.choose r - 1 := by
      rw [show G = Q.powersetCard r \ {X} from hGeq,
        card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_powersetCard, card_singleton]
    have hpos : 2 ≤ Q.card.choose r := by
      rw [hq, ← Nat.choose_symm (by omega : r ≤ r + 2), show r + 2 - r = 2 by omega]
      calc 2 ≤ (5 : ℕ).choose 2 := by decide
        _ ≤ (r + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    exact card_pos.mp (by omega)
  have hnu_ge : 3 ≤ (nbr u F).card := near_degree hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
  have hrows : (nbr u F).card ≤ A.card := near_rows hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
  have hAeq : A.card = (nbr u F).card := le_antisymm hdel hrows
  have hA3 : 3 ≤ A.card := by omega
  have hH2G : shadow 2 G = Q.powersetCard 2 := by
    rw [show G = Q.powersetCard r \ {X} from hGeq]
    exact layer_minus_one_shadow hr hq hX
  -- Every pair in shadow 2 A must lie in shadow 2 G = Q.powersetCard 2, hence usedPoints A ⊆ Q.
  have hAQ : usedPoints A ⊆ Q := by
    have hcnt := pair_count u F
    have hAG : A.card + G.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have hGcard : (shadow 2 G).card = G.card + 1 := by
      rw [hH2G, show G = Q.powersetCard r \ {X} from hGeq,
        card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_powersetCard, card_powersetCard,
        card_singleton, hq]
      have heq : (r + 2).choose r = (r + 2).choose 2 := by
        rw [← Nat.choose_symm (by omega : r ≤ r + 2)]; congr 1; omega
      have hpos : 1 ≤ (r + 2).choose 2 := Nat.choose_pos (by omega)
      omega
    have hH2proj : shadow 2 G ∪ shadow 2 A ⊆ shadow 2 (project u F) :=
      union_subset (shadow_mono (omit_project F u))
        (shadow_mono (fun B hB => mem_project.mpr ⟨(mem_memberSubfamily.mp hB).2,
          Or.inr (mem_memberSubfamily.mp hB).1⟩))
    have hsub_sh : shadow 2 A ⊆ Q.powersetCard 2 := by
      intro E hE
      by_contra hEnot
      have hlt : (shadow 2 G).card + 1 ≤ (shadow 2 G ∪ shadow 2 A).card := by
        have hsub' : insert E (shadow 2 G) ⊆ shadow 2 G ∪ shadow 2 A :=
          insert_subset_iff.mpr ⟨mem_union_right _ hE, subset_union_left⟩
        have hc := card_le_card hsub'
        rw [card_insert_of_notMem (hH2G.symm ▸ hEnot)] at hc
        exact hc
      have := card_le_card hH2proj
      change (nbr u F).card + (shadow 2 (project u F)).card = (shadow 2 F).card at hcnt
      omega
    intro i hi
    obtain ⟨B, hB, hiB⟩ := mem_used.mp hi
    obtain ⟨E, hEi, hEB, hEc⟩ := exists_subsuperset_card_eq (n := 2)
      (singleton_subset_iff.mpr hiB) (by simp) (link_min hl u B hB)
    have hEQ := (mem_powersetCard.mp (hsub_sh (mem_shadow.mpr ⟨hEc, B, hB, hEB⟩))).1
    exact hEQ (hEi (mem_singleton_self i))
  have hno_v : ∀ B ∈ A, v ∉ B := fun B hB hvB => hnv (mem_nbr.mpr
    ⟨fun e => hu_out (e ▸ hvQ), insert u B, (mem_memberSubfamily.mp hB).1,
      mem_insert_self _ _, mem_insert_of_mem hvB⟩)
  -- Helper: shatter a triple T ⊆ Q using G plus one witness for ∅ in A.
  have shatter_triple_of_avoid (B : Finset α) (hB : B ∈ A) {T : Finset α}
      (hTQ : T ⊆ Q) (hTc : T.card = 3) (hdisj : Disjoint B T)
      (hnotM : ¬ (M ⊆ T)) (hnotX : ¬ (r = 3 ∧ T = X)) : False := by
    have hsh : F.Shatters T := by
      intro S hST
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · refine ⟨insert u B, (mem_memberSubfamily.mp hB).1, ?_⟩
        rw [inter_insert_of_notMem (fun huT => hu_out (hTQ huT)),
          inter_comm, disjoint_iff_inter_eq_empty.mp hdisj]
      · obtain ⟨Y, hY, hYT⟩ := layer_minus_one_trace hr hq hX hTQ hTc hST hSne
          (fun ⟨hMT, _⟩ => hnotM hMT) (fun ⟨hr3, hTX, _⟩ => hnotX ⟨hr3, hTX⟩)
        exact ⟨Y, (omit_sub F u) (hGeq.symm ▸ hY), hYT⟩
    have := hsh.card_le_vcDim.trans hv
    omega
  -- Every B ∈ A satisfies B = X ∨ B.card ≤ r - 1.
  have hBsize (B : Finset α) (hB : B ∈ A) : B = X ∨ B.card ≤ r - 1 := by
    by_contra! h
    obtain ⟨hneX, hge⟩ := h
    have hBQ : B ⊆ Q := (in_used hB).trans hAQ
    obtain ⟨Y, hYB, hYc⟩ := exists_subset_card_eq hge
    have hmem : ∃ Z ∈ Q.powersetCard r \ {X}, Z ⊆ B := by
      by_cases hBr : B.card = r
      · exact ⟨B, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hBQ, hBr⟩,
          fun he => hneX (mem_singleton.mp he)⟩, Subset.rfl⟩
      · have hcard : 2 ≤ (B.powersetCard r).card := by
          rw [card_powersetCard]
          calc 2 ≤ (r + 1).choose r := by
                rw [← Nat.choose_symm (by omega : r ≤ r + 1),
                  show r + 1 - r = 1 by omega, Nat.choose_one_right]; omega
            _ ≤ B.card.choose r := Nat.choose_le_choose r (by omega)
        obtain ⟨Z1, hZ1, Z2, hZ2, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard)
        by_cases h1 : Z1 = X
        · exact ⟨Z2, mem_sdiff.mpr ⟨mem_powersetCard.mpr
            ⟨(mem_powersetCard.mp hZ2).1.trans hBQ, (mem_powersetCard.mp hZ2).2⟩,
            fun he => hne (h1.trans (mem_singleton.mp he).symm)⟩,
            (mem_powersetCard.mp hZ2).1⟩
        · exact ⟨Z1, mem_sdiff.mpr ⟨mem_powersetCard.mpr
            ⟨(mem_powersetCard.mp hZ1).1.trans hBQ, (mem_powersetCard.mp hZ1).2⟩,
            fun he => h1 (mem_singleton.mp he)⟩,
            (mem_powersetCard.mp hZ1).1⟩
    obtain ⟨Z, hZ, hZB⟩ := hmem
    have hZF : Z ∈ F := omit_sub F u (hGeq.symm ▸ hZ)
    have hBF : insert u B ∈ F := (mem_memberSubfamily.mp hB).1
    have he := hac Z hZF (insert u B) hBF (hZB.trans (subset_insert _ _))
    exact hu_out (hBQ (hZB (he.symm ▸ mem_insert_self _ _)))
  -- Helper: given B ∈ A with B.card ≤ r - 1, B meeting M, and B ≠ M, shatter a triple in Q \ B.
  have kill_hit_M (B : Finset α) (hB : B ∈ A) (hBle : B.card ≤ r - 1)
      (hmeet : (B ∩ M).Nonempty) (hneM : B ≠ M) : False := by
    have hBQ : B ⊆ Q := (in_used hB).trans hAQ
    have hQB3 : 3 ≤ (Q \ B).card := by rw [card_sdiff_of_subset hBQ, hq]; omega
    have hMnot : ¬ (M ⊆ Q \ B) := fun hsub => by
      obtain ⟨m, hm⟩ := hmeet
      exact (mem_sdiff.mp (hsub (mem_inter.mp hm).2)).2 (mem_inter.mp hm).1
    obtain ⟨T, hTQB, hTc⟩ := exists_subset_card_eq hQB3
    have hdisj : Disjoint B T := disjoint_left.mpr fun i hiB hiT =>
      (mem_sdiff.mp (hTQB hiT)).2 hiB
    have hnotM : ¬ (M ⊆ T) := fun hMT => hMnot (hMT.trans hTQB)
    have hnotX : ¬ (r = 3 ∧ T = X) := by
      rintro ⟨rfl, hTX⟩
      have hBc : B.card = 2 := by have := link_min hl u B hB; omega
      have hBX : Disjoint B X := hTX ▸ hdisj
      have hBM : B ⊆ M := fun i hiB =>
        mem_sdiff.mpr ⟨hBQ hiB, fun hiX => disjoint_left.mp hBX hiB hiX⟩
      exact hneM (eq_of_subset_of_card_le hBM (by rw [hMc, hBc]))
    exact shatter_triple_of_avoid B hB (hTQB.trans sdiff_subset) hTc hdisj hnotM hnotX
  -- Split on whether X ∈ A.
  by_cases hXA : X ∈ A
  · have hvM : v ∈ M := mem_sdiff.mpr ⟨hvQ, hno_v X hXA⟩
    obtain ⟨B, hB⟩ := card_pos.mp (show 0 < (A.erase X).card by
      rw [card_erase_of_mem hXA]; omega)
    obtain ⟨hneX, hBA⟩ := mem_erase.mp hB
    have hBle : B.card ≤ r - 1 := (hBsize B hBA).resolve_left hneX
    have hBnotX : ¬ (B ⊆ X) := fun hsub => hneX (link_ac hac u B hBA X hXA hsub)
    obtain ⟨m, hmB, hmnotX⟩ := not_subset.mp hBnotX
    have hmM : m ∈ M := mem_sdiff.mpr ⟨((in_used hBA).trans hAQ) hmB, hmnotX⟩
    have hneM : B ≠ M := fun he => hno_v B hBA (he.symm ▸ hvM)
    exact kill_hit_M B hBA hBle ⟨m, mem_inter.mpr ⟨hmB, hmM⟩⟩ hneM
  · by_cases hhit : ∃ B ∈ A, (B ∩ M).Nonempty ∧ B ≠ M
    · obtain ⟨B, hB, hmeet, hneM⟩ := hhit
      exact kill_hit_M B hB ((hBsize B hB).resolve_left fun he => hXA (he ▸ hB)) hmeet hneM
    · push Not at hhit
      let A' := A.erase M
      have hA'2 : 2 ≤ A'.card := by
        unfold A'
        by_cases hMA : M ∈ A
        · rw [card_erase_of_mem hMA]; omega
        · rw [erase_eq_of_notMem hMA]; omega
      obtain ⟨B1, hB1, B2, hB2, hne12⟩ := one_lt_card.mp (show 1 < A'.card by omega)
      have hB1A : B1 ∈ A := mem_of_mem_erase hB1
      have hB2A : B2 ∈ A := mem_of_mem_erase hB2
      have hsubX (B : Finset α) (hB : B ∈ A') : B ⊆ X := by
        have hBA := mem_of_mem_erase hB
        have hBQ : B ⊆ Q := (in_used hBA).trans hAQ
        have hdis : B ∩ M = ∅ := by
          by_contra hne
          exact (mem_erase.mp hB).1 (hhit B hBA (nonempty_iff_ne_empty.mpr hne))
        intro i hiB
        by_contra hinX
        have hiM : i ∈ M := mem_sdiff.mpr ⟨hBQ hiB, hinX⟩
        have : i ∈ B ∩ M := mem_inter.mpr ⟨hiB, hiM⟩
        simp [hdis] at this
      have h1X : B1 ⊆ X := hsubX B1 hB1
      have h2X : B2 ⊆ X := hsubX B2 hB2
      have hnot12 : ¬ (B1 ⊆ B2) := fun hsub => hne12 (link_ac hac u B1 hB1A B2 hB2A hsub)
      obtain ⟨x, hx1, hxn2⟩ := not_subset.mp hnot12
      have hxX : x ∈ X := h1X hx1
      have hxnotM : x ∉ M := fun h => (mem_sdiff.mp h).2 hxX
      let T0 := insert x M
      have hT0Q : T0 ⊆ Q := insert_subset_iff.mpr ⟨hXQ hxX, sdiff_subset⟩
      have hT0c : T0.card = 3 := by rw [card_insert_of_notMem hxnotM, hMc]
      have hsh : F.Shatters T0 := by
        intro S hST
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · refine ⟨insert u B2, (mem_memberSubfamily.mp hB2A).1, ?_⟩
          rw [inter_insert_of_notMem (fun huT => hu_out (hT0Q huT))]
          ext i; simp only [mem_inter, T0, mem_insert, notMem_empty, iff_false]
          rintro ⟨rfl | hiM, hi2⟩
          · exact hxn2 hi2
          · exact (mem_sdiff.mp hiM).2 (h2X hi2)
        · by_cases hS1 : S = {x}
          · subst hS1
            refine ⟨insert u B1, (mem_memberSubfamily.mp hB1A).1, ?_⟩
            rw [inter_insert_of_notMem (fun huT => hu_out (hT0Q huT))]
            ext i; simp only [mem_inter, T0, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | hiM, hi1⟩
              · rfl
              · exact ((mem_sdiff.mp hiM).2 (h1X hi1)).elim
            · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
          · have hnot1 : ¬ (Q \ X ⊆ T0 ∧ S = T0 \ (Q \ X)) := by
              rintro ⟨_, hSeq⟩
              apply hS1
              rw [hSeq]; change insert x M \ M = {x}
              ext i; simp only [mem_sdiff, mem_insert, mem_singleton]
              exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ hxnotM⟩⟩
            have hnot2 : ¬ (r = 3 ∧ T0 = X ∧ S = X) := by
              rintro ⟨_, hTX, _⟩
              obtain ⟨m, hm⟩ := card_pos.mp (show 0 < M.card by omega)
              exact (mem_sdiff.mp hm).2 (hTX ▸ mem_insert_of_mem hm)
            obtain ⟨Y, hY, hYT⟩ := layer_minus_one_trace hr hq hX hT0Q hT0c hST hSne hnot1 hnot2
            exact ⟨Y, omit_sub F u (hGeq.symm ▸ hY), hYT⟩
      have := hsh.card_le_vcDim.trans hv
      omega

end VCShadow.Sections
#print axioms VCShadow.Sections.shadow_two_ge_card_of_large_one
#print axioms VCShadow.Sections.nonedge_shattered_deficit
#print axioms VCShadow.Sections.no_deletable_into_layer_minus_one
