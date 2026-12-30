import LinkBudget

/-!
# No deletable attachment into a complete layer or layer-minus-one

Strengthens `LinkBudget.no_deletable_into_layer_minus_one` by removing the
non-neighbor hypothesis: a support point `u` of a gap-one VC-two antichain
with all member sizes at least 3 cannot be deletable (`|F_u| ≤ |nbr u F|`)
whenever `F.nonMemberSubfamily u` is either a complete layer `Layer 2` or
`Q.powersetCard r \ {X}` with `3 ≤ r`, `Q.card = r + 2`, `X ∈ Q.powersetCard r`.
-/
namespace VCShadow.Sections
open Finset

private theorem layer_minus_one_trace' {α : Type*} [DecidableEq α]
    {Q X T : Finset α} {r : ℕ} (hr : 3 ≤ r) (hq : Q.card = r + 2)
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
    have h1lt : 1 < ((Q \ T).powersetCard (r - 2)).card := by omega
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
    · have hcard : 2 ≤ ((Q \ T).powersetCard (r - 3)).card := by
        rw [card_powersetCard, hQT]
        have heq : (r - 1).choose (r - 3) = (r - 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : r - 3 ≤ r - 1)]
          congr 1; omega
        rw [heq]
        calc 2 ≤ (3 : ℕ).choose 2 := by decide
          _ ≤ (r - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard)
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

private theorem layer_minus_one_shadow' {α : Type*} [DecidableEq α]
    {Q X : Finset α} {r : ℕ} (hr : 3 ≤ r) (hq : Q.card = r + 2)
    (_hX : X ∈ Q.powersetCard r) :
    shadow 2 (Q.powersetCard r \ {X}) = Q.powersetCard 2 := by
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
    obtain ⟨R1, hR1, R2, hR2, hne⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard)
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

theorem no_deletable_into_layer_minus_one_any {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {Q X : Finset α} {u : α} {r : ℕ}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hr : 3 ≤ r) (hq : Q.card = r + 2) (hX : X ∈ Q.powersetCard r)
    (hu_used : u ∈ usedPoints F) (hu_out : u ∉ Q)
    (hGeq : F.nonMemberSubfamily u = Q.powersetCard r \ {X})
    (hdel : (F.memberSubfamily u).card ≤ (nbr u F).card) : False := by
  let G := F.nonMemberSubfamily u
  let A := F.memberSubfamily u
  have hQ_sub : Q ⊆ nbr u F := fun v hvQ =>
    no_deletable_into_layer_minus_one hac hv hl hgap hr hq hX hu_used hu_out hGeq hdel hvQ
  obtain ⟨hXQ, hXc⟩ := mem_powersetCard.mp hX
  let M := Q \ X
  have hMc : M.card = 2 := by rw [card_sdiff_of_subset hXQ, hq, hXc]; omega
  have hH2G : shadow 2 G = Q.powersetCard 2 := by
    rw [show G = Q.powersetCard r \ {X} from hGeq]
    exact layer_minus_one_shadow' hr hq hX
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
      have hle_p := card_le_card hH2proj
      have hrows : (nbr u F).card ≤ A.card := by
        have hGne : G.Nonempty := by
          have hc : G.card = Q.card.choose r - 1 := by
            rw [show G = Q.powersetCard r \ {X} from hGeq,
              card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_powersetCard, card_singleton]
          have hpos : 2 ≤ Q.card.choose r := by
            rw [hq, ← Nat.choose_symm (by omega : r ≤ r + 2), show r + 2 - r = 2 by omega]
            calc 2 ≤ (5 : ℕ).choose 2 := by decide
              _ ≤ (r + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
          exact card_pos.mp (by omega)
        exact near_rows hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
      change (nbr u F).card + (shadow 2 (project u F)).card = (shadow 2 F).card at hcnt
      change A.card ≤ (nbr u F).card at hdel
      omega
    intro i hi
    obtain ⟨B, hB, hiB⟩ := mem_used.mp hi
    obtain ⟨E, hEi, hEB, hEc⟩ := exists_subsuperset_card_eq (n := 2)
      (singleton_subset_iff.mpr hiB) (by simp) (link_min hl u B hB)
    exact (mem_powersetCard.mp (hsub_sh (mem_shadow.mpr ⟨hEc, B, hB, hEB⟩))).1
      (hEi (mem_singleton_self i))
  have hGne : G.Nonempty := by
    have hc : G.card = Q.card.choose r - 1 := by
      rw [show G = Q.powersetCard r \ {X} from hGeq,
        card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_powersetCard, card_singleton]
    have hpos : 2 ≤ Q.card.choose r := by
      rw [hq, ← Nat.choose_symm (by omega : r ≤ r + 2), show r + 2 - r = 2 by omega]
      calc 2 ≤ (5 : ℕ).choose 2 := by decide
        _ ≤ (r + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    exact card_pos.mp (by omega)
  have hrows : (nbr u F).card ≤ A.card := near_rows hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
  have hA5 : 5 ≤ A.card := by have := card_le_card hQ_sub; omega
  have shatter_triple_of_avoid (B : Finset α) (hB : B ∈ A) {T : Finset α}
      (hTQ : T ⊆ Q) (hTc : T.card = 3) (hdisj : Disjoint B T)
      (hnotM : ¬ (M ⊆ T)) (hnotX : ¬ (r = 3 ∧ T = X)) : False := by
    have hsh : F.Shatters T := by
      intro S hST
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · refine ⟨insert u B, (mem_memberSubfamily.mp hB).1, ?_⟩
        rw [inter_insert_of_notMem (fun huT => hu_out (hTQ huT)),
          inter_comm, disjoint_iff_inter_eq_empty.mp hdisj]
      · obtain ⟨Y, hY, hYT⟩ := layer_minus_one_trace' hr hq hX hTQ hTc hST hSne
          (fun ⟨hMT, _⟩ => hnotM hMT) (fun ⟨hr3, hTX, _⟩ => hnotX ⟨hr3, hTX⟩)
        exact ⟨Y, (omit_sub F u) (hGeq.symm ▸ hY), hYT⟩
    have := hsh.card_le_vcDim.trans hv
    omega
  have hBsize (B : Finset α) (hB : B ∈ A) : B = X ∨ B.card ≤ r - 1 := by
    by_contra! h
    obtain ⟨hneX, hge⟩ := h
    have hBQ : B ⊆ Q := (in_used hB).trans hAQ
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
  by_cases hXA : X ∈ A
  · have hcard : 0 < ((A.erase X).erase M).card := by
      have h1 : (A.erase X).card = A.card - 1 := card_erase_of_mem hXA
      by_cases hMA : M ∈ A.erase X
      · rw [card_erase_of_mem hMA]; omega
      · rw [erase_eq_of_notMem hMA]; omega
    obtain ⟨B, hB⟩ := card_pos.mp hcard
    have hneM : B ≠ M := (mem_erase.mp hB).1
    have hneX : B ≠ X := (mem_erase.mp (mem_erase.mp hB).2).1
    have hBA : B ∈ A := (mem_erase.mp (mem_erase.mp hB).2).2
    have hBle : B.card ≤ r - 1 := (hBsize B hBA).resolve_left hneX
    have hBnotX : ¬ (B ⊆ X) := fun hsub => hneX (link_ac hac u B hBA X hXA hsub)
    obtain ⟨m, hmB, hmnotX⟩ := not_subset.mp hBnotX
    have hmM : m ∈ M := mem_sdiff.mpr ⟨((in_used hBA).trans hAQ) hmB, hmnotX⟩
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
            obtain ⟨Y, hY, hYT⟩ := layer_minus_one_trace' hr hq hX hT0Q hT0c hST hSne hnot1 hnot2
            exact ⟨Y, omit_sub F u (hGeq.symm ▸ hY), hYT⟩
      have := hsh.card_le_vcDim.trans hv
      omega

private theorem no_deletable_into_layer {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {u : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu_used : u ∈ usedPoints F)
    (hG : Layer 2 (F.nonMemberSubfamily u))
    (hdel : (F.memberSubfamily u).card ≤ (nbr u F).card) : False := by
  obtain ⟨r, Q, hr, hq, hGeq⟩ := hG
  let G := F.nonMemberSubfamily u
  let A := F.memberSubfamily u
  have hGne : G.Nonempty := by
    have hc : G.card = Q.card.choose r := by
      rw [show G = Q.powersetCard r from hGeq, card_powersetCard]
    have hpos : 0 < Q.card.choose r := Nat.choose_pos (by omega)
    exact card_pos.mp (by omega)
  have hu_out : u ∉ Q := fun huQ => by
    obtain ⟨Y, hY, huY⟩ := mem_used.mp (by
      obtain ⟨Z, hZ⟩ := card_pos.mp (show 0 < (Q.powersetCard r |>.filter (u ∈ ·)).card by
        have h1 := card_pos.mp (show 0 < ((Q.erase u).powersetCard (r - 1)).card by
          rw [card_powersetCard, show (Q.erase u).card = r + 1 by
            have := card_erase_add_one huQ; omega]
          exact Nat.choose_pos (by omega))
        obtain ⟨R, hR⟩ := h1
        have hRp := mem_powersetCard.mp hR
        exact card_pos.mpr ⟨insert u R, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨huQ, hRp.1.trans (erase_subset _ _)⟩, by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
          mem_insert_self _ _⟩⟩)
      exact mem_used.mpr ⟨Z, hGeq.symm ▸ (mem_filter.mp hZ).1, (mem_filter.mp hZ).2⟩)
    exact (mem_nonMemberSubfamily.mp hY).2 huY
  have hrows : (nbr u F).card ≤ A.card := near_rows hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
  have hnu3 : 3 ≤ (nbr u F).card := near_degree hac hv hl hgap hu_used ⟨_, hGne.choose_spec⟩
  obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < A.card)
  have hH2G : shadow 2 G = Q.powersetCard 2 := by
    ext E; rw [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hEc, Y, hY, hEY⟩
      rw [show G = Q.powersetCard r from hGeq] at hY
      exact ⟨hEY.trans (mem_powersetCard.mp hY).1, hEc⟩
    · rintro ⟨hEQ, hEc⟩
      have hQE : r - 2 ≤ (Q \ E).card := by rw [card_sdiff_of_subset hEQ, hq, hEc]; omega
      obtain ⟨R, hRQ, hRc⟩ := exists_subset_card_eq hQE
      have hdisj : Disjoint E R := disjoint_left.mpr fun i hiE hiR =>
        (mem_sdiff.mp (hRQ hiR)).2 hiE
      exact ⟨hEc, E ∪ R, by
        change E ∪ R ∈ F.nonMemberSubfamily u
        rw [hGeq]
        exact mem_powersetCard.mpr
          ⟨union_subset hEQ (hRQ.trans sdiff_subset), by
            rw [card_union_of_disjoint hdisj, hEc, hRc]; omega⟩, subset_union_left⟩
  have hGcard : (shadow 2 G).card = G.card := by
    rw [hH2G, show G = Q.powersetCard r from hGeq, card_powersetCard, card_powersetCard, hq,
      ← Nat.choose_symm (by omega : r ≤ r + 2)]
    congr 1; omega
  have hBQ_le : (B ∩ Q).card ≤ 1 ∨ B ⊆ Q := by
    by_cases hBQ : B ⊆ Q
    · exact Or.inr hBQ
    · left
      by_contra! h2
      obtain ⟨y, hyB, hynQ⟩ := not_subset.mp hBQ
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (show 1 < (B ∩ Q).card by omega)
      have h1B : q1 ∈ B := (mem_inter.mp hq1).1
      have h1Q : q1 ∈ Q := (mem_inter.mp hq1).2
      have h2B : q2 ∈ B := (mem_inter.mp hq2).1
      have h2Q : q2 ∈ Q := (mem_inter.mp hq2).2
      have hy1 : y ≠ q1 := fun e => hynQ (e ▸ h1Q)
      have hy2 : y ≠ q2 := fun e => hynQ (e ▸ h2Q)
      have hne : ({y, q1} : Finset α) ≠ {y, q2} := fun e => by
        have hm : q1 ∈ ({y, q2} : Finset α) := e ▸ mem_insert_of_mem (mem_singleton_self _)
        exact (mem_insert.mp hm).elim hy1.symm (fun h => hq12 (mem_singleton.mp h))
      have hH2proj : shadow 2 G ∪ shadow 2 A ⊆ shadow 2 (project u F) :=
        union_subset (shadow_mono (omit_project F u))
          (shadow_mono (fun D hD => mem_project.mpr ⟨(mem_memberSubfamily.mp hD).2,
            Or.inr (mem_memberSubfamily.mp hD).1⟩))
      have h1_in : ({y, q1} : Finset α) ∈ shadow 2 A := mem_shadow.mpr
        ⟨card_pair hy1, B, hB, insert_subset_iff.mpr ⟨hyB, singleton_subset_iff.mpr h1B⟩⟩
      have h2_in : ({y, q2} : Finset α) ∈ shadow 2 A := mem_shadow.mpr
        ⟨card_pair hy2, B, hB, insert_subset_iff.mpr ⟨hyB, singleton_subset_iff.mpr h2B⟩⟩
      have h1_not : ({y, q1} : Finset α) ∉ shadow 2 G := fun hm =>
        hynQ ((mem_powersetCard.mp (hH2G ▸ hm)).1 (mem_insert_self _ _))
      have h2_not : ({y, q2} : Finset α) ∉ shadow 2 G := fun hm =>
        hynQ ((mem_powersetCard.mp (hH2G ▸ hm)).1 (mem_insert_self _ _))
      have hsub2 : insert ({y, q1} : Finset α) (insert {y, q2} (shadow 2 G)) ⊆
          shadow 2 G ∪ shadow 2 A :=
        insert_subset_iff.mpr ⟨mem_union_right _ h1_in,
          insert_subset_iff.mpr ⟨mem_union_right _ h2_in, subset_union_left⟩⟩
      have hc := card_le_card hsub2
      rw [card_insert_of_notMem (by simp [hne, h1_not]),
          card_insert_of_notMem h2_not] at hc
      have hle_p := card_le_card hH2proj
      have hcnt := pair_count u F
      have hAG : A.card + G.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily u F
      change (nbr u F).card + (shadow 2 (project u F)).card = (shadow 2 F).card at hcnt
      change A.card ≤ (nbr u F).card at hdel
      omega
  have hQB3 : 3 ≤ (Q \ B).card := by
    rcases hBQ_le with h1 | hBQ
    · have := card_sdiff_add_card_inter Q B
      rw [inter_comm] at this; omega
    · have hBl : B.card ≤ r - 1 := by
        by_contra! hge
        obtain ⟨Z, hZB, hZc⟩ := exists_subset_card_eq hge
        have hZF : Z ∈ F := omit_sub F u (hGeq.symm ▸ mem_powersetCard.mpr
          ⟨hZB.trans hBQ, by rw [hZc]; omega⟩)
        have he := hac Z hZF (insert u B) (mem_memberSubfamily.mp hB).1
          (hZB.trans (subset_insert _ _))
        exact hu_out (hBQ (hZB (he.symm ▸ mem_insert_self _ _)))
      have := card_sdiff_of_subset hBQ; omega
  obtain ⟨T, hTQB, hTc⟩ := exists_subset_card_eq hQB3
  have hTQ : T ⊆ Q := hTQB.trans sdiff_subset
  have hsh : F.Shatters T := by
    intro S hST
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨insert u B, (mem_memberSubfamily.mp hB).1, ?_⟩
      rw [inter_insert_of_notMem (fun huT => hu_out (hTQ huT))]
      ext i; simp only [mem_inter, notMem_empty, iff_false]
      rintro ⟨hiT, hiB⟩; exact (mem_sdiff.mp (hTQB hiT)).2 hiB
    · have hSc_pos : 1 ≤ S.card := card_pos.mpr hSne
      have hSc_le : S.card ≤ r := by have := card_le_card hST; omega
      have hQT : r - S.card ≤ (Q \ T).card := by rw [card_sdiff_of_subset hTQ, hq, hTc]; omega
      obtain ⟨R, hRQ, hRc⟩ := exists_subset_card_eq hQT
      have hdisj : Disjoint S R := disjoint_left.mpr fun i hiS hiR =>
        (mem_sdiff.mp (hRQ hiR)).2 (hST hiS)
      refine ⟨S ∪ R, omit_sub F u (hGeq.symm ▸ mem_powersetCard.mpr
        ⟨union_subset (hST.trans hTQ) (hRQ.trans sdiff_subset), by
          rw [card_union_of_disjoint hdisj, hRc]; omega⟩), ?_⟩
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hiT, hiS | hiR⟩
        · exact hiS
        · exact ((mem_sdiff.mp (hRQ hiR)).2 hiT).elim
      · intro hiS; exact ⟨hST hiS, Or.inl hiS⟩
  have := hsh.card_le_vcDim.trans hv
  omega

theorem nondeletable_of_layer_minus_one_classify {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {u : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hu_used : u ∈ usedPoints F)
    (hclass : Layer 2 (F.nonMemberSubfamily u) ∨
      ∃ (r : ℕ) (Q X : Finset α), 3 ≤ r ∧ Q.card = r + 2 ∧ X ∈ Q.powersetCard r ∧
        F.nonMemberSubfamily u = Q.powersetCard r \ {X}) :
    (nbr u F).card + 1 ≤ (F.memberSubfamily u).card := by
  by_contra! hdel
  have hdel' : (F.memberSubfamily u).card ≤ (nbr u F).card := Nat.lt_succ_iff.mp hdel
  rcases hclass with hL | ⟨r, Q, X, hr, hq, hX, hGeq⟩
  · exact no_deletable_into_layer hac hv hl hgap hu_used hL hdel'
  · have hu_out : u ∉ Q := fun huQ => by
      have hcard : 2 ≤ (Q.powersetCard r |>.filter (u ∈ ·)).card := by
        have h1 : 2 ≤ ((Q.erase u).powersetCard (r - 1)).card := by
          rw [card_powersetCard, show (Q.erase u).card = r + 1 by
            have := card_erase_add_one huQ; omega,
            ← Nat.choose_symm (by omega : r - 1 ≤ r + 1),
            show r + 1 - (r - 1) = 2 by omega]
          calc 2 ≤ (4 : ℕ).choose 2 := by decide
            _ ≤ (r + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        refine h1.trans (card_le_card_of_injOn (insert u) (fun R hR => by
          have hRp := mem_powersetCard.mp hR
          exact mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨huQ, hRp.1.trans (erase_subset _ _)⟩, by
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
            mem_insert_self _ _⟩)
          (fun R1 h1 R2 h2 he => by
            have h1n : u ∉ R1 := fun h => (mem_erase.mp ((mem_powersetCard.mp h1).1 h)).1 rfl
            have h2n : u ∉ R2 := fun h => (mem_erase.mp ((mem_powersetCard.mp h2).1 h)).1 rfl
            have := congrArg (·.erase u) he
            simpa [erase_insert h1n, erase_insert h2n] using this))
      obtain ⟨Z, hZ⟩ := card_pos.mp (show 0 < ((Q.powersetCard r |>.filter (u ∈ ·)) \ {X}).card by
        have := card_sdiff_add_card_inter (Q.powersetCard r |>.filter (u ∈ ·)) {X}
        have := card_le_card (inter_subset_right (s₁ := Q.powersetCard r |>.filter (u ∈ ·)) (s₂ := {X}))
        rw [card_singleton] at this; omega)
      have hZG : Z ∈ F.nonMemberSubfamily u := by
        rw [hGeq]; exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hZ).1).1, (mem_sdiff.mp hZ).2⟩
      exact (mem_nonMemberSubfamily.mp hZG).2 (mem_filter.mp (mem_sdiff.mp hZ).1).2
    exact no_deletable_into_layer_minus_one_any hac hv hl hgap hr hq hX hu_used hu_out hGeq hdel'

end VCShadow.Sections
#print axioms VCShadow.Sections.no_deletable_into_layer_minus_one_any
#print axioms VCShadow.Sections.nondeletable_of_layer_minus_one_classify
