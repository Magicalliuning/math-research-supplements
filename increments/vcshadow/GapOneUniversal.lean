import PhiShadowSix

/-!
# Universal gap-one nonedge exclusion (`|shat C| ≤ 6`) and VC-1 extremal layer rigidity

Two all-`m` (arbitrary finite ground set) theorems combining `PhiShadowSix`, `UniversalDeficit`,
and `QuadraticDeficit`:

1. (`vc1_card_eq_used_shadow_complete`) Every VC-1 antichain `A` with `Large 1 A`,
   `3 ≤ A.card`, and `A.card = (usedPoints A).card` is uniquely the complete top layer
   `(usedPoints A).powersetCard (A.card - 1)` and has complete pair shadow
   `(shadow 2 A).card = A.card.choose 2`.
2. (`vc2_ac_excess_shat_bounds`) Clean reusable table of shattered-pair lower bounds in terms
   of excess `e := A.card - V.card` on any containing set `V ⊇ usedPoints A`.
3. (`nonedge_shat_le_six_forces_excess_ge_four`) **All-`m` universal gap-one nonedge law**:
   In **any** finite VC-2, `Large 2` antichain `F` with `(shadow 2 F).card ≤ F.card + 1`
   and a non-deletable nonedge `v ∉ nbr u F`, letting `C := (F.nonMemberSubfamily u).nonMemberSubfamily v`,
   `eA := (F.memberSubfamily u).card - (nbr u F).card`, and
   `eB := (F.memberSubfamily v).card - (nbr v F).card`, whenever `(shatteredPairs C).card ≤ 6`:
   - `5 ≤ C.card`,
   - `(shatteredPairs (F.memberSubfamily u)).card + (shatteredPairs (F.memberSubfamily v)).card ≤ 2 * eA + 2 * eB + 3`,
   - and **`4 ≤ eA ∨ 4 ≤ eB`** (ruling out all six low-excess cells
     `(eA, eB) ∈ {(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)}` uniformly on every ground-set size `m`).
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_gu [Fintype α] {F : Finset (Finset α)} {d : ℕ}
    (hv : F.vcDim ≤ d) (x : α) : (F.memberSubfamily x).vcDim ≤ d := by
  refine vc_iff.mpr fun E hE => ?_
  have hnx : x ∉ E := fun hxE => by
    obtain ⟨S, hSM, hES⟩ := hE.exists_superset
    exact (mem_memberSubfamily.mp hSM).2 (hES hxE)
  have hF : F.Shatters E := fun S hSE => by
    obtain ⟨A, hAM, hEq⟩ := hE hSE
    refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
    rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hiE, hi⟩ => ⟨hiE, hi.resolve_left (fun h => hnx (h ▸ hiE))⟩,
      fun ⟨hiE, hi⟩ => ⟨hiE, Or.inr hi⟩⟩
  exact hF.card_le_vcDim.trans hv

private theorem shat1_member_sub_gu [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.memberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSM, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_memberSubfamily.mp hSM).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hy hS
  refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
  rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hiy, hi⟩ => ⟨hiy, hi.resolve_left (fun h => hyx ((mem_singleton.mp hiy).symm ▸ h))⟩,
    fun ⟨hiy, hi⟩ => ⟨hiy, Or.inr hi⟩⟩

private theorem shat1_nonmember_sub_gu [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem vc1_shat1_disj_gu [Fintype α] {A : Finset (Finset α)} (hv : A.vcDim ≤ 1) (x : α) :
    Disjoint (shat1 (A.memberSubfamily x)) (shat1 (A.nonMemberSubfamily x)) :=
  disjoint_left.mpr fun y hy1 hy0 => by
    have hyx : y ≠ x := (mem_erase.mp (shat1_member_sub_gu A x hy1)).1
    have hsh : A.Shatters {x, y} := fun S hS => by
      by_cases hxS : x ∈ S
      · obtain ⟨B, hBM, hEq⟩ := mem_shat1.mp hy1 (show S.erase x ⊆ {y} by
          intro i hi; exact (mem_insert.mp (hS (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1)
        refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hix | hiy, hi⟩
          · exact hix ▸ hxS
          · rw [hiy] at hi ⊢
            have : y ∈ ({y} : Finset α) ∩ B := mem_inter.mpr ⟨mem_singleton_self y, hi.resolve_left hyx⟩
            rw [hEq] at this; exact mem_of_mem_erase this
        · intro hiS
          by_cases hix : i = x
          · exact ⟨Or.inl hix, Or.inl hix⟩
          · have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hix)
            rw [hiy] at hiS ⊢
            have : y ∈ ({y} : Finset α) ∩ B := hEq.symm ▸ mem_erase.mpr ⟨hyx, hiS⟩
            exact ⟨Or.inr rfl, Or.inr (mem_inter.mp this).2⟩
      · obtain ⟨B, hBN, hEq⟩ := mem_shat1.mp hy0 (show S ⊆ {y} by
          intro i hi; exact (mem_insert.mp (hS hi)).resolve_left (fun h => hxS (h ▸ hi)))
        refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hix | hiy, hi⟩
          · exact ((mem_nonMemberSubfamily.mp hBN).2 (hix ▸ hi)).elim
          · rw [hiy] at hi ⊢
            have : y ∈ ({y} : Finset α) ∩ B := mem_inter.mpr ⟨mem_singleton_self y, hi⟩
            rwa [hEq] at this
        · intro hiS
          have hix : i ≠ x := fun h => hxS (h ▸ hiS)
          have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hix)
          rw [hiy] at hiS ⊢
          have : y ∈ ({y} : Finset α) ∩ B := hEq.symm ▸ hiS
          exact ⟨Or.inr rfl, (mem_inter.mp this).2⟩
    have h2 := hsh.card_le_vcDim
    rw [card_pair hyx.symm] at h2; omega

/-- Every VC-1 `Large 1` antichain `A` with `3 ≤ A.card` and `A.card = (usedPoints A).card`
is uniquely the complete `(A.card - 1)`-layer on `usedPoints A`, and its pair shadow has
cardinality `A.card.choose 2`. -/
theorem vc1_card_eq_used_shadow_complete [Fintype α] :
    ∀ k : ℕ, 3 ≤ k → ∀ {A : Finset (Finset α)},
      IsAC A → A.vcDim ≤ 1 → Large 1 A → A.card = k → (usedPoints A).card = k →
      A = (usedPoints A).powersetCard (k - 1) ∧ (shadow 2 A).card = k.choose 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk3 A hac hv hl hAk hUk
    let U := usedPoints A
    have hUcard : U.card = k := hUk
    have hsh_eq : shat1 A = U := eq_of_subset_of_card_le (shat1_subset_used A) (by
      have := vc1_card_le_shat1 hac hv (by omega); omega)
    have hlayer : A = U.powersetCard (k - 1) := by
      by_cases hk3' : k = 3
      · subst hk3'
        have hsub : A ⊆ U.powersetCard 2 := fun X hXA => by
          have hXU : X ⊆ U := in_used hXA
          have hX2 : 2 ≤ X.card := hl X hXA
          have hXle3 : X.card ≤ 3 := (card_le_card hXU).trans (by omega)
          have hXne3 : X.card ≠ 3 := fun h3 => by
            have hXUeq : X = U := eq_of_subset_of_card_le hXU (by omega)
            obtain ⟨Y1, hY1A, Y2, hY2A, h12⟩ := one_lt_card.mp (by omega : 1 < A.card)
            by_cases h1 : Y1 = X
            · exact h12 (h1.trans (hac Y2 hY2A X hXA (hXUeq.symm ▸ in_used hY2A)).symm)
            · exact h1 (hac Y1 hY1A X hXA (hXUeq.symm ▸ in_used hY1A))
          exact mem_powersetCard.mpr ⟨hXU, by omega⟩
        exact eq_of_subset_of_card_le hsub (by rw [card_powersetCard, hUcard, hAk]; decide)
      -- `k ≥ 4`: every `a ∈ U` has `(A.nonMemberSubfamily a).card = 1`!
      have hnon_eq1 : ∀ a ∈ U, (A.nonMemberSubfamily a).card = 1 := fun a haU => by
        have haS : a ∈ shat1 A := hsh_eq.symm ▸ haU
        let M := A.memberSubfamily a
        let N := A.nonMemberSubfamily a
        have hpart : M.card + N.card = k := by
          have := card_memberSubfamily_add_card_nonMemberSubfamily a A
          change M.card + N.card = A.card at this; omega
        have hMpos : 1 ≤ M.card := by
          obtain ⟨X, hXA, hEq⟩ := mem_shat1.mp haS (Subset.rfl : ({a} : Finset α) ⊆ {a})
          have haX : a ∈ X := (mem_inter.mp (hEq.symm ▸ mem_singleton_self a)).2
          exact card_pos.mpr ⟨X.erase a, mem_memberSubfamily.mpr ⟨by rwa [insert_erase haX], notMem_erase a X⟩⟩
        have hNpos : 1 ≤ N.card := by
          obtain ⟨X, hXA, hEq⟩ := mem_shat1.mp haS (empty_subset _)
          have hnaX : a ∉ X := fun haX => notMem_empty a (hEq ▸ mem_inter.mpr ⟨mem_singleton_self a, haX⟩)
          exact card_pos.mpr ⟨X, mem_nonMemberSubfamily.mpr ⟨hXA, hnaX⟩⟩
        have hs1_sum : (shat1 M).card + (shat1 N).card + 1 ≤ k := by
          have hsub : shat1 M ∪ shat1 N ⊆ U.erase a :=
            union_subset ((shat1_member_sub_gu A a).trans (by rw [hsh_eq]))
              ((shat1_nonmember_sub_gu A a).trans (by rw [hsh_eq]))
          have hc := card_le_card hsub
          rw [card_union_of_disjoint (vc1_shat1_disj_gu hv a)] at hc
          change (shat1 M).card + (shat1 N).card ≤ (U.erase a).card at hc
          have he := card_erase_add_one haU
          omega
        by_contra hNne1
        change N.card ≠ 1 at hNne1
        have hN2 : 2 ≤ N.card := by omega
        have hNle : N.card ≤ (shat1 N).card :=
          vc1_card_le_shat1 (hac.subfamily (omit_sub A a)) (subfamily_vc hv (omit_sub A a)) hN2
        have hM1 : M.card = 1 := by
          by_contra hMne1
          have hM2 : 2 ≤ M.card := by omega
          have hMle : M.card ≤ (shat1 M).card :=
            vc1_card_le_shat1 (link_ac hac a) (member_vc_gu hv a) hM2
          omega
        have hNk1 : N.card = k - 1 := by omega
        have hUN_sub : usedPoints N ⊆ U.erase a := fun i hi => by
          obtain ⟨B, hBN, hiB⟩ := mem_used.mp hi
          obtain ⟨hBA, hnaB⟩ := mem_nonMemberSubfamily.mp hBN
          exact mem_erase.mpr ⟨fun h => hnaB (h ▸ hiB), in_used hBA hiB⟩
        have hUN_card : (usedPoints N).card = k - 1 := by
          have h1 := card_le_card hUN_sub
          have h2 := card_erase_add_one haU
          have h3 := card_le_card (shat1_subset_used N)
          omega
        have hUN_eq : usedPoints N = U.erase a := eq_of_subset_of_card_le hUN_sub (by
          have := card_erase_add_one haU; omega)
        have hN_layer : N = (U.erase a).powersetCard (k - 2) := by
          have h := (ih (k - 1) (by omega) (by omega) (hac.subfamily (omit_sub A a))
            (subfamily_vc hv (omit_sub A a)) (hl.subfamily (omit_sub A a)) hNk1 hUN_card).1
          rw [hUN_eq, show k - 1 - 1 = k - 2 by omega] at h
          exact h
        -- Unique member `X ∈ M` has `X ⊆ U.erase a` and `X.card ≤ k - 3` (since `A` is an antichain)!
        obtain ⟨X, hMeq⟩ := card_eq_one.mp hM1
        have hXM : X ∈ M := hMeq ▸ mem_singleton_self X
        obtain ⟨haXA, hnaX⟩ := mem_memberSubfamily.mp hXM
        have hXsub : X ⊆ U.erase a := fun i hi =>
          mem_erase.mpr ⟨fun h => hnaX (h ▸ hi), in_used haXA (mem_insert_of_mem hi)⟩
        have hXle : X.card ≤ k - 3 := by
          by_contra! hge
          obtain ⟨Y, hYX, hYc⟩ := exists_subset_card_eq (show k - 2 ≤ X.card by omega)
          have hYN : Y ∈ N := hN_layer.symm ▸ mem_powersetCard.mpr ⟨hYX.trans hXsub, hYc⟩
          have heq := hac Y (omit_sub A a hYN) (insert a X) haXA (hYX.trans (subset_insert _ _))
          exact (mem_nonMemberSubfamily.mp hYN).2 (heq.symm ▸ mem_insert_self a X)
        have hdiff_ge2 : 2 ≤ ((U.erase a) \ X).card := by
          rw [card_sdiff_of_subset hXsub]
          have := card_erase_add_one haU; omega
        obtain ⟨P, hPsub, hPc2⟩ := exists_subset_card_eq hdiff_ge2
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hPc2
        have hxUa : x ∈ U.erase a := (mem_sdiff.mp (hPsub (mem_insert_self _ _))).1
        have hnxX : x ∉ X := (mem_sdiff.mp (hPsub (mem_insert_self _ _))).2
        have hyUa : y ∈ U.erase a := (mem_sdiff.mp (hPsub (mem_insert_of_mem (mem_singleton_self _)))).1
        have hnyX : y ∉ X := (mem_sdiff.mp (hPsub (mem_insert_of_mem (mem_singleton_self _)))).2
        have hxa : x ≠ a := (mem_erase.mp hxUa).1
        have hya : y ≠ a := (mem_erase.mp hyUa).1
        obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (((U.erase a).erase x).erase y).card by
          have h1 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hyUa⟩)
          have h2 := card_erase_add_one hxUa
          have h3 := card_erase_add_one haU; omega)
        have hzy : z ≠ y := (mem_erase.mp hz).1
        have hzx : z ≠ x := (mem_erase.mp (mem_of_mem_erase hz)).1
        have hzUa : z ∈ U.erase a := mem_of_mem_erase (mem_of_mem_erase hz)
        have hsh_xy : A.Shatters {x, y} := fun S hS => by
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · refine ⟨insert a X, haXA, ?_⟩
            ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) (hia | hiX)
            · exact hxa hia
            · exact hnxX hiX
            · exact hya hia
            · exact hnyX hiX
          · by_cases hS2 : S.card = 2
            · have hSeq : S = {x, y} := eq_of_subset_of_card_le hS (by rw [card_pair hxy]; omega)
              subst hSeq
              have hmem : (U.erase a).erase z ∈ N := hN_layer.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                have h1 := card_erase_add_one hzUa; have h2 := card_erase_add_one haU; omega⟩
              refine ⟨(U.erase a).erase z, omit_sub A a hmem, ?_⟩
              ext i; simp only [mem_inter, mem_insert, mem_singleton, mem_erase, and_iff_left_iff_imp]
              rintro (rfl | rfl)
              · exact ⟨hzx.symm, (mem_erase.mp hxUa).1, (mem_erase.mp hxUa).2⟩
              · exact ⟨hzy.symm, (mem_erase.mp hyUa).1, (mem_erase.mp hyUa).2⟩
            · have hS1 : S.card = 1 := by have := card_pos.mpr hSne; have := card_le_card hS; rw [card_pair hxy] at this; omega
              obtain ⟨w, rfl⟩ := card_eq_one.mp hS1
              rcases mem_insert.mp (singleton_subset_iff.mp hS) with rfl | hwy
              · have hmem : (U.erase a).erase y ∈ N := hN_layer.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                  have h1 := card_erase_add_one hyUa; have h2 := card_erase_add_one haU; omega⟩
                refine ⟨(U.erase a).erase y, omit_sub A a hmem, ?_⟩
                ext i; simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
                constructor
                · rintro ⟨rfl | rfl, hiy, _⟩; rfl; exact (hiy rfl).elim
                · rintro rfl; exact ⟨Or.inl rfl, hxy, (mem_erase.mp hxUa).1, (mem_erase.mp hxUa).2⟩
              · rw [mem_singleton.mp hwy]
                have hmem : (U.erase a).erase x ∈ N := hN_layer.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                  have h1 := card_erase_add_one hxUa; have h2 := card_erase_add_one haU; omega⟩
                refine ⟨(U.erase a).erase x, omit_sub A a hmem, ?_⟩
                ext i; simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
                constructor
                · rintro ⟨rfl | rfl, hix, _⟩; exact (hix rfl).elim; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hxy.symm, (mem_erase.mp hyUa).1, (mem_erase.mp hyUa).2⟩
        have h2 := hsh_xy.card_le_vcDim
        rw [card_pair hxy] at h2; omega
      -- Double-count misses `∑ X ∈ A, (U \ X).card = ∑ a ∈ U, (A.nonMemberSubfamily a).card = k`!
      have hsum : ∑ X ∈ A, (U \ X).card = k := by
        calc ∑ X ∈ A, (U \ X).card
            = ∑ X ∈ A, (U.filter fun a => a ∉ X).card := by
                refine sum_congr rfl fun X _ => ?_
                congr 1; ext a; simp [mem_sdiff, mem_filter]
          _ = ∑ a ∈ U, (A.filter fun X => a ∉ X).card := by
                simp_rw [card_filter]; exact sum_comm
          _ = ∑ a ∈ U, (A.nonMemberSubfamily a).card := by
                refine sum_congr rfl fun a _ => ?_
                exact congrArg card (by ext X; simp [mem_nonMemberSubfamily, mem_filter])
          _ = ∑ _a ∈ U, 1 := sum_congr rfl fun a ha => hnon_eq1 a ha
          _ = k := by rw [sum_const, smul_eq_mul, mul_one]; exact hUcard
      have hge1 : ∀ X ∈ A, 1 ≤ (U \ X).card := fun X hXA => by
        by_contra! h0
        have hXU : X = U := eq_of_subset_of_card_le (in_used hXA) (by
          have := card_sdiff_add_card_eq_card (in_used hXA)
          change (U \ X).card + X.card = U.card at this; omega)
        obtain ⟨Y1, hY1A, Y2, hY2A, h12⟩ := one_lt_card.mp (by omega : 1 < A.card)
        by_cases h1 : Y1 = X
        · exact h12 (h1.trans (hac Y2 hY2A X hXA (hXU.symm ▸ in_used hY2A)).symm)
        · exact h1 (hac Y1 hY1A X hXA (hXU.symm ▸ in_used hY1A))
      have heq1 : ∀ X ∈ A, (U \ X).card = 1 := fun X hXA => by
        by_contra hne1
        have hge2 : 2 ≤ (U \ X).card := by have := hge1 X hXA; omega
        have hlt : k < ∑ Y ∈ A, (U \ Y).card := by
          calc k = A.card := hAk.symm
            _ = ∑ _Y ∈ A, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ < ∑ Y ∈ A, (U \ Y).card := sum_lt_sum (fun Y hYA => hge1 Y hYA) ⟨X, hXA, by omega⟩
        omega
      have hsub : A ⊆ U.powersetCard (k - 1) := fun X hXA => by
        have h1 := card_sdiff_add_card_eq_card (in_used hXA)
        change (U \ X).card + X.card = U.card at h1
        have h2 := heq1 X hXA
        exact mem_powersetCard.mpr ⟨in_used hXA, by omega⟩
      exact eq_of_subset_of_card_le hsub (by
        rw [card_powersetCard, hUcard, ← Nat.choose_symm (by omega : k - 1 ≤ k),
          show k - (k - 1) = 1 by omega, Nat.choose_one_right]; omega)
    refine ⟨hlayer, ?_⟩
    have hsh_eq2 : shadow 2 A = U.powersetCard 2 := by
      ext E; simp only [mem_shadow, mem_powersetCard]
      constructor
      · rintro ⟨hEc, X, hXA, hEX⟩; exact ⟨hEX.trans (in_used hXA), hEc⟩
      · rintro ⟨hEU, hEc⟩
        obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (U \ E).card by rw [card_sdiff_of_subset hEU]; omega)
        obtain ⟨hzU, hnzE⟩ := mem_sdiff.mp hz
        refine ⟨hEc, U.erase z, hlayer.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
          have := card_erase_add_one hzU; omega⟩, fun i hi => mem_erase.mpr ⟨fun h => hnzE (h ▸ hi), hEU hi⟩⟩
    rw [hsh_eq2, card_powersetCard, hUcard]

/-- Reusable excess-to-shattered-pairs lower bound table for any VC-2 antichain `A`
supported inside `V` (`usedPoints A ⊆ V`). -/
theorem vc2_ac_excess_shat_bounds [Fintype α] {A : Finset (Finset α)} {V : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (hV : usedPoints A ⊆ V) (h2 : 2 ≤ A.card) :
    let e := A.card - V.card
    let s := (shatteredPairs A).card
    (1 ≤ e → e + 3 ≤ s) ∧
    (2 ≤ e → e + 4 ≤ s) ∧
    (3 ≤ e → e + 5 ≤ s) ∧
    (6 ≤ e → e + 6 ≤ s) ∧
    (10 ≤ e → e + 7 ≤ s) ∧
    (15 ≤ e → e + 8 ≤ s) := by
  intro e s
  have h1 : 1 ≤ e → e + 3 ≤ s := fun h => by
    have := vc2_ac_shat_deficit_le_on hac hv hV h2 (by omega); omega
  have h2' : 2 ≤ e → e + 4 ≤ s := fun h => by
    have := vc2_ac_shat_deficit_le_four_on hac hv hV h2 (by omega); omega
  have h3 : 3 ≤ e → e + 5 ≤ s := fun h => by
    have hch : Nat.choose 3 2 = 3 := by decide
    have := vc2_ac_quadratic_deficit_on (s := 3) (by decide) hac hv hV (by rw [hch]; omega); omega
  have h6 : 6 ≤ e → e + 6 ≤ s := fun h => by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit_on (s := 4) (by decide) hac hv hV (by rw [hch]; omega); omega
  have h10 : 10 ≤ e → e + 7 ≤ s := fun h => by
    have hch : Nat.choose 5 2 = 10 := by decide
    have := vc2_ac_quadratic_deficit_on (s := 5) (by decide) hac hv hV (by rw [hch]; omega); omega
  have h15 : 15 ≤ e → e + 8 ≤ s := fun h => by
    have hch : Nat.choose 6 2 = 15 := by decide
    have := vc2_ac_quadratic_deficit_on (s := 6) (by decide) hac hv hV (by rw [hch]; omega); omega
  exact ⟨h1, h2', h3, h6, h10, h15⟩

/-- **All-`m` universal gap-one nonedge theorem (`|shat C| ≤ 6`)**:
In any finite VC-2, `Large 2` antichain `F` (arbitrary support size `m`) with
`(shadow 2 F).card ≤ F.card + 1` and a non-deletable nonedge `v ∉ nbr u F`,
whenever `C := (F.nonMemberSubfamily u).nonMemberSubfamily v` has `(shatteredPairs C).card ≤ 6`,
we have `5 ≤ C.card`, `sA + sB ≤ 2 * eA + 2 * eB + 3`, and `4 ≤ eA ∨ 4 ≤ eB`
(simultaneously excluding all six low-excess cells `(eA, eB) ∈ {1, 2, 3}²` on every `m`). -/
theorem nonedge_shat_le_six_forces_excess_ge_four [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card)
    (hshC6 : (shatteredPairs ((F.nonMemberSubfamily u).nonMemberSubfamily v)).card ≤ 6) :
    let A := F.memberSubfamily u
    let B := F.memberSubfamily v
    let C := (F.nonMemberSubfamily u).nonMemberSubfamily v
    let eA := A.card - (nbr u F).card
    let eB := B.card - (nbr v F).card
    5 ≤ C.card ∧
    (shatteredPairs A).card + (shatteredPairs B).card ≤ 2 * eA + 2 * eB + 3 ∧
    (4 ≤ eA ∨ 4 ≤ eB) := by
  intro A B C eA eB
  have hC_ac : IsAC C := (hac.subfamily (omit_sub F u)).subfamily (omit_sub _ v)
  have hC_vc : C.vcDim ≤ 2 := subfamily_vc (subfamily_vc hv (omit_sub F u)) (omit_sub _ v)
  have hC_l : Large 2 C := (hl.subfamily (omit_sub F u)).subfamily (omit_sub _ v)
  have hrest := nonedge_rest_deficit_ge_five hac hv hl hgap hu hv' hne hn hAu hBv
  change (shatteredPairs C).card + 5 ≤ C.card ∧ _ at hrest
  have hC5 : 5 ≤ C.card := by omega
  have htri := nonedge_triple_disjoint_deficit hv hgap hne hn
  change (nbr u F).card + (nbr v F).card + (shatteredPairs A).card +
    (shatteredPairs B).card + (shatteredPairs C).card ≤ A.card + B.card + C.card + 1 at htri
  -- Upper bound on `(shadow 2 C).card`: `shadow 2 C ⊆ shadow 2 (cut u v F)`!
  have hC_cut : C ⊆ cut u v F := fun S hS => by
    obtain ⟨hGu, hnv⟩ := mem_nonMemberSubfamily.mp hS
    obtain ⟨hSF, hnu⟩ := mem_nonMemberSubfamily.mp hGu
    exact mem_project.mpr ⟨hnv, Or.inl (mem_project.mpr ⟨hnu, Or.inl hSF⟩)⟩
  have hshC_le_H : (shadow 2 C).card ≤ (shadow 2 (cut u v F)).card := card_le_card (shadow_mono hC_cut)
  have hFsplit : F.card = A.card + B.card + C.card := by
    have h1 := card_memberSubfamily_add_card_nonMemberSubfamily u F
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily v (F.nonMemberSubfamily u)
    have hBeq : (F.nonMemberSubfamily u).memberSubfamily v = B := by
      ext S; simp only [B, mem_memberSubfamily, mem_nonMemberSubfamily]
      constructor
      · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
      · rintro ⟨hSF, hnv⟩
        refine ⟨⟨hSF, fun huS => ?_⟩, hnv⟩
        rcases mem_insert.mp huS with rfl | huS'
        · exact hne rfl
        · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS', mem_insert_self _ _⟩)
    rw [hBeq] at h2
    change A.card + (F.nonMemberSubfamily u).card = F.card at h1
    change B.card + C.card = (F.nonMemberSubfamily u).card at h2
    omega
  have hsh_eq := nonedge_pair_count hne hn
  have hH_le : (shadow 2 (cut u v F)).card ≤ C.card + eA + eB + 1 := by omega
  have hphi := (shat_le_six_large2_shadow hC_ac hC_vc hC_l hshC6).2 (Or.inr (by omega))
  have hsum_sh : (shatteredPairs A).card + (shatteredPairs B).card ≤ 2 * eA + 2 * eB + 3 := by omega
  have hnu_pos : 1 ≤ (nbr u F).card := by
    obtain ⟨S, hSF, huS⟩ := mem_used.mp hu
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase u).card by have := card_erase_add_one huS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, huS, mem_of_mem_erase hi⟩⟩
  have hnv_pos : 1 ≤ (nbr v F).card := by
    obtain ⟨S, hSF, hvS⟩ := mem_used.mp hv'
    have hS3 : 3 ≤ S.card := hl S hSF
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S.erase v).card by have := card_erase_add_one hvS; omega)
    exact card_pos.mpr ⟨i, mem_nbr.mpr ⟨(mem_erase.mp hi).1, S, hSF, hvS, mem_of_mem_erase hi⟩⟩
  have hA2 : 2 ≤ A.card := by change (nbr u F).card + 1 ≤ A.card at hAu; omega
  have hB2 : 2 ≤ B.card := by change (nbr v F).card + 1 ≤ B.card at hBv; omega
  obtain ⟨hA1, hA2', hA3, _, _, _⟩ := vc2_ac_excess_shat_bounds (A := A) (V := nbr u F)
    (link_ac hac u) (member_vc_gu hv u) (link_support F u).subset hA2
  obtain ⟨hB1, hB2', hB3, _, _, _⟩ := vc2_ac_excess_shat_bounds (A := B) (V := nbr v F)
    (link_ac hac v) (member_vc_gu hv v) (link_support F v).subset hB2
  have heA1 : 1 ≤ eA := by change (nbr u F).card + 1 ≤ A.card at hAu; omega
  have heB1 : 1 ≤ eB := by change (nbr v F).card + 1 ≤ B.card at hBv; omega
  have hge4 : 4 ≤ eA ∨ 4 ≤ eB := by
    by_contra! hlt
    have hA_ge : 2 * eA + 2 ≤ (shatteredPairs A).card := by
      by_cases h1 : eA = 1
      · have := hA1 heA1; omega
      by_cases h2 : eA = 2
      · have := hA2' (by omega); omega
      · have := hA3 (by omega); omega
    have hB_ge : 2 * eB + 2 ≤ (shatteredPairs B).card := by
      by_cases h1 : eB = 1
      · have := hB1 heB1; omega
      by_cases h2 : eB = 2
      · have := hB2' (by omega); omega
      · have := hB3 (by omega); omega
    omega
  exact ⟨hC5, hsum_sh, hge4⟩

end VCShadow.Sections

#print axioms VCShadow.Sections.vc1_card_eq_used_shadow_complete
#print axioms VCShadow.Sections.vc2_ac_excess_shat_bounds
#print axioms VCShadow.Sections.nonedge_shat_le_six_forces_excess_ge_four
