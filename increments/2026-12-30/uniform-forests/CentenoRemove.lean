import UniversalBpoly

/-!
# Centeno's Vertex-Removal Bijection (`lem:remove`, `lem:step` — Zero Calculus!)

Proves all combinatorial vertex-removal identities of Section 3 of
Ignacio Bolívar Centeno (2026-12-28, `sources/centeno.tex`) purely via
finite powerset sums — zero `deriv`, zero real analysis:

1. Multilinear powerset identities (`sum_powerset_prod`, `sum_powerset_mem`,
   `sum_powerset_mem2`, `sum_powerset_sum_mul_prod`, `sum_I_good_eq_powerset`).
2. Graph-lifting acyclicity, reachability, and component-weight formulas on
   `V' := {v : V // v ≠ x}` with `starEdges x I ∪ liftEdgeSet S`.
3. Clean vertex-removal graph `remE E x` and attachment vector `remBeta E x`,
   proving `forestR E μ = forestR E' μ' * S`, `rM x x = 1 / S`,
   `rM x v = h v / S`, `r22 x x i j = rM' i j / S`, `J = S² K_x = h hᵀ + Φ`,
   and all 4 pair-block removal formulas needed for `lem:step` and `prop:real`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph BigOperators

/-! ### Part 1: Multilinear Powerset Identities -/

section PowersetHelpers

variable {α : Type*} [DecidableEq α]

lemma sum_powerset_prod (S : Finset α) (a b : α → ℝ) :
    ∑ U ∈ S.powerset, (∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C) = ∏ C ∈ S, (a C + b C) := by
  have h := Finset.prod_add b a S
  rw [show (∏ C ∈ S, (b C + a C)) = ∏ C ∈ S, (a C + b C) from
    Finset.prod_congr rfl fun C _ => add_comm _ _] at h
  exact h.symm

lemma sum_powerset_mem (S : Finset α) (a b : α → ℝ) {C₁ : α} (hC₁ : C₁ ∈ S) :
    ∑ U ∈ S.powerset.filter (fun U => C₁ ∈ U), (∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C) =
    b C₁ * ∏ C ∈ S.erase C₁, (a C + b C) := by
  rw [← sum_powerset_prod (S.erase C₁) a b, Finset.mul_sum]
  refine Finset.sum_bij (fun U _ => U.erase C₁) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
    exact Finset.erase_subset_erase C₁ hU.1
  · intro U₁ hU₁ U₂ hU₂ heq
    have h1 := (Finset.mem_filter.mp hU₁).2
    have h2 := (Finset.mem_filter.mp hU₂).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  · intro U' hU'
    have hsub : U' ⊆ S.erase C₁ := Finset.mem_powerset.mp hU'
    have hnot : C₁ ∉ U' := fun h => (Finset.notMem_erase C₁ S) (hsub h)
    refine ⟨insert C₁ U', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hC₁, hsub.trans (Finset.erase_subset _ _)⟩),
      Finset.mem_insert_self _ _⟩, Finset.erase_insert hnot⟩
  · intro U hU
    have hmem : C₁ ∈ U := (Finset.mem_filter.mp hU).2
    have hsdiff : S.erase C₁ \ U.erase C₁ = S \ U := by
      ext C; simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hCS⟩, hnot⟩; exact ⟨hCS, fun hCU => hnot ⟨hne, hCU⟩⟩
      · rintro ⟨hCS, hnot⟩
        exact ⟨⟨fun heq => hnot (heq ▸ hmem), hCS⟩, fun h => hnot h.2⟩
    rw [hsdiff, ← Finset.mul_prod_erase U b hmem]; ring

lemma sum_powerset_mem2 (S : Finset α) (a b : α → ℝ) {C₁ C₂ : α}
    (hC₁ : C₁ ∈ S) (hC₂ : C₂ ∈ S.erase C₁) :
    ∑ U ∈ S.powerset.filter (fun U => C₁ ∈ U ∧ C₂ ∈ U), (∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C) =
    b C₁ * b C₂ * ∏ C ∈ (S.erase C₁).erase C₂, (a C + b C) := by
  have hne : C₂ ≠ C₁ := (Finset.mem_erase.mp hC₂).1
  have hC₂S : C₂ ∈ S := Finset.mem_of_mem_erase hC₂
  rw [← sum_powerset_prod ((S.erase C₁).erase C₂) a b, Finset.mul_sum]
  refine Finset.sum_bij (fun U _ => (U.erase C₁).erase C₂) ?_ ?_ ?_ ?_
  · intro U hU
    have hsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase C₂ (Finset.erase_subset_erase C₁ hsub))
  · intro U₁ hU₁ U₂ hU₂ heq
    have h1 := (Finset.mem_filter.mp hU₁).2
    have h2 := (Finset.mem_filter.mp hU₂).2
    have hc2_1 : C₂ ∈ U₁.erase C₁ := Finset.mem_erase.mpr ⟨hne, h1.2⟩
    have hc2_2 : C₂ ∈ U₂.erase C₁ := Finset.mem_erase.mpr ⟨hne, h2.2⟩
    have hmid : U₁.erase C₁ = U₂.erase C₁ := by
      rw [← Finset.insert_erase hc2_1, ← Finset.insert_erase hc2_2, heq]
    rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, hmid]
  · intro U' hU'
    have hsub : U' ⊆ (S.erase C₁).erase C₂ := Finset.mem_powerset.mp hU'
    have hn2 : C₂ ∉ U' := fun h => Finset.notMem_erase C₂ _ (hsub h)
    have hn1 : C₁ ∉ U' := fun h => Finset.notMem_erase C₁ S (Finset.erase_subset C₂ _ (hsub h))
    refine ⟨insert C₁ (insert C₂ U'), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
    · refine Finset.insert_subset_iff.mpr ⟨hC₁, Finset.insert_subset_iff.mpr ⟨hC₂S, ?_⟩⟩
      exact hsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    · rw [Finset.erase_insert (by simp [hn1, hne.symm]), Finset.erase_insert hn2]
  · intro U hU
    have hmem := (Finset.mem_filter.mp hU).2
    have hc2 : C₂ ∈ U.erase C₁ := Finset.mem_erase.mpr ⟨hne, hmem.2⟩
    have hsdiff : (S.erase C₁).erase C₂ \ (U.erase C₁).erase C₂ = S \ U := by
      ext C; simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hn2, hn1, hCS⟩, hnot⟩; exact ⟨hCS, fun hCU => hnot ⟨hn2, hn1, hCU⟩⟩
      · rintro ⟨hCS, hnot⟩
        exact ⟨⟨fun h => hnot (h ▸ hmem.2), fun h => hnot (h ▸ hmem.1), hCS⟩, fun h => hnot h.2.2⟩
    rw [hsdiff, ← Finset.mul_prod_erase U b hmem.1, ← Finset.mul_prod_erase (U.erase C₁) b hc2]
    ring

lemma sum_powerset_sum_mul_prod (S : Finset α) (a b f : α → ℝ) :
    ∑ U ∈ S.powerset, (∑ C ∈ U, f C) * ((∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C)) =
    ∑ C₀ ∈ S, f C₀ * b C₀ * ∏ C ∈ S.erase C₀, (a C + b C) := by
  have h1 : ∀ U ∈ S.powerset,
      (∑ C ∈ U, f C) * ((∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C)) =
      ∑ C₀ ∈ S, if C₀ ∈ U then f C₀ * ((∏ C ∈ U, b C) * (∏ C ∈ S \ U, a C)) else 0 := by
    intro U hU
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hflt : S.filter (fun C₀ => C₀ ∈ U) = U :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU))
    rw [hflt]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_powerset_mem S a b hC₀]; ring

/-- Grouping subsets `I ⊆ cs.biUnion id` with `(I ∩ C).card ≤ 1` by the touched-component set `U`. -/
lemma sum_I_good_eq_powerset_aux {V' : Type*} [DecidableEq V']
    (cs : Finset (Finset V')) (hdisj : (cs : Set (Finset V')).Pairwise Disjoint)
    (β : V' → ℝ) (h : Finset (Finset V') → ℝ) :
    (∑ I ∈ (cs.biUnion id).powerset,
      @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
        ((∏ v ∈ I, β v) * h (cs.filter fun C => (I ∩ C).Nonempty)) 0) =
    ∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ v ∈ C, β v) * h U := by
  classical
  induction cs using Finset.induction_on generalizing h with
  | empty => simp
  | @insert C₀ cs hC₀ ih =>
    have hdisj' : (cs : Set (Finset V')).Pairwise Disjoint := hdisj.mono (by simp)
    have hdj₀ : ∀ C ∈ cs, Disjoint C₀ C := fun C hC =>
      hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hC) (fun eq => hC₀ (eq ▸ hC))
    have hdj_union : Disjoint C₀ (cs.biUnion id) :=
      Finset.disjoint_left.mpr fun x hx0 hxu => by
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hxu
        exact Finset.disjoint_left.mp (hdj₀ C hC) hx0 hxC
    -- Split RHS over `C₀ ∉ U` and `C₀ ∈ U`:
    have hrhs : ∑ U ∈ (insert C₀ cs).powerset, (∏ C ∈ U, ∑ v ∈ C, β v) * h U =
        (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ v ∈ C, β v) * h U) +
        (∑ v₀ ∈ C₀, β v₀ * ∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ v ∈ C, β v) * h (insert C₀ U)) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
          have hn1 : C₀ ∉ U₁ := fun hm => hC₀ (Finset.mem_powerset.mp hU₁ hm)
          have hn2 : C₀ ∉ U₂ := fun hm => hC₀ (Finset.mem_powerset.mp hU₂ hm)
          have := congrArg (fun S => S.erase C₀) heq
          rwa [Finset.erase_insert hn1, Finset.erase_insert hn2] at this)]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hn : C₀ ∉ U := fun hm => hC₀ (Finset.mem_powerset.mp hU hm)
        rw [Finset.prod_insert hn, ← Finset.sum_mul, mul_assoc]
      · rw [Finset.disjoint_left]; intro U hU1 hU2
        obtain ⟨U', _, rfl⟩ := Finset.mem_image.mp hU2
        exact hC₀ (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self C₀ U'))
    rw [hrhs, ← ih hdisj' h]
    simp_rw [← ih hdisj' (fun U => h (insert C₀ U))]
    -- Split LHS into `I ∩ C₀ = ∅` and `(I ∩ C₀).card = 1`!
    let Sbig := ((insert C₀ cs).biUnion id).powerset
    let good (cs' : Finset (Finset V')) (I : Finset V') : Prop := ∀ C ∈ cs', (I ∩ C).card ≤ 1
    have hsplit : ∑ I ∈ Sbig,
        @ite ℝ (good (insert C₀ cs) I) (Classical.propDecidable _)
          ((∏ v ∈ I, β v) * h ((insert C₀ cs).filter fun C => (I ∩ C).Nonempty)) 0 =
      (∑ I ∈ Sbig.filter (fun I => good (insert C₀ cs) I ∧ I ∩ C₀ = ∅),
        (∏ v ∈ I, β v) * h ((insert C₀ cs).filter fun C => (I ∩ C).Nonempty)) +
      (∑ I ∈ Sbig.filter (fun I => good (insert C₀ cs) I ∧ (I ∩ C₀).Nonempty),
        (∏ v ∈ I, β v) * h ((insert C₀ cs).filter fun C => (I ∩ C).Nonempty)) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun I _ h1 h2 => Finset.nonempty_iff_ne_empty.mp h2.2 h1.2)]
      have hU : Sbig.filter (fun I => good (insert C₀ cs) I ∧ I ∩ C₀ = ∅) ∪
          Sbig.filter (fun I => good (insert C₀ cs) I ∧ (I ∩ C₀).Nonempty) =
          Sbig.filter (fun I => good (insert C₀ cs) I) := by
        ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.nonempty_iff_ne_empty]; tauto
      rw [hU, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hg : good (insert C₀ cs) I
      · rw [if_pos hg]; try rw [if_pos hg]
      · rw [if_neg hg]; try rw [if_neg hg]
    rw [hsplit]; congr 1
    · have hR1 : (∑ I ∈ (cs.biUnion id).powerset,
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ v ∈ I, β v) * h (cs.filter fun C => (I ∩ C).Nonempty)) 0) =
          ∑ I ∈ ((cs.biUnion id).powerset).filter (fun I => ∀ C ∈ cs, (I ∩ C).card ≤ 1),
            (∏ v ∈ I, β v) * h (cs.filter fun C => (I ∩ C).Nonempty) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
        · rw [if_pos hg]; try rw [if_pos hg]
        · rw [if_neg hg]; try rw [if_neg hg]
      rw [hR1]
      refine Finset.sum_bij (fun I _ => I) ?_ (fun _ _ _ _ he => he) ?_ ?_
      · intro I hI
        obtain ⟨hIS, hg, hemp⟩ := Finset.mem_filter.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun C hC => hg C (Finset.mem_insert_of_mem hC)⟩
        intro x hx
        have hx' := Finset.mem_powerset.mp hIS hx
        rw [Finset.biUnion_insert, id_eq, Finset.mem_union] at hx'
        rcases hx' with h0 | h1
        · exact (Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hx, h0⟩)).elim
        · exact h1
      · intro I hI
        obtain ⟨hIS, hg⟩ := Finset.mem_filter.mp hI
        have hsub : I ⊆ cs.biUnion id := Finset.mem_powerset.mp hIS
        have hemp : I ∩ C₀ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
          (Finset.disjoint_of_subset_left hsub hdj_union.symm)
        refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hsub.trans (by rw [Finset.biUnion_insert]; exact Finset.subset_union_right)),
          fun C hC => ?_, hemp⟩, rfl⟩
        rcases Finset.mem_insert.mp hC with rfl | hC
        · simp [hemp]
        · exact hg C hC
      · intro I hI
        have hemp := (Finset.mem_filter.mp hI).2.2
        congr 2; ext C; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hC, hne⟩
          · exact (Finset.nonempty_iff_ne_empty.mp hne hemp).elim
          · exact ⟨hC, hne⟩
        · rintro ⟨hC, hne⟩; exact ⟨Or.inr hC, hne⟩
    · have hR2 : (∑ I ∈ (cs.biUnion id).powerset,
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ v ∈ I, β v) * h (insert C₀ (cs.filter fun C => (I ∩ C).Nonempty))) 0) =
          ∑ I ∈ ((cs.biUnion id).powerset).filter (fun I => ∀ C ∈ cs, (I ∩ C).card ≤ 1),
            (∏ v ∈ I, β v) * h (insert C₀ (cs.filter fun C => (I ∩ C).Nonempty)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
        · rw [if_pos hg]; try rw [if_pos hg]
        · rw [if_neg hg]; try rw [if_neg hg]
      simp_rw [hR2, Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij
        (fun I hI =>
          let hne := (Finset.mem_filter.mp hI).2.2
          ⟨hne.choose, I.erase hne.choose⟩) ?_ ?_ ?_ ?_
      · intro I hI
        obtain ⟨hIS, hg, hne⟩ := Finset.mem_filter.mp hI
        set v₀ := hne.choose
        have hv₀_mem : v₀ ∈ I ∩ C₀ := hne.choose_spec
        have hv₀I : v₀ ∈ I := (Finset.mem_inter.mp hv₀_mem).1
        have hv₀C : v₀ ∈ C₀ := (Finset.mem_inter.mp hv₀_mem).2
        have hcard1 : (I ∩ C₀).card = 1 :=
          le_antisymm (hg C₀ (Finset.mem_insert_self _ _)) (Finset.card_pos.mpr hne)
        have hsing : I ∩ C₀ = {v₀} := Finset.card_eq_one.mp hcard1 |>.elim fun w hw => by
          have : v₀ = w := Finset.mem_singleton.mp (hw ▸ hv₀_mem); subst this; exact hw
        refine Finset.mem_sigma.mpr ⟨hv₀C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
        · intro x hx
          have hxne : x ≠ v₀ := (Finset.mem_erase.mp hx).1
          have hxI : x ∈ I := (Finset.mem_erase.mp hx).2
          have hx' := Finset.mem_powerset.mp hIS hxI
          rw [Finset.biUnion_insert, id_eq, Finset.mem_union] at hx'
          rcases hx' with h0 | h1
          · exact (hxne (Finset.mem_singleton.mp (hsing ▸ Finset.mem_inter.mpr ⟨hxI, h0⟩))).elim
          · exact h1
        · intro C hC
          exact (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset v₀ I))).trans
            (hg C (Finset.mem_insert_of_mem hC))
      · intro I₁ hI₁ I₂ hI₂ heq
        have hne1 := (Finset.mem_filter.mp hI₁).2.2
        have hne2 := (Finset.mem_filter.mp hI₂).2.2
        have hv1 : hne1.choose ∈ I₁ := (Finset.mem_inter.mp hne1.choose_spec).1
        have hv2 : hne2.choose ∈ I₂ := (Finset.mem_inter.mp hne2.choose_spec).1
        obtain ⟨hfst, hsnd⟩ := Sigma.mk.inj_iff.mp heq
        have hsnd' : I₁.erase hne1.choose = I₂.erase hne2.choose := eq_of_heq hsnd
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hsnd', hfst]
      · intro ⟨v₀, I'⟩ hmem
        obtain ⟨hv₀C, hI'⟩ := Finset.mem_sigma.mp hmem
        obtain ⟨hI'S, hg'⟩ := Finset.mem_filter.mp hI'
        have hsub : I' ⊆ cs.biUnion id := Finset.mem_powerset.mp hI'S
        have hv₀_not : v₀ ∉ I' := fun hm =>
          Finset.disjoint_left.mp hdj_union hv₀C (hsub hm)
        have hinter0 : insert v₀ I' ∩ C₀ = {v₀} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hx', hxC⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdj_union hxC (hsub hx')).elim
          · rintro rfl; exact ⟨Or.inl rfl, hv₀C⟩
        have hmem_big : insert v₀ I' ∈ Sbig.filter (fun I => good (insert C₀ cs) I ∧ (I ∩ C₀).Nonempty) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ⟨v₀, by simp [hinter0]⟩⟩
          · rw [Finset.biUnion_insert, id_eq]
            exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hv₀C,
              hsub.trans Finset.subset_union_right⟩
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC
            · simp [hinter0]
            · have hv₀_nC : v₀ ∉ C := fun hm => Finset.disjoint_left.mp (hdj₀ C hC) hv₀C hm
              have he : insert v₀ I' ∩ C = I' ∩ C := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hv₀_nC (h ▸ h2)), h2⟩,
                       fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
              rw [he]; exact hg' C hC
        refine ⟨insert v₀ I', hmem_big, ?_⟩
        have hch : ((Finset.mem_filter.mp hmem_big).2.2).choose = v₀ :=
          Finset.mem_singleton.mp (hinter0 ▸ ((Finset.mem_filter.mp hmem_big).2.2).choose_spec)
        refine Sigma.ext hch ?_
        dsimp only; apply heq_of_eq; rw [hch, Finset.erase_insert hv₀_not]
      · intro I hI
        obtain ⟨hIS, hg, hne⟩ := Finset.mem_filter.mp hI
        set v₀ := hne.choose
        have hv₀I : v₀ ∈ I := (Finset.mem_inter.mp hne.choose_spec).1
        have hv₀C : v₀ ∈ C₀ := (Finset.mem_inter.mp hne.choose_spec).2
        have hfilt_eq : (insert C₀ cs).filter (fun C => (I ∩ C).Nonempty) =
            insert C₀ (cs.filter (fun C => (I.erase v₀ ∩ C).Nonempty)) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hC, hneC⟩
            · exact Or.inl rfl
            · right; refine ⟨hC, ?_⟩
              obtain ⟨x, hx⟩ := hneC
              have hxne : x ≠ v₀ := fun h => Finset.disjoint_left.mp (hdj₀ C hC) hv₀C (h ▸ (Finset.mem_inter.mp hx).2)
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, (Finset.mem_inter.mp hx).1⟩, (Finset.mem_inter.mp hx).2⟩⟩
          · rintro (rfl | ⟨hC, x, hx⟩)
            · exact ⟨Or.inl rfl, hne⟩
            · exact ⟨Or.inr hC, ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩⟩⟩
        rw [hfilt_eq, ← Finset.mul_prod_erase I β hv₀I]; ring

lemma sum_I_good_eq_powerset {V' : Type*} [Fintype V'] [DecidableEq V']
    (cs : Finset (Finset V')) (hdisj : (cs : Set (Finset V')).Pairwise Disjoint)
    (hcov : ∀ v : V', ∃ C ∈ cs, v ∈ C) (β : V' → ℝ) (h : Finset (Finset V') → ℝ) :
    (∑ I : Finset V',
      @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
        ((∏ v ∈ I, β v) * h (cs.filter fun C => (I ∩ C).Nonempty)) 0) =
    ∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ v ∈ C, β v) * h U := by
  have huniv : (cs.biUnion id).powerset = Finset.univ := by
    ext I; simp only [Finset.mem_powerset, Finset.mem_univ, iff_true]
    intro v _; obtain ⟨C, hC, hv⟩ := hcov v
    exact Finset.mem_biUnion.mpr ⟨C, hC, hv⟩
  rw [← huniv]; exact sum_I_good_eq_powerset_aux cs hdisj β h

end PowersetHelpers

/-! ### Part 2: Graph Lifting, Acyclicity, and Component-Weight Formulas on `V' := {v : V // v ≠ x}` -/

section GraphLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

def liftEdgeSet (x : V) (S : Set (Sym2 {v : V // v ≠ x})) : Set (Sym2 V) :=
  Sym2.map Subtype.val '' S

def starEdges (x : V) (I : Finset {v : V // v ≠ x}) : Set (Sym2 V) :=
  {e | ∃ v ∈ I, e = s(x, v.1)}

lemma fromEdgeSet_liftEdgeSet_adj (x : V) (S : Set (Sym2 {v : V // v ≠ x})) (a b : V) :
    (fromEdgeSet (liftEdgeSet x S)).Adj a b ↔
    ∃ (ha : a ≠ x) (hb : b ≠ x), (fromEdgeSet S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [fromEdgeSet_adj, liftEdgeSet, Set.mem_image]
  constructor
  · rintro ⟨⟨e, heS, heq⟩, hab⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨u.2, v.2, heS, fun h => hab (congrArg Subtype.val h)⟩
      · refine ⟨v.2, u.2, by rwa [Sym2.eq_swap], fun h => hab (congrArg Subtype.val h)⟩
  · rintro ⟨ha, hb, hS, hne⟩
    refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hS, rfl⟩, fun h => hne (Subtype.ext h)⟩

lemma not_reachable_liftEdgeSet_x (x : V) (S : Set (Sym2 {v : V // v ≠ x}))
    (v : {v : V // v ≠ x}) : ¬ (fromEdgeSet (liftEdgeSet x S)).Reachable x v.1 := by
  intro hr
  rw [reachable_iff_reflTransGen] at hr
  have haux : ∀ y : V, Relation.ReflTransGen (fromEdgeSet (liftEdgeSet x S)).Adj x y → y = x := by
    intro y h
    induction h with
    | refl => rfl
    | @tail a b _ hab ih =>
      rw [ih] at hab
      obtain ⟨hx, _, _⟩ := (fromEdgeSet_liftEdgeSet_adj x S x b).mp hab
      exact (hx rfl).elim
  exact v.2 (haux v.1 hr)

lemma reachable_liftEdgeSet_sub (x : V) (S : Set (Sym2 {v : V // v ≠ x}))
    (u v : {v : V // v ≠ x}) :
    (fromEdgeSet (liftEdgeSet x S)).Reachable u.1 v.1 ↔ (fromEdgeSet S).Reachable u v := by
  constructor
  · intro hr; rw [reachable_iff_reflTransGen] at hr ⊢
    have haux : ∀ y : V, Relation.ReflTransGen (fromEdgeSet (liftEdgeSet x S)).Adj u.1 y →
        ∀ hy : y ≠ x, Relation.ReflTransGen (fromEdgeSet S).Adj u ⟨y, hy⟩ := by
      intro y h
      induction h with
      | refl => intro _; exact .refl
      | @tail a b _ hab ih =>
        intro hb
        obtain ⟨ha, _, hab'⟩ := (fromEdgeSet_liftEdgeSet_adj x S a b).mp hab
        exact (ih ha).tail hab'
    exact haux v.1 hr v.2
  · intro hr; rw [reachable_iff_reflTransGen] at hr ⊢
    induction hr with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      exact ih.tail ((fromEdgeSet_liftEdgeSet_adj x S a.1 b.1).mpr ⟨a.2, b.2, hab⟩)

lemma acyclic_liftEdgeSet (x : V) (S : Set (Sym2 {v : V // v ≠ x})) :
    (fromEdgeSet (liftEdgeSet x S)).IsAcyclic ↔ (fromEdgeSet S).IsAcyclic := by
  let emb : fromEdgeSet S →g fromEdgeSet (liftEdgeSet x S) :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab => (fromEdgeSet_liftEdgeSet_adj x S a.1 b.1).mpr ⟨a.2, b.2, hab⟩ }
  constructor
  · intro hac u c hc
    have hinj : Function.Injective emb := Subtype.val_injective
    have hc' : (c.map emb).IsCycle := hc.map hinj
    exact hac (c.map emb) hc'
  · intro hac u c hc
    have hne_x : ∀ y ∈ c.support, y ≠ x := by
      intro y hy hx; rcases hx.symm with rfl
      have hpos : 0 < c.length := hc.three_le_length.trans_lt' (by omega)
      -- Every vertex in a cycle has an incident edge in `c`
      have hreach : ∃ z, (fromEdgeSet (liftEdgeSet x S)).Adj x z := by
        -- `c` has a vertex adjacent to `x` since `x ∈ c.support` and `c.length ≥ 3`
        obtain ⟨e, he, hxe⟩ : ∃ e ∈ c.edges, x ∈ e := by
          have haux : ∀ {a b : V} (p : (fromEdgeSet (liftEdgeSet x S)).Walk a b),
              0 < p.length → x ∈ p.support → ∃ e ∈ p.edges, x ∈ e := by
            intro a b p hlen hmem
            induction p with
            | nil => simp at hlen
            | @cons a b _ hab q ih =>
              simp only [Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with hxa | hq
              · exact ⟨s(a, b), List.mem_cons_self, hxa ▸ Sym2.mem_mk_left a b⟩
              · cases q with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hq
                  exact ⟨s(a, b), List.mem_cons_self, hq ▸ Sym2.mem_mk_right a b⟩
                | cons hbc r =>
                  obtain ⟨e, he, hxe⟩ := ih (by simp) hq
                  exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
          exact haux c hpos hy
        induction e using Sym2.ind with
        | _ a b =>
          have hadj := c.adj_of_mem_edges he
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact ⟨b, hadj⟩
          · exact ⟨a, hadj.symm⟩
      obtain ⟨z, hz⟩ := hreach
      obtain ⟨hx, _, _⟩ := (fromEdgeSet_liftEdgeSet_adj x S x z).mp hz
      exact hx rfl
    -- Lift walk `c` back into `{v : V // v ≠ x}`!
    have hlift : ∀ {a b : V} (p : (fromEdgeSet (liftEdgeSet x S)).Walk a b)
        (hp : ∀ y ∈ p.support, y ≠ x),
        ∃ p' : (fromEdgeSet S).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩,
          p'.map emb = p := by
      intro a b p
      induction p with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons a b d hab q ih =>
        intro hp
        have ha : a ≠ x := hp a (List.mem_cons_self ..)
        have hq : ∀ y ∈ q.support, y ≠ x := fun y hy => hp y (List.mem_cons_of_mem _ hy)
        obtain ⟨q', hq'⟩ := ih hq
        obtain ⟨_, _, hab'⟩ := (fromEdgeSet_liftEdgeSet_adj x S a b).mp hab
        refine ⟨Walk.cons hab' q', ?_⟩
        simp [Walk.map_cons, hq', emb]
    obtain ⟨c', hc'⟩ := hlift c hne_x
    have hcyc' : c'.IsCycle := by
      rw [← hc'] at hc
      exact SimpleGraph.Walk.IsCycle.of_map hc
    exact hac c' hcyc'

lemma reachable_star_union (x : V) (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    (∀ v : {v : V // v ≠ x},
      (fromEdgeSet (starEdges x I ∪ liftEdgeSet x S)).Reachable x v.1 ↔
        ∃ u ∈ I, (fromEdgeSet S).Reachable u v) ∧
    (∀ u v : {v : V // v ≠ x},
      (fromEdgeSet (starEdges x I ∪ liftEdgeSet x S)).Reachable u.1 v.1 ↔
        (fromEdgeSet S).Reachable u v ∨
        (∃ a ∈ I, (fromEdgeSet S).Reachable a u) ∧ (∃ b ∈ I, (fromEdgeSet S).Reachable b v)) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : starEdges x ∅ ∪ liftEdgeSet x S = liftEdgeSet x S := by ext e; simp [starEdges]
    rw [he]
    refine ⟨fun v => by simp [not_reachable_liftEdgeSet_x], fun u v => by simp [reachable_liftEdgeSet_sub]⟩
  | @insert w I hw ih =>
    have hins : starEdges x (insert w I) ∪ liftEdgeSet x S =
        insert s(x, w.1) (starEdges x I ∪ liftEdgeSet x S) := by
      ext e; simp [starEdges, or_assoc]
    have hgr : fromEdgeSet (insert s(x, w.1) (starEdges x I ∪ liftEdgeSet x S)) =
        fromEdgeSet (starEdges x I ∪ liftEdgeSet x S) ⊔ SimpleGraph.edge x w.1 := by
      rw [show insert s(x, w.1) (starEdges x I ∪ liftEdgeSet x S) =
          (starEdges x I ∪ liftEdgeSet x S) ∪ {s(x, w.1)} by ext e; simp [or_comm], fromEdgeSet_union]
      rfl
    rw [hins, hgr]
    constructor
    · intro v
      rw [via_new_edge' _ x w.1 x v.1 w.2.symm, ih.1 v, ih.2 w v]
      simp only [SimpleGraph.Reachable.refl, true_and, Finset.mem_insert, exists_eq_or_imp]
      constructor
      · rintro (h | h | ⟨_, h⟩)
        · exact Or.inr h
        · rcases h with h1 | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inl h
    · intro u v
      rw [via_new_edge' _ x w.1 u.1 v.1 w.2.symm, ih.2 u v, ih.2 u w, ih.2 w v]
      have hux : (fromEdgeSet (starEdges x I ∪ liftEdgeSet x S)).Reachable u.1 x ↔
          ∃ a ∈ I, (fromEdgeSet S).Reachable a u := by
        rw [SimpleGraph.reachable_comm, ih.1 u]
      have hxv : (fromEdgeSet (starEdges x I ∪ liftEdgeSet x S)).Reachable x v.1 ↔
          ∃ b ∈ I, (fromEdgeSet S).Reachable b v := ih.1 v
      rw [hux, hxv]
      simp only [Finset.mem_insert, exists_eq_or_imp]
      constructor
      · rintro ((h | ⟨ha, hb⟩) | ⟨ha, hb | ⟨_, hb'⟩⟩ | ⟨ha | ⟨ha', _⟩, hb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr ha, Or.inr hb⟩
        · exact Or.inr ⟨Or.inr ha, Or.inl hb⟩
        · exact Or.inr ⟨Or.inr ha, Or.inr hb'⟩
        · exact Or.inr ⟨Or.inl ha.symm, Or.inr hb⟩
        · exact Or.inr ⟨Or.inr ha', Or.inr hb⟩
      · rintro (h | ⟨ha | ha, hb | hb⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inl (ha.symm.trans hb))
        · exact Or.inr (Or.inr ⟨Or.inl ha.symm, hb⟩)
        · exact Or.inr (Or.inl ⟨ha, Or.inl hb⟩)
        · exact Or.inl (Or.inr ⟨ha, hb⟩)

lemma isAcyclic_fromEdgeSet_insert_iff (F : Set (Sym2 V)) {a b : V} (hab : a ≠ b) (hnot : s(a, b) ∉ F) :
    (fromEdgeSet (insert s(a, b) F)).IsAcyclic ↔ (fromEdgeSet F).IsAcyclic ∧ ¬ (fromEdgeSet F).Reachable a b := by
  have heq_sup : fromEdgeSet (insert s(a, b) F) = fromEdgeSet F ⊔ SimpleGraph.edge a b := by
    rw [show insert s(a, b) F = F ∪ {s(a, b)} by ext e; simp [or_comm], fromEdgeSet_union]; rfl
  rw [heq_sup, isAcyclic_sup_fromEdgeSet_iff]
  constructor
  · rintro ⟨hac, h⟩; refine ⟨hac, fun hr => ?_⟩
    rcases h hr with heq | hadj
    · exact hab heq
    · exact hnot ((fromEdgeSet_adj _).mp hadj).1
  · rintro ⟨hac, hsep⟩; exact ⟨hac, fun hr => (hsep hr).elim⟩

lemma acyclic_star_union (x : V) (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    (fromEdgeSet (starEdges x I ∪ liftEdgeSet x S)).IsAcyclic ↔
    (fromEdgeSet S).IsAcyclic ∧ ∀ C ∈ compSets S, (I ∩ C).card ≤ 1 := by
  induction I using Finset.induction_on with
  | empty =>
    have he : starEdges x ∅ ∪ liftEdgeSet x S = liftEdgeSet x S := by ext e; simp [starEdges]
    rw [he, acyclic_liftEdgeSet]; simp
  | @insert w I hw ih =>
    have hins : starEdges x (insert w I) ∪ liftEdgeSet x S =
        insert s(x, w.1) (starEdges x I ∪ liftEdgeSet x S) := by
      ext e; simp [starEdges, or_assoc]
    have hnot : s(x, w.1) ∉ starEdges x I ∪ liftEdgeSet x S := by
      rintro (⟨v, hv, heq⟩ | ⟨e, _, heq⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hvw⟩ | ⟨_, hwx⟩
        · exact hw (Subtype.ext hvw ▸ hv)
        · exact w.2 hwx
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
          rcases heq with ⟨hax, _⟩ | ⟨_, hbx⟩
          · exact a.2 hax
          · exact b.2 hbx
    rw [hins, isAcyclic_fromEdgeSet_insert_iff _ w.2.symm hnot, ih, (reachable_star_union x S I).1 w]
    have hcard_iff : (∀ C ∈ compSets S, (insert w I ∩ C).card ≤ 1) ↔
        (∀ C ∈ compSets S, (I ∩ C).card ≤ 1) ∧ ¬ ∃ u ∈ I, (fromEdgeSet S).Reachable u w := by
      constructor
      · intro hall
        refine ⟨fun C hC => (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert w I))).trans (hall C hC), ?_⟩
        rintro ⟨u, huI, huw⟩
        have hCw : compOf S w ∈ compSets S := compSets_mem_iff.mpr ⟨w, rfl⟩
        have hu_mem : u ∈ insert w I ∩ compOf S w :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem huI, mem_compOf.mpr huw.symm⟩
        have hw_mem : w ∈ insert w I ∩ compOf S w :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self w I, self_mem_compOf S w⟩
        have hne : u ≠ w := fun h => hw (h ▸ huI)
        have h2 : 2 ≤ (insert w I ∩ compOf S w).card :=
          Finset.one_lt_card.mpr ⟨u, hu_mem, w, hw_mem, hne⟩
        have h1 := hall (compOf S w) hCw
        omega
      · rintro ⟨hall, hnone⟩ C hC
        by_cases hwC : w ∈ C
        · have hCeq : compOf S w = C := compSets_eq_of_mem hC hwC
          have hinter : insert w I ∩ C = {w} := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | huI, huC⟩
              · rfl
              · exact (hnone ⟨u, huI, (mem_compOf.mp (hCeq.symm ▸ huC)).symm⟩).elim
            · rintro rfl; exact ⟨Or.inl rfl, hwC⟩
          simp [hinter]
        · have hinter : insert w I ∩ C = I ∩ C := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hwC (h ▸ h2)), h2⟩,
                   fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          rw [hinter]; exact hall C hC
    tauto

/-- Embedding a component `C : Finset V'` into `Finset V`. -/
def embComp (x : V) (C : Finset {v : V // v ≠ x}) : Finset V :=
  C.map ⟨Subtype.val, Subtype.val_injective⟩

lemma compWeight_embComp (x : V) (μ : V → ℝ) (C : Finset {v : V // v ≠ x}) :
    compWeight μ (embComp x C) = 1 + ∑ v ∈ C, μ v.1 := by
  dsimp [compWeight, embComp]; rw [Finset.sum_map]; rfl

lemma compOf_star_union_x (x : V) (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    compOf (starEdges x I ∪ liftEdgeSet x S) x = insert x (U.biUnion (embComp x)) := by
  intro U
  ext y; rw [mem_compOf, Finset.mem_insert, Finset.mem_biUnion]
  by_cases hy : y = x
  · subst hy; simp [SimpleGraph.Reachable.refl]
  · simp only [hy, false_or]
    have hr := (reachable_star_union x S I).1 ⟨y, hy⟩
    rw [hr]
    constructor
    · rintro ⟨u, huI, huy⟩
      refine ⟨compOf S ⟨y, hy⟩, Finset.mem_filter.mpr ⟨compSets_mem_iff.mpr ⟨⟨y, hy⟩, rfl⟩,
        ⟨u, Finset.mem_inter.mpr ⟨huI, mem_compOf.mpr huy.symm⟩⟩⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨⟨y, hy⟩, self_mem_compOf S ⟨y, hy⟩, rfl⟩
    · rintro ⟨C, hCU, hyC⟩
      obtain ⟨hCS, ⟨u, hu⟩⟩ := Finset.mem_filter.mp hCU
      obtain ⟨huI, huC⟩ := Finset.mem_inter.mp hu
      simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk] at hyC
      obtain ⟨v, hvC, hvy⟩ := hyC
      have hv_eq : v = ⟨y, hy⟩ := Subtype.ext hvy
      subst hv_eq
      have hCu : compOf S u = C := compSets_eq_of_mem hCS huC
      exact ⟨u, huI, mem_compOf.mp (hCu.symm ▸ hvC)⟩

lemma compWeight_star_union_x (x : V) (μ : V → ℝ)
    (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    compWeight μ (compOf (starEdges x I ∪ liftEdgeSet x S) x) =
      1 + μ x + ∑ C ∈ U, ∑ v ∈ C, μ v.1 := by
  intro U
  rw [compOf_star_union_x x S I]
  unfold compWeight
  have hxnot : x ∉ U.biUnion (embComp x) := by
    rw [Finset.mem_biUnion]; rintro ⟨C, _, hxC⟩
    simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk] at hxC
    obtain ⟨v, _, hvx⟩ := hxC; exact v.2 hvx
  rw [Finset.sum_insert hxnot]
  have hdisj : (U : Set (Finset {v : V // v ≠ x})).PairwiseDisjoint (embComp x) := by
    intro C₁ h₁ C₂ h₂ hne
    have hdj := compSets_pairwise_disjoint S (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
    simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk] at hy1 hy2
    obtain ⟨v₁, hv₁, rfl⟩ := hy1; obtain ⟨v₂, hv₂, heq⟩ := hy2
    exact Finset.disjoint_left.mp hdj hv₁ (Subtype.ext heq ▸ hv₂)
  rw [Finset.sum_biUnion hdisj]
  have hsum : ∑ C ∈ U, ∑ y ∈ embComp x C, μ y = ∑ C ∈ U, ∑ v ∈ C, μ v.1 :=
    Finset.sum_congr rfl fun C _ => by dsimp [embComp]; rw [Finset.sum_map]; rfl
  rw [hsum]; ring

lemma compOf_star_union_sub_not_mem (x : V) (S : Set (Sym2 {v : V // v ≠ x}))
    (I : Finset {v : V // v ≠ x}) (u : {v : V // v ≠ x})
    (hu : ¬ (I ∩ compOf S u).Nonempty) :
    compOf (starEdges x I ∪ liftEdgeSet x S) u.1 = embComp x (compOf S u) := by
  ext y; rw [mem_compOf]
  have hnot_u : ¬ ∃ a ∈ I, (fromEdgeSet S).Reachable a u := by
    rintro ⟨a, haI, hau⟩
    exact hu ⟨a, Finset.mem_inter.mpr ⟨haI, mem_compOf.mpr hau.symm⟩⟩
  by_cases hy : y = x
  · rcases hy.symm with rfl
    simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hr; exact (hnot_u ((reachable_star_union x S I).1 u |>.mp hr.symm)).elim
    · rintro ⟨v, _, hvx⟩; exact (v.2 hvx).elim
  · rw [(reachable_star_union x S I).2 u ⟨y, hy⟩]
    simp only [hnot_u, false_and, or_false, embComp, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hr; exact ⟨⟨y, hy⟩, mem_compOf.mpr hr, rfl⟩
    · rintro ⟨v, hv, hvy⟩
      have : v = ⟨y, hy⟩ := Subtype.ext hvy
      subst this; exact mem_compOf.mp hv

lemma compSets_star_union (x : V) (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    let F_all := starEdges x I ∪ liftEdgeSet x S
    compSets F_all = insert (compOf F_all x) ((compSets S \ U).image (embComp x)) ∧
    compOf F_all x ∉ (compSets S \ U).image (embComp x) := by
  intro U F_all
  have hnot_mem : compOf F_all x ∉ (compSets S \ U).image (embComp x) := by
    rw [Finset.mem_image]; rintro ⟨C, _, hCeq⟩
    have hx := self_mem_compOf F_all x
    rw [← hCeq] at hx
    simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    obtain ⟨v, _, hvx⟩ := hx; exact v.2 hvx
  refine ⟨?_, hnot_mem⟩
  ext D; rw [compSets_mem_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y = x
    · subst hy; exact Or.inl rfl
    · by_cases htouch : (I ∩ compOf S ⟨y, hy⟩).Nonempty
      · left; apply compOf_eq_iff.mpr
        obtain ⟨a, ha⟩ := htouch
        exact ((reachable_star_union x S I).1 ⟨y, hy⟩ |>.mpr
          ⟨a, (Finset.mem_inter.mp ha).1, (mem_compOf.mp (Finset.mem_inter.mp ha).2).symm⟩).symm
      · right
        refine ⟨compOf S ⟨y, hy⟩, Finset.mem_sdiff.mpr ⟨compSets_mem_iff.mpr ⟨⟨y, hy⟩, rfl⟩,
          fun hm => htouch (Finset.mem_filter.mp hm).2⟩, ?_⟩
        exact (compOf_star_union_sub_not_mem x S I ⟨y, hy⟩ htouch).symm
  · rintro (rfl | ⟨C, hC, rfl⟩)
    · exact ⟨x, rfl⟩
    · obtain ⟨hCS, hCnU⟩ := Finset.mem_sdiff.mp hC
      obtain ⟨u, rfl⟩ := compSets_mem_iff.mp hCS
      have hnot : ¬ (I ∩ compOf S u).Nonempty := fun h =>
        hCnU (Finset.mem_filter.mpr ⟨compSets_mem_iff.mpr ⟨u, rfl⟩, h⟩)
      exact ⟨u.1, compOf_star_union_sub_not_mem x S I u hnot⟩

lemma embComp_inj (x : V) : Function.Injective (embComp x) := by
  intro C₁ C₂ h
  ext v
  have hv := Finset.ext_iff.mp h v.1
  simp only [embComp, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hv
  constructor
  · intro h1; obtain ⟨w, hw, h2, hweq⟩ := hv.mp ⟨v.1, v.2, h1, rfl⟩
    have : (⟨w, hw⟩ : {y : V // y ≠ x}) = v := Subtype.ext hweq; rwa [← this]
  · intro h2; obtain ⟨w, hw, h1, hweq⟩ := hv.mpr ⟨v.1, v.2, h2, rfl⟩
    have : (⟨w, hw⟩ : {y : V // y ≠ x}) = v := Subtype.ext hweq; rwa [← this]

lemma prod_compWeight_star_union_erase_x (x : V) (μ : V → ℝ)
    (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    let F_all := starEdges x I ∪ liftEdgeSet x S
    ∏ C ∈ (compSets F_all).erase (compOf F_all x), compWeight μ C =
      ∏ C ∈ compSets S \ U, (1 + ∑ v ∈ C, μ v.1) := by
  intro U F_all
  obtain ⟨hcs, hnot⟩ := compSets_star_union x S I
  rw [hcs, Finset.erase_insert hnot, Finset.prod_image (fun _ _ _ _ h => embComp_inj x h)]
  exact Finset.prod_congr rfl fun C _ => compWeight_embComp x μ C

lemma prod_compWeight_star_union (x : V) (μ : V → ℝ)
    (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    let F_all := starEdges x I ∪ liftEdgeSet x S
    ∏ C ∈ compSets F_all, compWeight μ C =
      (1 + μ x + ∑ C ∈ U, ∑ v ∈ C, μ v.1) * ∏ C ∈ compSets S \ U, (1 + ∑ v ∈ C, μ v.1) := by
  intro U F_all
  have hxmem : compOf F_all x ∈ compSets F_all := compSets_mem_iff.mpr ⟨x, rfl⟩
  rw [← Finset.mul_prod_erase (compSets F_all) (compWeight μ) hxmem,
      compWeight_star_union_x x μ S I, prod_compWeight_star_union_erase_x x μ S I]

lemma prod_compWeight_star_union_erase_x_u (x : V) (μ : V → ℝ)
    (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) (u : {v : V // v ≠ x})
    (hu : ¬ (I ∩ compOf S u).Nonempty) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    let F_all := starEdges x I ∪ liftEdgeSet x S
    ∏ C ∈ ((compSets F_all).erase (compOf F_all x)).erase (compOf F_all u.1), compWeight μ C =
      ∏ C ∈ (compSets S \ U).erase (compOf S u), (1 + ∑ v ∈ C, μ v.1) := by
  intro U F_all
  obtain ⟨hcs, hnot⟩ := compSets_star_union x S I
  rw [hcs, Finset.erase_insert hnot, compOf_star_union_sub_not_mem x S I u hu]
  have her : ((compSets S \ U).image (embComp x)).erase (embComp x (compOf S u)) =
      ((compSets S \ U).erase (compOf S u)).image (embComp x) := by
    ext D; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, C, hC, rfl⟩; exact ⟨C, ⟨fun h => hne (h ▸ rfl), hC⟩, rfl⟩
    · rintro ⟨C, ⟨hne, hC⟩, rfl⟩; exact ⟨fun h => hne (embComp_inj x h), C, hC, rfl⟩
  rw [her, Finset.prod_image (fun _ _ _ _ h => embComp_inj x h)]
  exact Finset.prod_congr rfl fun C _ => compWeight_embComp x μ C

lemma prod_compWeight_star_union_erase_u (x : V) (μ : V → ℝ)
    (S : Set (Sym2 {v : V // v ≠ x})) (I : Finset {v : V // v ≠ x}) (u : {v : V // v ≠ x})
    (hu : ¬ (I ∩ compOf S u).Nonempty) :
    let U := (compSets S).filter fun C => (I ∩ C).Nonempty
    let F_all := starEdges x I ∪ liftEdgeSet x S
    ∏ C ∈ (compSets F_all).erase (compOf F_all u.1), compWeight μ C =
      (1 + μ x + ∑ C ∈ U, ∑ v ∈ C, μ v.1) * ∏ C ∈ (compSets S \ U).erase (compOf S u), (1 + ∑ v ∈ C, μ v.1) := by
  intro U F_all
  have hne : compOf F_all x ≠ compOf F_all u.1 := by
    intro heq
    have hr := compOf_eq_iff.mp heq
    obtain ⟨a, haI, hau⟩ := (reachable_star_union x S I).1 u |>.mp hr
    exact hu ⟨a, Finset.mem_inter.mpr ⟨haI, mem_compOf.mpr hau.symm⟩⟩
  have hxmem : compOf F_all x ∈ (compSets F_all).erase (compOf F_all u.1) :=
    Finset.mem_erase.mpr ⟨hne, compSets_mem_iff.mpr ⟨x, rfl⟩⟩
  rw [← Finset.mul_prod_erase ((compSets F_all).erase (compOf F_all u.1)) (compWeight μ) hxmem,
      compWeight_star_union_x x μ S I]
  have heq_er : ((compSets F_all).erase (compOf F_all u.1)).erase (compOf F_all x) =
      ((compSets F_all).erase (compOf F_all x)).erase (compOf F_all u.1) := by
    ext C; simp [and_left_comm]
  rw [heq_er, prod_compWeight_star_union_erase_x_u x μ S I u hu]

end GraphLifting

/-! ### Part 3: Clean Vertex Removal `remE`, `remBeta`, and Master Sum-Splitting Theorem -/

section VertexRemoval

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-incident edge indices of `E` with respect to vertex `x`. -/
def outIdxList (E : List (WEdge V)) (x : V) : List (Fin E.length) :=
  (List.finRange E.length).filter fun i => decide ((E.get i).1 ≠ x ∧ (E.get i).2.1 ≠ x)

/-- Edges of `E` not incident to `x`, restricted to `{v : V // v ≠ x}`. -/
def remE (E : List (WEdge V)) (x : V) : List (WEdge {v : V // v ≠ x}) :=
  (outIdxList E x).attach.map fun ⟨i, hi⟩ =>
    have hmem := (List.mem_filter.mp hi).2
    have hne : (E.get i).1 ≠ x ∧ (E.get i).2.1 ≠ x := by simpa using hmem
    (⟨(E.get i).1, hne.1⟩, ⟨(E.get i).2.1, hne.2⟩, (E.get i).2.2)

/-- Weight of the edge between `x` and `v` in `E` (or `0` if absent). -/
def remBeta (E : List (WEdge V)) (x : V) (v : {v : V // v ≠ x}) : ℝ :=
  ∑ i : Fin E.length, if s((E.get i).1, (E.get i).2.1) = s(x, v.1) then (E.get i).2.2 else 0

lemma remBeta_nonneg (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2) (x : V)
    (v : {v : V // v ≠ x}) : 0 ≤ remBeta E x v :=
  Finset.sum_nonneg fun i _ => by split_ifs; exact hw _ (List.get_mem E i); exact le_rfl

lemma hw_remE (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2) (x : V) :
    ∀ e ∈ remE E x, 0 ≤ e.2.2 := by
  intro e he
  unfold remE at he
  rw [List.mem_map] at he
  obtain ⟨⟨i, _⟩, _, rfl⟩ := he
  exact hw _ (List.get_mem E i)

lemma cleanW_remE (E : List (WEdge V)) (hc : cleanW E) (x : V) : cleanW (remE E x) := by
  refine ⟨?_, ?_⟩
  · intro e he
    unfold remE at he; rw [List.mem_map] at he
    obtain ⟨⟨i, _⟩, _, rfl⟩ := he
    intro h; exact hc.1 _ (List.get_mem E i) (congrArg Subtype.val h)
  · -- Injectivity of `i ↦ s(e_i)` on `outIdxList E x` from `hc.2`!
    unfold remE
    rw [List.map_map]
    have hnodup_idx : (outIdxList E x).Nodup := (List.nodup_finRange E.length).filter _
    have hnodup_att : (outIdxList E x).attach.Nodup := List.Nodup.attach hnodup_idx
    refine List.Nodup.map ?_ hnodup_att
    intro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
    have hsym : s((E.get i₁).1, (E.get i₁).2.1) = s((E.get i₂).1, (E.get i₂).2.1) := by
      have := congrArg (Sym2.map Subtype.val) heq
      simpa using this
    have hi_eq : i₁ = i₂ := by
      have hnd := hc.2
      rw [List.nodup_iff_injective_get] at hnd
      have hget : (E.map fun e => s(e.1, e.2.1)).get (i₁.cast (List.length_map _).symm) =
          (E.map fun e => s(e.1, e.2.1)).get (i₂.cast (List.length_map _).symm) := by
        simpa using hsym
      have hcast := hnd hget
      exact Fin.cast_injective _ hcast
    exact Subtype.ext hi_eq

/-- Master sum-splitting theorem for vertex removal on `cleanW E`:
    any sum over `F : Finset (Fin E.length)` of an acyclic functional depending only on
    `(F', I)` splits into a double sum over `F' : Finset (Fin (remE E x).length)` and
    `I : Finset {v : V // v ≠ x}` with weight `edgeWeight (remE E x) F' * ∏ v ∈ I, remBeta E x v`! -/
lemma sum_split_vertex_removal (E : List (WEdge V)) (hc : cleanW E) (x : V)
    (Φ : Set (Sym2 V) → ℝ) :
    (∑ F : Finset (Fin E.length), edgeWeight E F * Φ (edgeSub E F)) =
    ∑ F' : Finset (Fin (remE E x).length), ∑ I : Finset {v : V // v ≠ x},
      edgeWeight (remE E x) F' * (∏ v ∈ I, remBeta E x v) *
        Φ (starEdges x I ∪ liftEdgeSet x (edgeSub (remE E x) F')) := by
  classical
  -- Partition `Fin E.length` into `outSet` (neither endpoint is `x`) and `xSet` (one endpoint is `x`).
  let outSet : Finset (Fin E.length) := Finset.univ.filter fun i => (E.get i).1 ≠ x ∧ (E.get i).2.1 ≠ x
  let xSet : Finset (Fin E.length) := Finset.univ.filter fun i => (E.get i).1 = x ∨ (E.get i).2.1 = x
  have hdisj_set : Disjoint outSet xSet :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 => h2.elim h1.1 h1.2
  have hunion_set : outSet ∪ xSet = Finset.univ := by
    ext i; simp only [outSet, xSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  -- Bijection `Fin (remE E x).length ≃ outSet`
  have hlen : (remE E x).length = (outIdxList E x).length := by simp [remE]
  have hmem_out (i : Fin E.length) : i ∈ outIdxList E x ↔ i ∈ outSet := by
    simp [outIdxList, outSet]
  have hnodup_out : (outIdxList E x).Nodup := (List.nodup_finRange E.length).filter _
  let embOut : Fin (remE E x).length → Fin E.length := fun k => (outIdxList E x).get (k.cast hlen)
  have hembOut_inj : Function.Injective embOut := fun k₁ k₂ h => by
    have := List.Nodup.get_inj_iff hnodup_out |>.mp h
    exact Fin.cast_injective _ this
  have hembOut_mem (k : Fin (remE E x).length) : embOut k ∈ outSet :=
    (hmem_out _).mp (List.get_mem _ _)
  have hembOut_edge (k : Fin (remE E x).length) :
      ((remE E x).get k).1.1 = (E.get (embOut k)).1 ∧
      ((remE E x).get k).2.1.1 = (E.get (embOut k)).2.1 ∧
      ((remE E x).get k).2.2 = (E.get (embOut k)).2.2 := by
    simp only [List.get_eq_getElem]
    simp [remE, embOut]
    exact ⟨rfl, rfl, rfl⟩
  -- Neighbor map on `xSet`: each `i ∈ xSet` has a unique endpoint `nbr i : {v : V // v ≠ x}`!
  have hnbr_ne (i : Fin E.length) (hi : i ∈ xSet) :
      (if (E.get i).1 = x then (E.get i).2.1 else (E.get i).1) ≠ x := by
    have hnl : (E.get i).1 ≠ (E.get i).2.1 := hc.1 _ (List.get_mem E i)
    rcases (Finset.mem_filter.mp hi).2 with h1 | h2
    · rw [if_pos h1]; intro h2; exact hnl (h1.trans h2.symm)
    · by_cases h1 : (E.get i).1 = x
      · exact (hnl (h1.trans h2.symm)).elim
      · rw [if_neg h1]; exact h1
  let nbr : (i : Fin E.length) → i ∈ xSet → {v : V // v ≠ x} := fun i hi =>
    ⟨if (E.get i).1 = x then (E.get i).2.1 else (E.get i).1, hnbr_ne i hi⟩
  have hsym_nbr (i : Fin E.length) (hi : i ∈ xSet) :
      s((E.get i).1, (E.get i).2.1) = s(x, (nbr i hi).1) := by
    dsimp only [nbr]
    rcases (Finset.mem_filter.mp hi).2 with h1 | h2
    · rw [if_pos h1, h1]
    · by_cases h1 : (E.get i).1 = x
      · exact (hc.1 _ (List.get_mem E i) (h1.trans h2.symm)).elim
      · rw [if_neg h1, h2, Sym2.eq_swap]
  have hidx_inj : ∀ i₁ i₂ : Fin E.length,
      s((E.get i₁).1, (E.get i₁).2.1) = s((E.get i₂).1, (E.get i₂).2.1) → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hnd := hc.2; rw [List.nodup_iff_injective_get] at hnd
    have hget : (E.map fun e => s(e.1, e.2.1)).get (i₁.cast (List.length_map _).symm) =
        (E.map fun e => s(e.1, e.2.1)).get (i₂.cast (List.length_map _).symm) := by simpa using heq
    exact Fin.cast_injective _ (hnd hget)
  have hbeta_eq (i : Fin E.length) (hi : i ∈ xSet) : remBeta E x (nbr i hi) = (E.get i).2.2 := by
    unfold remBeta
    rw [Finset.sum_eq_single i]
    · rw [if_pos (hsym_nbr i hi)]
    · intro j _ hji; rw [if_neg (fun h => hji (hidx_inj j i (h.trans (hsym_nbr i hi).symm)))]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hbeta_zero (v : {v : V // v ≠ x}) (hv : ∀ i (hi : i ∈ xSet), nbr i hi ≠ v) :
      remBeta E x v = 0 := by
    unfold remBeta; refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hsym
    have hi : i ∈ xSet := by
      have hmem : x ∈ s((E.get i).1, (E.get i).2.1) := hsym ▸ Sym2.mem_mk_left x v.1
      rw [Sym2.mem_iff] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem.imp Eq.symm Eq.symm⟩
    have heq : s(x, (nbr i hi).1) = s(x, v.1) := (hsym_nbr i hi).symm.trans hsym
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv i hi (Subtype.ext h2)
    · exact v.2 h1.symm
  -- Split `∑ F` into `∑ F' : Finset (Fin (remE E x).length), ∑ Fx ∈ xSet.powerset`!
  let mapOut (F' : Finset (Fin (remE E x).length)) : Finset (Fin E.length) :=
    F'.map ⟨embOut, hembOut_inj⟩
  have hmapOut_sub (F' : Finset (Fin (remE E x).length)) : mapOut F' ⊆ outSet := by
    intro i hi; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi; exact hembOut_mem k
  have hbij_F :
      (∑ F : Finset (Fin E.length), edgeWeight E F * Φ (edgeSub E F)) =
      ∑ F' : Finset (Fin (remE E x).length), ∑ Fx ∈ xSet.powerset,
        edgeWeight E (mapOut F' ∪ Fx) * Φ (edgeSub E (mapOut F' ∪ Fx)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun F _ => (Finset.univ.filter fun k => embOut k ∈ F, F ∩ xSet)) ?_ ?_ ?_ ?_
    · intro F _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro F₁ _ F₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      ext i
      have hi_u : i ∈ outSet ∪ xSet := hunion_set ▸ Finset.mem_univ i
      rcases Finset.mem_union.mp hi_u with ho | hx
      · obtain ⟨k, hk⟩ : ∃ k : Fin (remE E x).length, embOut k = i := by
          have hm : i ∈ outIdxList E x := (hmem_out i).mpr ho
          obtain ⟨n, hn, hget⟩ := List.getElem_of_mem hm
          exact ⟨⟨n, hlen.symm ▸ hn⟩, hget⟩
        subst hk
        have := Finset.ext_iff.mp h1 k
        simpa using this
      · have := Finset.ext_iff.mp h2 i
        simpa [hx] using this
    · rintro ⟨F', Fx⟩ hmem
      have hFx : Fx ⊆ xSet := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).2
      refine ⟨mapOut F' ∪ Fx, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          mapOut, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨k', hk', heq⟩ | hkx)
          · exact hembOut_inj heq ▸ hk'
          · exact (Finset.disjoint_left.mp hdisj_set (hembOut_mem k) (hFx hkx)).elim
        · intro hk; exact Or.inl ⟨k, hk, rfl⟩
      · ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hi⟩
          · exact (Finset.disjoint_left.mp hdisj_set (hmapOut_sub F' h1) hi).elim
          · exact h2
        · intro hi; exact ⟨Or.inr hi, hFx hi⟩
    · intro F _
      have hrec : mapOut (Finset.univ.filter fun k => embOut k ∈ F) ∪ F ∩ xSet = F := by
        ext i; simp only [Finset.mem_union, mapOut, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_inter]
        constructor
        · rintro (⟨k, hk, rfl⟩ | ⟨h1, _⟩)
          · exact hk
          · exact h1
        · intro hiF
          have hi_u : i ∈ outSet ∪ xSet := hunion_set ▸ Finset.mem_univ i
          rcases Finset.mem_union.mp hi_u with ho | hx
          · obtain ⟨n, hn, hget⟩ := List.getElem_of_mem ((hmem_out i).mpr ho)
            exact Or.inl ⟨⟨n, hlen.symm ▸ hn⟩, by rwa [show embOut ⟨n, hlen.symm ▸ hn⟩ = i from hget], hget⟩
          · exact Or.inr ⟨hiF, hx⟩
      rw [hrec]
  rw [hbij_F]
  refine Finset.sum_congr rfl fun F' _ => ?_
  -- Map `Fx ∈ xSet.powerset` to `I := Fx.attach.image fun ⟨i, hi⟩ => nbr i (hFx hi)` inside `Finset.univ : Finset (Finset V')`!
  let nbrSet : Finset {v : V // v ≠ x} := xSet.attach.image fun ⟨i, hi⟩ => nbr i hi
  have hinner_eq :
      (∑ Fx ∈ xSet.powerset, edgeWeight E (mapOut F' ∪ Fx) * Φ (edgeSub E (mapOut F' ∪ Fx))) =
      ∑ I ∈ nbrSet.powerset, edgeWeight (remE E x) F' * (∏ v ∈ I, remBeta E x v) *
        Φ (starEdges x I ∪ liftEdgeSet x (edgeSub (remE E x) F')) := by
    refine Finset.sum_bij
      (fun Fx hFx => Fx.attach.image fun ⟨i, hi⟩ => nbr i (Finset.mem_powerset.mp hFx hi)) ?_ ?_ ?_ ?_
    · intro Fx hFx
      refine Finset.mem_powerset.mpr fun v hv => ?_
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_powerset.mp hFx hi⟩, Finset.mem_attach _ _, rfl⟩
    · intro Fx₁ h1 Fx₂ h2 heq
      ext i; constructor
      · intro hi1
        have hm : nbr i (Finset.mem_powerset.mp h1 hi1) ∈
            Fx₂.attach.image fun ⟨j, hj⟩ => nbr j (Finset.mem_powerset.mp h2 hj) :=
          heq ▸ Finset.mem_image.mpr ⟨⟨i, hi1⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨⟨j, hj2⟩, _, hjeq⟩ := Finset.mem_image.mp hm
        have hsym := (hsym_nbr j (Finset.mem_powerset.mp h2 hj2)).trans
          ((congrArg (fun v : {v : V // v ≠ x} => s(x, v.1)) hjeq).trans
            (hsym_nbr i (Finset.mem_powerset.mp h1 hi1)).symm)
        exact hidx_inj j i hsym ▸ hj2
      · intro hi2
        have hm : nbr i (Finset.mem_powerset.mp h2 hi2) ∈
            Fx₁.attach.image fun ⟨j, hj⟩ => nbr j (Finset.mem_powerset.mp h1 hj) :=
          heq.symm ▸ Finset.mem_image.mpr ⟨⟨i, hi2⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨⟨j, hj1⟩, _, hjeq⟩ := Finset.mem_image.mp hm
        have hsym := (hsym_nbr j (Finset.mem_powerset.mp h1 hj1)).trans
          ((congrArg (fun v : {v : V // v ≠ x} => s(x, v.1)) hjeq).trans
            (hsym_nbr i (Finset.mem_powerset.mp h2 hi2)).symm)
        exact hidx_inj j i hsym ▸ hj1
    · intro I hI
      have hIsub := Finset.mem_powerset.mp hI
      let Fx : Finset (Fin E.length) := xSet.filter fun i => ∃ hi : i ∈ xSet, nbr i hi ∈ I
      have hFx_sub : Fx ⊆ xSet := Finset.filter_subset _ _
      refine ⟨Fx, Finset.mem_powerset.mpr hFx_sub, ?_⟩
      ext v; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hiFx, rfl⟩
        obtain ⟨hi', hmem⟩ := (Finset.mem_filter.mp hiFx).2
        exact hmem
      · intro hvI
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp (hIsub hvI)
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hi, hvI⟩, rfl⟩
    · intro Fx hFx
      have hFx_sub := Finset.mem_powerset.mp hFx
      have hdj : Disjoint (mapOut F') Fx :=
        hdisj_set.mono (hmapOut_sub F') hFx_sub
      have hwt_out : edgeWeight E (mapOut F') = edgeWeight (remE E x) F' := by
        unfold edgeWeight mapOut; rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun k _ => (hembOut_edge k).2.2.symm
      have hwt_x : edgeWeight E Fx =
          ∏ v ∈ Fx.attach.image (fun ⟨i, hi⟩ => nbr i (hFx_sub hi)), remBeta E x v := by
        rw [Finset.prod_image]
        · unfold edgeWeight
          rw [← Finset.prod_attach Fx]
          exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ => (hbeta_eq i (hFx_sub hi)).symm
        · intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ heq
          have hsym := (hsym_nbr i₁ (hFx_sub hi₁)).trans
            ((congrArg (fun v : {v : V // v ≠ x} => s(x, v.1)) heq).trans
              (hsym_nbr i₂ (hFx_sub hi₂)).symm)
          exact Subtype.ext (hidx_inj i₁ i₂ hsym)
      have hwt : edgeWeight E (mapOut F' ∪ Fx) =
          edgeWeight (remE E x) F' * ∏ v ∈ Fx.attach.image (fun ⟨i, hi⟩ => nbr i (hFx_sub hi)), remBeta E x v := by
        unfold edgeWeight; rw [Finset.prod_union hdj]; exact congrArg₂ (· * ·) hwt_out hwt_x
      have hedge : edgeSub E (mapOut F' ∪ Fx) =
          starEdges x (Fx.attach.image (fun ⟨i, hi⟩ => nbr i (hFx_sub hi))) ∪
            liftEdgeSet x (edgeSub (remE E x) F') := by
        ext e; simp only [edgeSub, Set.mem_setOf_eq, Finset.mem_union, Set.mem_union,
          starEdges, liftEdgeSet, Set.mem_image, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨i, hi | hi, rfl⟩
          · right
            obtain ⟨k, hk, hki⟩ := Finset.mem_map.mp hi
            dsimp only [Function.Embedding.coeFn_mk] at hki
            subst hki
            refine ⟨s(((remE E x).get k).1, ((remE E x).get k).2.1), ⟨k, hk, rfl⟩, ?_⟩
            simp only [Sym2.map_mk, (hembOut_edge k).1, (hembOut_edge k).2.1]
          · left
            exact ⟨nbr i (hFx_sub hi), ⟨⟨i, hi⟩, rfl⟩, hsym_nbr i (hFx_sub hi)⟩
        · rintro (⟨v, ⟨⟨i, hi⟩, rfl⟩, rfl⟩ | ⟨e', ⟨k, hk, rfl⟩, rfl⟩)
          · exact ⟨i, Or.inr hi, hsym_nbr i (hFx_sub hi)⟩
          · refine ⟨embOut k, Or.inl (Finset.mem_map.mpr ⟨k, hk, rfl⟩), ?_⟩
            simp only [Sym2.map_mk, (hembOut_edge k).1, (hembOut_edge k).2.1]
      rw [hwt, hedge]
  rw [hinner_eq]
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hInot => ?_
  have hex : ∃ v ∈ I, v ∉ nbrSet := by
    by_contra hall; push Not at hall
    exact hInot (Finset.mem_powerset.mpr hall)
  obtain ⟨v, hvI, hvn⟩ := hex
  have hbv : remBeta E x v = 0 := hbeta_zero v fun i hi heq =>
    hvn (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, heq⟩)
  rw [Finset.prod_eq_zero hvI hbv, mul_zero, zero_mul]

/-! ### Part 4: All 7 Exact Combinatorial Identities of `lem:remove` and `lem:step` -/

lemma forestR_remove (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) (x : V) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    let S := 1 + μ x + rMv E' μ' β (fun v => μ v.1)
    forestR E μ = forestR E' μ' * S := by
  classical
  intro E' β μ' S
  have hZ' := (forestR_pos E' (hw_remE E hw x) μ' (fun v => add_nonneg (hμ v.1) (remBeta_nonneg E hw x v))).ne'
  have hL : forestR E μ =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (∏ C ∈ compSets (edgeSub E F), compWeight μ C) 0 := by
    unfold forestR; refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic) (Classical.propDecidable _)
      (∏ C ∈ compSets S, compWeight μ C) 0)]
  have hinner (F' : Finset (Fin E'.length)) :
      (∑ I : Finset {v : V // v ≠ x},
        edgeWeight E' F' * (∏ v ∈ I, β v) *
          @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic)
            (Classical.propDecidable _)
            (∏ C ∈ compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')), compWeight μ C) 0) =
      @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic) (Classical.propDecidable _)
        (edgeWeight E' F' *
          ((1 + μ x) * (∏ C ∈ compSets (edgeSub E' F'), compWeight μ' C) +
           ∑ C₀ ∈ compSets (edgeSub E' F'),
             (∑ v ∈ C₀, β v) * (∑ v ∈ C₀, μ v.1) *
               ∏ C ∈ (compSets (edgeSub E' F')).erase C₀, compWeight μ' C)) 0 := by
    by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
    · rw [if_pos hF']
      let cs := compSets (edgeSub E' F')
      have hterm (I : Finset {v : V // v ≠ x}) :
          edgeWeight E' F' * (∏ v ∈ I, β v) *
            @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic)
              (Classical.propDecidable _)
              (∏ C ∈ compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')), compWeight μ C) 0 =
          edgeWeight E' F' *
            @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
              ((∏ v ∈ I, β v) *
                ((1 + μ x + ∑ C ∈ cs.filter fun C => (I ∩ C).Nonempty, ∑ v ∈ C, μ v.1) *
                 ∏ C ∈ cs \ (cs.filter fun C => (I ∩ C).Nonempty), (1 + ∑ v ∈ C, μ v.1))) 0 := by
        rw [acyclic_star_union]
        by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
        · rw [if_pos ⟨hF', hg⟩, if_pos hg, prod_compWeight_star_union]; ring
        · rw [if_neg (fun h => hg h.2), if_neg hg]; ring
      rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
      congr 1
      rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
        (fun U => (1 + μ x + ∑ C ∈ U, ∑ v ∈ C, μ v.1) * ∏ C ∈ cs \ U, (1 + ∑ v ∈ C, μ v.1))]
      let aC (C : Finset {v : V // v ≠ x}) := 1 + ∑ v ∈ C, μ v.1
      let bC (C : Finset {v : V // v ≠ x}) := ∑ v ∈ C, β v
      let fC (C : Finset {v : V // v ≠ x}) := ∑ v ∈ C, μ v.1
      have hab (C : Finset {v : V // v ≠ x}) : aC C + bC C = compWeight μ' C := by
        dsimp [aC, bC, compWeight, μ']; rw [Finset.sum_add_distrib]; ring
      have hsp : ∑ U ∈ cs.powerset, (∏ C ∈ U, bC C) * ((1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ cs \ U, aC C) =
          (1 + μ x) * ∑ U ∈ cs.powerset, (∏ C ∈ U, bC C) * ∏ C ∈ cs \ U, aC C +
          ∑ U ∈ cs.powerset, (∑ C ∈ U, fC C) * ((∏ C ∈ U, bC C) * ∏ C ∈ cs \ U, aC C) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun U _ => by ring
      change ∑ U ∈ cs.powerset, (∏ C ∈ U, bC C) * ((1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ cs \ U, aC C) = _
      rw [hsp, sum_powerset_prod, sum_powerset_sum_mul_prod]
      simp_rw [hab]; congr 1; refine Finset.sum_congr rfl fun C₀ _ => by dsimp [fC, bC]; ring
    · rw [if_neg hF']
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [acyclic_star_union, if_neg (fun h => hF' h.1), mul_zero]
  rw [Finset.sum_congr rfl fun F' _ => hinner F']
  have hS_eq : forestR E' μ' * S =
      (1 + μ x) * forestR E' μ' +
      ∑ F' : Finset (Fin E'.length),
        @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E' F' *
            ∑ C₀ ∈ compSets (edgeSub E' F'),
              (∑ v ∈ C₀, β v) * (∑ v ∈ C₀, μ v.1) *
                ∏ C ∈ (compSets (edgeSub E' F')).erase C₀, compWeight μ' C) 0 := by
    dsimp [S]; rw [mul_add, rMv_eq_compSum, mul_div_cancel₀ _ hZ']; ring
  rw [hS_eq]; unfold forestR
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F' _ => by split_ifs <;> ring

lemma forestNNum_remove_xx (E : List (WEdge V)) (hc : cleanW E) (μ : V → ℝ) (x : V) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    forestNNum E μ x x = forestR E' μ' := by
  classical
  intro E' β μ'
  have hL : forestNNum E μ x x =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) x), compWeight μ C) 0 := by
    unfold forestNNum; refine Finset.sum_congr rfl fun F _ => by
      simp only [SimpleGraph.Reachable.refl, and_true]; split_ifs <;> ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic) (Classical.propDecidable _)
      (∏ C ∈ (compSets S).erase (compOf S x), compWeight μ C) 0)]
  unfold forestR
  refine Finset.sum_congr rfl fun F' _ => ?_
  by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
  · rw [if_pos hF']
    let cs := compSets (edgeSub E' F')
    have hterm (I : Finset {v : V // v ≠ x}) :
        edgeWeight E' F' * (∏ v ∈ I, β v) *
          @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic)
            (Classical.propDecidable _)
            (∏ C ∈ (compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) x), compWeight μ C) 0 =
        edgeWeight E' F' *
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ v ∈ I, β v) *
              ∏ C ∈ cs \ (cs.filter fun C => (I ∩ C).Nonempty), (1 + ∑ v ∈ C, μ v.1)) 0 := by
      rw [acyclic_star_union]
      by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
      · rw [if_pos ⟨hF', hg⟩, if_pos hg, prod_compWeight_star_union_erase_x]; ring
      · rw [if_neg (fun h => hg h.2), if_neg hg]; ring
    rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
    congr 1
    rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
        (fun U => ∏ C ∈ cs \ U, (1 + ∑ v ∈ C, μ v.1)),
        sum_powerset_prod]
    exact Finset.prod_congr rfl fun C _ => by dsimp [compWeight, μ']; rw [Finset.sum_add_distrib]; ring
  · rw [if_neg hF']
    exact Finset.sum_eq_zero fun I _ => by rw [acyclic_star_union, if_neg (fun h => hF' h.1), mul_zero]

lemma forestNNum_remove_xv (E : List (WEdge V)) (hc : cleanW E) (μ : V → ℝ)
    (x : V) (v : {v : V // v ≠ x}) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    forestNNum E μ x v.1 = ∑ u : {v : V // v ≠ x}, β u * forestNNum E' μ' u v := by
  classical
  intro E' β μ'
  have hL : forestNNum E μ x v.1 =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable x v.1)
          (Classical.propDecidable _)
          (∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) x), compWeight μ C) 0 := by
    unfold forestNNum; refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic ∧ (fromEdgeSet S).Reachable x v.1)
      (Classical.propDecidable _)
      (∏ C ∈ (compSets S).erase (compOf S x), compWeight μ C) 0)]
  have hR : (∑ u : {v : V // v ≠ x}, β u * forestNNum E' μ' u v) =
      ∑ F' : Finset (Fin E'.length),
        @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E' F' * (∑ u ∈ compOf (edgeSub E' F') v, β u) *
            ∏ C ∈ (compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') v), compWeight μ' C) 0 := by
    unfold forestNNum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F' _ => ?_
    by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
    · rw [if_pos hF']
      let Cv := compOf (edgeSub E' F') v
      have h1 (u : {v : V // v ≠ x}) :
          β u * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧ (fromEdgeSet (edgeSub E' F')).Reachable u v)
            (Classical.propDecidable _)
            (edgeWeight E' F' * ∏ C ∈ (compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') u), compWeight μ' C) 0 =
          @ite ℝ (u ∈ Cv) (Classical.propDecidable _)
            (β u * (edgeWeight E' F' * ∏ C ∈ (compSets (edgeSub E' F')).erase Cv, compWeight μ' C)) 0 := by
        by_cases hu : u ∈ Cv
        · have huv : (fromEdgeSet (edgeSub E' F')).Reachable u v := (mem_compOf.mp hu).symm
          rw [if_pos hu, if_pos ⟨hF', huv⟩, compOf_eq_iff.mpr huv]
        · rw [if_neg hu, if_neg (fun h => hu (mem_compOf.mpr h.2.symm)), mul_zero]
      rw [Finset.sum_congr rfl fun u _ => h1 u]
      have hsf : (∑ u : {v : V // v ≠ x}, @ite ℝ (u ∈ Cv) (Classical.propDecidable _)
          (β u * (edgeWeight E' F' * ∏ C ∈ (compSets (edgeSub E' F')).erase Cv, compWeight μ' C)) 0) =
          ∑ u ∈ Finset.univ.filter (fun u => u ∈ Cv),
            β u * (edgeWeight E' F' * ∏ C ∈ (compSets (edgeSub E' F')).erase Cv, compWeight μ' C) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ Cv <;> simp only [h, ↓reduceIte]
      rw [hsf]
      have hf : Finset.univ.filter (fun u => u ∈ Cv) = Cv := by ext u; simp
      rw [hf, ← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [Cv]; ring
    · rw [if_neg hF']; exact Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h => hF' h.1), mul_zero]
  rw [hR]; refine Finset.sum_congr rfl fun F' _ => ?_
  by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
  · rw [if_pos hF']
    let cs := compSets (edgeSub E' F')
    let Cv := compOf (edgeSub E' F') v
    have hCv_mem : Cv ∈ cs := compSets_mem_iff.mpr ⟨v, rfl⟩
    have hterm (I : Finset {v : V // v ≠ x}) :
        edgeWeight E' F' * (∏ u ∈ I, β u) *
          @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic ∧
            (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x v.1)
            (Classical.propDecidable _)
            (∏ C ∈ (compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) x), compWeight μ C) 0 =
        edgeWeight E' F' *
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ u ∈ I, β u) *
              if Cv ∈ cs.filter fun C => (I ∩ C).Nonempty then
                ∏ C ∈ cs \ (cs.filter fun C => (I ∩ C).Nonempty), (1 + ∑ w ∈ C, μ w.1)
              else 0) 0 := by
      rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).1 v]
      have hr_iff : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u v) ↔
          Cv ∈ cs.filter fun C => (I ∩ C).Nonempty := by
        simp only [Finset.mem_filter, hCv_mem, true_and, Finset.Nonempty, Finset.mem_inter, Cv, mem_compOf]
        exact ⟨fun ⟨u, huI, huv⟩ => ⟨u, huI, huv.symm⟩, fun ⟨u, huI, hvu⟩ => ⟨u, huI, hvu.symm⟩⟩
      by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
      · by_cases hCv : Cv ∈ cs.filter fun C => (I ∩ C).Nonempty
        · rw [if_pos ⟨⟨hF', hg⟩, hr_iff.mpr hCv⟩, if_pos hg, if_pos hCv,
              prod_compWeight_star_union_erase_x]; ring
        · rw [if_neg (fun h => hCv (hr_iff.mp h.2)), if_pos hg, if_neg hCv]; ring
      · rw [if_neg (fun h => hg h.1.2), if_neg hg]; ring
    rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
    rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
      (fun U => if Cv ∈ U then ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) else 0)]
    have hfilt : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
          if Cv ∈ U then ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) else 0) =
        ∑ U ∈ cs.powerset.filter (fun U => Cv ∈ U),
          (∏ C ∈ U, ∑ w ∈ C, β w) * ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hfilt, sum_powerset_mem cs (fun C => 1 + ∑ w ∈ C, μ w.1) (fun C => ∑ w ∈ C, β w) hCv_mem]
    have hprod : ∏ C ∈ cs.erase Cv, (1 + ∑ w ∈ C, μ w.1 + ∑ w ∈ C, β w) =
        ∏ C ∈ cs.erase Cv, compWeight μ' C :=
      Finset.prod_congr rfl fun C _ => by dsimp [compWeight, μ']; rw [Finset.sum_add_distrib]; ring
    rw [hprod]; ring
  · rw [if_neg hF']
    exact Finset.sum_eq_zero fun I _ => by rw [acyclic_star_union, if_neg (fun h => hF' h.1.1), mul_zero]

lemma r22Num_remove_xx (E : List (WEdge V)) (hc : cleanW E) (μ : V → ℝ)
    (x : V) (i j : {v : V // v ≠ x}) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    r22Num E μ x x i.1 j.1 = forestNNum E' μ' i j := by
  classical
  intro E' β μ'
  have hL : r22Num E μ x x i.1 j.1 =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i.1 j.1 ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable x i.1)
          (Classical.propDecidable _)
          (∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) x)).erase (compOf (edgeSub E F) i.1),
            compWeight μ C) 0 := by
    unfold r22Num; refine Finset.sum_congr rfl fun F _ => by
      by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i.1 j.1 ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable x i.1
      · rw [if_pos ⟨h.1, .rfl, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), if_neg h]; ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic ∧ (fromEdgeSet S).Reachable i.1 j.1 ∧ ¬ (fromEdgeSet S).Reachable x i.1)
      (Classical.propDecidable _)
      (∏ C ∈ ((compSets S).erase (compOf S x)).erase (compOf S i.1), compWeight μ C) 0)]
  unfold forestNNum
  refine Finset.sum_congr rfl fun F' _ => ?_
  by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j
  · rw [if_pos hF']
    let cs := compSets (edgeSub E' F')
    let Ci := compOf (edgeSub E' F') i
    have hCi_mem : Ci ∈ cs := compSets_mem_iff.mpr ⟨i, rfl⟩
    have hterm (I : Finset {v : V // v ≠ x}) :
        edgeWeight E' F' * (∏ u ∈ I, β u) *
          @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic ∧
            (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable i.1 j.1 ∧
            ¬ (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x i.1)
            (Classical.propDecidable _)
            (∏ C ∈ ((compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) x)).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) i.1), compWeight μ C) 0 =
        edgeWeight E' F' *
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ u ∈ I, β u) *
              if Ci ∉ cs.filter fun C => (I ∩ C).Nonempty then
                ∏ C ∈ (cs \ (cs.filter fun C => (I ∩ C).Nonempty)).erase Ci, (1 + ∑ w ∈ C, μ w.1)
              else 0) 0 := by
      rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).2 i j,
          (reachable_star_union x (edgeSub E' F') I).1 i]
      have hr_iff : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u i) ↔ (I ∩ Ci).Nonempty := by
        simp only [Finset.Nonempty, Finset.mem_inter, Ci, mem_compOf]
        exact ⟨fun ⟨u, huI, hui⟩ => ⟨u, huI, hui.symm⟩, fun ⟨u, huI, hiu⟩ => ⟨u, huI, hiu.symm⟩⟩
      have hCi_iff : Ci ∈ (cs.filter fun C => (I ∩ C).Nonempty) ↔ (I ∩ Ci).Nonempty := by
        simp [hCi_mem]
      by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
      · by_cases hno : ¬ (I ∩ Ci).Nonempty
        · rw [if_pos ⟨⟨hF'.1, hg⟩, Or.inl hF'.2, fun h => hno (hr_iff.mp h)⟩,
              if_pos hg, if_pos (fun hm => hno (hCi_iff.mp hm)),
              prod_compWeight_star_union_erase_x_u x μ (edgeSub E' F') I i hno]; ring
        · rw [if_neg (fun h => hno (by push Not at hno; exact (h.2.2 (hr_iff.mpr hno)).elim)),
              if_pos hg, if_neg (fun hm => hno (fun h => hm (hCi_iff.mpr h)))]; ring
      · rw [if_neg (fun h => hg h.1.2), if_neg hg]; ring
    rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
    congr 1
    rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
      (fun U => if Ci ∉ U then ∏ C ∈ (cs \ U).erase Ci, (1 + ∑ w ∈ C, μ w.1) else 0)]
    -- Restrict sum over `U ∈ cs.powerset` with `Ci ∉ U` to `U ∈ (cs.erase Ci).powerset`!
    have hre : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
          if Ci ∉ U then ∏ C ∈ (cs \ U).erase Ci, (1 + ∑ w ∈ C, μ w.1) else 0) =
        ∑ U ∈ (cs.erase Ci).powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
          ∏ C ∈ cs.erase Ci \ U, (1 + ∑ w ∈ C, μ w.1) := by
      have hsf : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
            if Ci ∉ U then ∏ C ∈ (cs \ U).erase Ci, (1 + ∑ w ∈ C, μ w.1) else 0) =
          ∑ U ∈ cs.powerset.filter (fun U => Ci ∉ U), (∏ C ∈ U, ∑ w ∈ C, β w) *
            if Ci ∉ U then ∏ C ∈ (cs \ U).erase Ci, (1 + ∑ w ∈ C, μ w.1) else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => ?_
        by_cases h : Ci ∉ U <;> simp [h]
      rw [hsf]
      have hf : cs.powerset.filter (fun U => Ci ∉ U) = (cs.erase Ci).powerset := by
        ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      rw [hf]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hnot : Ci ∉ U := (Finset.subset_erase.mp (Finset.mem_powerset.mp hU)).2
      rw [if_pos hnot]
      congr 1; refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext C; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [hre, sum_powerset_prod]
    exact Finset.prod_congr rfl fun C _ => by dsimp [compWeight, μ']; rw [Finset.sum_add_distrib]; ring
  · rw [if_neg hF']
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).2 i j,
        (reachable_star_union x (edgeSub E' F') I).1 i]
    rw [if_neg]; · ring
    rintro ⟨⟨hac, _⟩, hij | ⟨ha, _⟩, hnot⟩
    · exact hF' ⟨hac, hij⟩
    · exact hnot ha

/-- Master 4-vertex pair-block removal identity (`r22Num E μ x a.1 b.1 c.1 = ∑ u, β u * r22Num' u a b c`).
    Simultaneously gives ALL FOUR pair-block formulas of Centeno's `lem:step`! -/
lemma r22Num_remove_x_abc (E : List (WEdge V)) (hc : cleanW E) (μ : V → ℝ)
    (x : V) (a b c : {v : V // v ≠ x}) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    r22Num E μ x a.1 b.1 c.1 = ∑ u : {v : V // v ≠ x}, β u * r22Num E' μ' u a b c := by
  classical
  intro E' β μ'
  have hL : r22Num E μ x a.1 b.1 c.1 =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable x a.1 ∧
          (fromEdgeSet (edgeSub E F)).Reachable b.1 c.1 ∧
          ¬ (fromEdgeSet (edgeSub E F)).Reachable x b.1) (Classical.propDecidable _)
          (∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) x)).erase (compOf (edgeSub E F) b.1),
            compWeight μ C) 0 := by
    unfold r22Num; refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic ∧ (fromEdgeSet S).Reachable x a.1 ∧
      (fromEdgeSet S).Reachable b.1 c.1 ∧ ¬ (fromEdgeSet S).Reachable x b.1)
      (Classical.propDecidable _)
      (∏ C ∈ ((compSets S).erase (compOf S x)).erase (compOf S b.1), compWeight μ C) 0)]
  have hR : (∑ u : {v : V // v ≠ x}, β u * r22Num E' μ' u a b c) =
      ∑ F' : Finset (Fin E'.length),
        @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable b c ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable a b) (Classical.propDecidable _)
          (edgeWeight E' F' * (∑ u ∈ compOf (edgeSub E' F') a, β u) *
            ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') b)).erase (compOf (edgeSub E' F') a),
              compWeight μ' C) 0 := by
    unfold r22Num; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F' _ => ?_
    by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
        (fromEdgeSet (edgeSub E' F')).Reachable b c ∧ ¬ (fromEdgeSet (edgeSub E' F')).Reachable a b
    · rw [if_pos hF']
      let Ca := compOf (edgeSub E' F') a
      let Cb := compOf (edgeSub E' F') b
      have h1 (u : {v : V // v ≠ x}) :
          β u * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
            (fromEdgeSet (edgeSub E' F')).Reachable u a ∧
            (fromEdgeSet (edgeSub E' F')).Reachable b c ∧
            ¬ (fromEdgeSet (edgeSub E' F')).Reachable u b) (Classical.propDecidable _)
            (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') u)).erase Cb, compWeight μ' C) 0 =
          @ite ℝ (u ∈ Ca) (Classical.propDecidable _)
            (β u * (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase Cb).erase Ca, compWeight μ' C)) 0 := by
        by_cases hu : u ∈ Ca
        · have hua : (fromEdgeSet (edgeSub E' F')).Reachable u a := (mem_compOf.mp hu).symm
          have hub : ¬ (fromEdgeSet (edgeSub E' F')).Reachable u b := fun h => hF'.2.2 (hua.symm.trans h)
          have hCu : compOf (edgeSub E' F') u = Ca := compOf_eq_iff.mpr hua
          have her : ((compSets (edgeSub E' F')).erase Ca).erase Cb =
              ((compSets (edgeSub E' F')).erase Cb).erase Ca := by ext C; simp [and_left_comm]
          rw [if_pos hu, if_pos ⟨hF'.1, hua, hF'.2.1, hub⟩, hCu, her]
        · rw [if_neg hu, if_neg (fun h => hu (mem_compOf.mpr h.2.1.symm)), mul_zero]
      rw [Finset.sum_congr rfl fun u _ => h1 u]
      have hsf : (∑ u : {v : V // v ≠ x}, @ite ℝ (u ∈ Ca) (Classical.propDecidable _)
          (β u * (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase Cb).erase Ca, compWeight μ' C)) 0) =
          ∑ u ∈ Finset.univ.filter (fun u => u ∈ Ca),
            β u * (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase Cb).erase Ca, compWeight μ' C) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ Ca <;> simp only [h, ↓reduceIte]
      rw [hsf]
      have hf : Finset.univ.filter (fun u => u ∈ Ca) = Ca := by ext u; simp
      rw [hf, ← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [Ca, Cb]; ring
    · rw [if_neg hF']
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg (fun h => hF' ⟨h.1, h.2.2.1, fun hab => h.2.2.2 (h.2.1.trans hab)⟩), mul_zero]
  rw [hR]; refine Finset.sum_congr rfl fun F' _ => ?_
  by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
      (fromEdgeSet (edgeSub E' F')).Reachable b c ∧ ¬ (fromEdgeSet (edgeSub E' F')).Reachable a b
  · rw [if_pos hF']
    let cs := compSets (edgeSub E' F')
    let Ca := compOf (edgeSub E' F') a
    let Cb := compOf (edgeSub E' F') b
    have hCa_mem : Ca ∈ cs := compSets_mem_iff.mpr ⟨a, rfl⟩
    have hCb_mem : Cb ∈ cs := compSets_mem_iff.mpr ⟨b, rfl⟩
    have hCab_ne : Ca ≠ Cb := fun h => hF'.2.2 (compOf_eq_iff.mp h)
    have hCa_er : Ca ∈ cs.erase Cb := Finset.mem_erase.mpr ⟨hCab_ne, hCa_mem⟩
    have hterm (I : Finset {v : V // v ≠ x}) :
        edgeWeight E' F' * (∏ u ∈ I, β u) *
          @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic ∧
            (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x a.1 ∧
            (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable b.1 c.1 ∧
            ¬ (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x b.1)
            (Classical.propDecidable _)
            (∏ C ∈ ((compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) x)).erase
              (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) b.1), compWeight μ C) 0 =
        edgeWeight E' F' *
          @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
            ((∏ u ∈ I, β u) *
              if Ca ∈ cs.filter (fun C => (I ∩ C).Nonempty) ∧ Cb ∉ cs.filter (fun C => (I ∩ C).Nonempty) then
                ∏ C ∈ (cs \ (cs.filter fun C => (I ∩ C).Nonempty)).erase Cb, (1 + ∑ w ∈ C, μ w.1)
              else 0) 0 := by
      rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).1 a,
          (reachable_star_union x (edgeSub E' F') I).2 b c,
          (reachable_star_union x (edgeSub E' F') I).1 b]
      have hra : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u a) ↔
          Ca ∈ cs.filter fun C => (I ∩ C).Nonempty := by
        simp only [Finset.mem_filter, hCa_mem, true_and, Finset.Nonempty, Finset.mem_inter, Ca, mem_compOf]
        exact ⟨fun ⟨u, huI, hua⟩ => ⟨u, huI, hua.symm⟩, fun ⟨u, huI, hau⟩ => ⟨u, huI, hau.symm⟩⟩
      have hrb : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u b) ↔
          Cb ∈ cs.filter fun C => (I ∩ C).Nonempty := by
        simp only [Finset.mem_filter, hCb_mem, true_and, Finset.Nonempty, Finset.mem_inter, Cb, mem_compOf]
        exact ⟨fun ⟨u, huI, hub⟩ => ⟨u, huI, hub.symm⟩, fun ⟨u, huI, hbu⟩ => ⟨u, huI, hbu.symm⟩⟩
      by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
      · by_cases hcond : Ca ∈ cs.filter (fun C => (I ∩ C).Nonempty) ∧ Cb ∉ cs.filter (fun C => (I ∩ C).Nonempty)
        · have hno_b : ¬ (I ∩ Cb).Nonempty := fun hm => hcond.2 (Finset.mem_filter.mpr ⟨hCb_mem, hm⟩)
          rw [if_pos ⟨⟨hF'.1, hg⟩, hra.mpr hcond.1, Or.inl hF'.2.1, fun h => hcond.2 (hrb.mp h)⟩,
              if_pos hg, if_pos hcond, prod_compWeight_star_union_erase_x_u x μ (edgeSub E' F') I b hno_b]; ring
        · rw [if_neg (fun h => hcond ⟨hra.mp h.2.1, fun hm => h.2.2.2 (hrb.mpr hm)⟩),
              if_pos hg, if_neg hcond]; ring
      · rw [if_neg (fun h => hg h.1.2), if_neg hg]; ring
    rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
    rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
      (fun U => if Ca ∈ U ∧ Cb ∉ U then ∏ C ∈ (cs \ U).erase Cb, (1 + ∑ w ∈ C, μ w.1) else 0)]
    have hre : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
          if Ca ∈ U ∧ Cb ∉ U then ∏ C ∈ (cs \ U).erase Cb, (1 + ∑ w ∈ C, μ w.1) else 0) =
        ∑ U ∈ (cs.erase Cb).powerset.filter (fun U => Ca ∈ U),
          (∏ C ∈ U, ∑ w ∈ C, β w) * ∏ C ∈ cs.erase Cb \ U, (1 + ∑ w ∈ C, μ w.1) := by
      have hsf : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
            if Ca ∈ U ∧ Cb ∉ U then ∏ C ∈ (cs \ U).erase Cb, (1 + ∑ w ∈ C, μ w.1) else 0) =
          ∑ U ∈ cs.powerset.filter (fun U => Ca ∈ U ∧ Cb ∉ U), (∏ C ∈ U, ∑ w ∈ C, β w) *
            if Ca ∈ U ∧ Cb ∉ U then ∏ C ∈ (cs \ U).erase Cb, (1 + ∑ w ∈ C, μ w.1) else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => ?_
        by_cases h : Ca ∈ U ∧ Cb ∉ U <;> simp [h]
      rw [hsf]
      have hf : cs.powerset.filter (fun U => Ca ∈ U ∧ Cb ∉ U) =
          (cs.erase Cb).powerset.filter (fun U => Ca ∈ U) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]; tauto
      rw [hf]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hCaU : Ca ∈ U := (Finset.mem_filter.mp hU).2
      have hCbU : Cb ∉ U := (Finset.subset_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)).2
      rw [if_pos ⟨hCaU, hCbU⟩]; congr 1
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext C; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [hre, sum_powerset_mem (cs.erase Cb) (fun C => 1 + ∑ w ∈ C, μ w.1) (fun C => ∑ w ∈ C, β w) hCa_er]
    have hprod : ∏ C ∈ (cs.erase Cb).erase Ca, (1 + ∑ w ∈ C, μ w.1 + ∑ w ∈ C, β w) =
        ∏ C ∈ (cs.erase Cb).erase Ca, compWeight μ' C :=
      Finset.prod_congr rfl fun C _ => by dsimp [compWeight, μ']; rw [Finset.sum_add_distrib]; ring
    rw [hprod]; ring
  · rw [if_neg hF']
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).1 a,
        (reachable_star_union x (edgeSub E' F') I).2 b c,
        (reachable_star_union x (edgeSub E' F') I).1 b]
    rw [if_neg]; · ring
    rintro ⟨⟨hac, _⟩, ⟨u, huI, hua⟩, hbc | ⟨hb, _⟩, hnb⟩
    · exact hF' ⟨hac, hbc, fun hab => hnb ⟨u, huI, hua.trans hab⟩⟩
    · exact hnb hb

/-- Centeno's Equation `(eq:count)` (combinatorial expansion of `forestNNum E μ i.1 j.1` for `i, j ≠ x`)! -/
lemma forestNNum_remove_ij (E : List (WEdge V)) (hc : cleanW E) (μ : V → ℝ)
    (x : V) (i j : {v : V // v ≠ x}) :
    let E' := remE E x
    let β := remBeta E x
    let μ' : {v : V // v ≠ x} → ℝ := fun v => μ v.1 + β v
    forestNNum E μ i.1 j.1 =
      (1 + μ x + ∑ k : {v : V // v ≠ x}, β k) * forestNNum E' μ' i j -
      (∑ k : {v : V // v ≠ x}, β k * r22Num E' μ' k k i j) -
      (∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l * r22Num E' μ' k l i j) +
      (∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l * r22Num E' μ' k i l j) := by
  classical
  intro E' β μ'
  have hL : forestNNum E μ i.1 j.1 =
      ∑ F : Finset (Fin E.length), edgeWeight E F *
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i.1 j.1)
          (Classical.propDecidable _)
          (∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i.1), compWeight μ C) 0 := by
    unfold forestNNum; refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
  rw [hL, sum_split_vertex_removal E hc x (fun S =>
    @ite ℝ ((fromEdgeSet S).IsAcyclic ∧ (fromEdgeSet S).Reachable i.1 j.1)
      (Classical.propDecidable _)
      (∏ C ∈ (compSets S).erase (compOf S i.1), compWeight μ C) 0)]
  -- Rewrite the 4 RHS terms as a single sum over `F' : Finset (Fin E'.length)`!
  have hR_sum :
      (1 + μ x + ∑ k : {v : V // v ≠ x}, β k) * forestNNum E' μ' i j -
      (∑ k : {v : V // v ≠ x}, β k * r22Num E' μ' k k i j) -
      (∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l * r22Num E' μ' k l i j) +
      (∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l * r22Num E' μ' k i l j) =
      ∑ F' : Finset (Fin E'.length),
        @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E' F' *
            if (fromEdgeSet (edgeSub E' F')).Reachable i j then
              (1 + μ x + ∑ C ∈ compSets (edgeSub E' F'), ∑ v ∈ C, β v) *
                ∏ C ∈ (compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') i), compWeight μ' C -
              ∑ C₀ ∈ (compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') i),
                (∑ v ∈ C₀, β v) * (1 + ∑ v ∈ C₀, β v) *
                  ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') i)).erase C₀, compWeight μ' C
            else
              (∑ v ∈ compOf (edgeSub E' F') i, β v) * (∑ v ∈ compOf (edgeSub E' F') j, β v) *
                ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') i)).erase (compOf (edgeSub E' F') j),
                  compWeight μ' C) 0 := by
    unfold forestNNum r22Num
    simp_rw [Finset.mul_sum]
    have hsw1 : ∑ k : {v : V // v ≠ x}, ∑ F' : Finset (Fin E'.length),
        β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 =
        ∑ F' : Finset (Fin E'.length), ∑ k : {v : V // v ≠ x},
        β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 := Finset.sum_comm
    have hsw2 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, ∑ F' : Finset (Fin E'.length),
        β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 =
        ∑ F' : Finset (Fin E'.length), ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
        β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 := by
      calc _ = ∑ k, ∑ F', ∑ l,
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hsw3 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, ∑ F' : Finset (Fin E'.length),
        β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l), compWeight μ' C) 0 =
        ∑ F' : Finset (Fin E'.length), ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
        β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l), compWeight μ' C) 0 := by
      calc _ = ∑ k, ∑ F', ∑ l,
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l), compWeight μ' C) 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw1, hsw2, hsw3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F' _ => ?_
    by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
    · rw [if_pos hF']
      let cs := compSets (edgeSub E' F')
      let Ci := compOf (edgeSub E' F') i
      let Cj := compOf (edgeSub E' F') j
      have hdisj : (cs : Set (Finset {v : V // v ≠ x})).PairwiseDisjoint id :=
        compSets_pairwise_disjoint (edgeSub E' F')
      have hbi : (Finset.univ : Finset {v : V // v ≠ x}) = cs.biUnion id := by
        ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]; exact compSets_cover _ u
      have hCi_mem : Ci ∈ cs := compSets_mem_iff.mpr ⟨i, rfl⟩
      have hβ_sum : ∑ k : {v : V // v ≠ x}, β k = ∑ C ∈ cs, ∑ v ∈ C, β v := by
        rw [hbi, Finset.sum_biUnion hdisj]; simp only [id_eq]
      by_cases hij : (fromEdgeSet (edgeSub E' F')).Reachable i j
      · rw [if_pos ⟨hF', hij⟩, if_pos hij, hβ_sum]
        -- 4th sum vanishes because `k ~ i` and `l ~ j` implies `k ~ l`!
        have hz4 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l)), compWeight μ' C) 0 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            rw [if_neg (fun h => h.2.2.2 (h.2.1.trans (hij.trans h.2.2.1.symm))), mul_zero]
        have hs2 : ∑ k : {v : V // v ≠ x},
            β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 =
            edgeWeight E' F' * ∑ C₀ ∈ cs.erase Ci,
              (∑ v ∈ C₀, β v) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C := by
          rw [hbi, Finset.sum_biUnion hdisj]
          simp only [id_eq]
          rw [← Finset.add_sum_erase cs _ hCi_mem]
          have h0 : ∑ k ∈ Ci, β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [if_neg (fun h => h.2.2.2 (mem_compOf.mp hk).symm), mul_zero]
          rw [h0, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
          have hC₀_cs := Finset.mem_of_mem_erase hC₀
          have hC₀_ne := (Finset.mem_erase.mp hC₀).1
          have hpt (k : {v : V // v ≠ x}) (hk : k ∈ C₀) :
              β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
                (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
                ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
                (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 =
              β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C) := by
            have hCk : compOf (edgeSub E' F') k = C₀ := compSets_eq_of_mem hC₀_cs hk
            have hnki : ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i := fun hr =>
              hC₀_ne (hCk.symm.trans (compOf_eq_iff.mpr hr))
            have her : (cs.erase C₀).erase Ci = (cs.erase Ci).erase C₀ := by ext C; simp [and_left_comm]
            rw [if_pos ⟨hF', .rfl, hij, hnki⟩, hCk, her]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]; ring
        have hs3 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 =
            edgeWeight E' F' * ∑ C₀ ∈ cs.erase Ci,
              (∑ v ∈ C₀, β v) * (∑ v ∈ C₀, β v) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C := by
          rw [Finset.sum_congr hbi (fun _ _ => rfl), Finset.sum_biUnion hdisj]
          simp only [id_eq]
          rw [← Finset.add_sum_erase cs _ hCi_mem]
          have h0 : ∑ k ∈ Ci, ∑ l : {v : V // v ≠ x},
              β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
                (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
                ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
                (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 = 0 :=
            Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => by
              rw [if_neg (fun h => h.2.2.2 (mem_compOf.mp hk).symm), mul_zero]
          rw [h0, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
          have hC₀_cs := Finset.mem_of_mem_erase hC₀
          have hC₀_ne := (Finset.mem_erase.mp hC₀).1
          have hpt (k : {v : V // v ≠ x}) (hk : k ∈ C₀) :
              ∑ l : {v : V // v ≠ x},
                β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
                  (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
                  ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
                  (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 =
              β k * (∑ l ∈ C₀, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C) := by
            have hCk : compOf (edgeSub E' F') k = C₀ := compSets_eq_of_mem hC₀_cs hk
            have hnki : ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i := fun hr =>
              hC₀_ne (hCk.symm.trans (compOf_eq_iff.mpr hr))
            have her : (cs.erase C₀).erase Ci = (cs.erase Ci).erase C₀ := by ext C; simp [and_left_comm]
            have hl (l : {v : V // v ≠ x}) :
                β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
                  (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
                  ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
                  (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 =
                @ite ℝ (l ∈ C₀) (Classical.propDecidable _)
                  (β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C))) 0 := by
              by_cases hlC : l ∈ C₀
              · rw [if_pos hlC, if_pos ⟨hF', mem_compOf.mp (hCk.symm ▸ hlC), hij, hnki⟩, hCk, her]; ring
              · rw [if_neg hlC, if_neg (fun h => hlC (hCk ▸ mem_compOf.mpr h.2.1)), mul_zero]
            rw [Finset.sum_congr rfl fun l _ => hl l]
            have hsf : (∑ l : {v : V // v ≠ x}, @ite ℝ (l ∈ C₀) (Classical.propDecidable _)
                (β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C))) 0) =
                ∑ l ∈ Finset.univ.filter (fun l => l ∈ C₀),
                  β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C)) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => by by_cases h : l ∈ C₀ <;> simp only [h, ↓reduceIte]
            rw [hsf]
            have hf : Finset.univ.filter (fun l => l ∈ C₀) = C₀ := by ext l; simp
            rw [hf, ← Finset.sum_mul]; ring
          rw [Finset.sum_congr rfl hpt]
          have hfac : ∑ k ∈ C₀, β k * (∑ l ∈ C₀, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C) =
              (∑ k ∈ C₀, β k) * ((∑ l ∈ C₀, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfac]; ring
        rw [hz4, hs2, hs3, add_zero]
        have hcomb : edgeWeight E' F' * ∑ C₀ ∈ cs.erase Ci, (∑ v ∈ C₀, β v) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C +
            edgeWeight E' F' * ∑ C₀ ∈ cs.erase Ci, (∑ v ∈ C₀, β v) * (∑ v ∈ C₀, β v) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C =
            edgeWeight E' F' * ∑ C₀ ∈ cs.erase Ci, (∑ v ∈ C₀, β v) * (1 + ∑ v ∈ C₀, β v) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun C₀ _ => by ring
        linarith
      · rw [if_neg (fun h => hij h.2), if_neg hij, mul_zero]
        have hz2 : ∑ k : {v : V // v ≠ x},
            β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hij h.2.2.1), mul_zero]
        have hz3 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase Ci), compWeight μ' C) 0 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hij h.2.2.1), mul_zero]
        rw [hz2, hz3, sub_zero, sub_zero, zero_add]
        -- 4th sum restricts to `k ∈ Ci` and `l ∈ Cj`!
        have hpt (k l : {v : V // v ≠ x}) :
            β k * β l * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
              (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
              ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
              (edgeWeight E' F' * ∏ C ∈ ((cs.erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l)), compWeight μ' C) 0 =
            @ite ℝ (k ∈ Ci ∧ l ∈ Cj) (Classical.propDecidable _)
              (β k * β l * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0 := by
          by_cases hkl : k ∈ Ci ∧ l ∈ Cj
          · have hki : (fromEdgeSet (edgeSub E' F')).Reachable k i := (mem_compOf.mp hkl.1).symm
            have hlj : (fromEdgeSet (edgeSub E' F')).Reachable l j := (mem_compOf.mp hkl.2).symm
            have hnkl : ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l := fun h => hij (hki.symm.trans (h.trans hlj))
            rw [if_pos hkl, if_pos ⟨hF', hki, hlj, hnkl⟩, compOf_eq_iff.mpr hki, compOf_eq_iff.mpr hlj]
          · rw [if_neg hkl, if_neg (fun h => hkl ⟨mem_compOf.mpr h.2.1.symm, mem_compOf.mpr h.2.2.1.symm⟩), mul_zero]
        rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l]
        have hcol : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x},
            @ite ℝ (k ∈ Ci ∧ l ∈ Cj) (Classical.propDecidable _)
              (β k * β l * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0 =
            (∑ k ∈ Ci, β k) * (∑ l ∈ Cj, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C) := by
          have h1 (k : {v : V // v ≠ x}) :
              ∑ l : {v : V // v ≠ x}, @ite ℝ (k ∈ Ci ∧ l ∈ Cj) (Classical.propDecidable _)
                (β k * β l * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0 =
              @ite ℝ (k ∈ Ci) (Classical.propDecidable _)
                (β k * (∑ l ∈ Cj, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0 := by
            by_cases hk : k ∈ Ci
            · rw [if_pos hk]
              have hl' (l : {v : V // v ≠ x}) :
                  @ite ℝ (k ∈ Ci ∧ l ∈ Cj) (Classical.propDecidable _)
                    (β k * β l * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0 =
                  @ite ℝ (l ∈ Cj) (Classical.propDecidable _)
                    (β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C))) 0 := by
                by_cases hl : l ∈ Cj
                · rw [if_pos ⟨hk, hl⟩, if_pos hl]; ring
                · rw [if_neg (fun h => hl h.2), if_neg hl]
              rw [Finset.sum_congr rfl fun l _ => hl' l]
              have hsf : (∑ l : {v : V // v ≠ x}, @ite ℝ (l ∈ Cj) (Classical.propDecidable _)
                  (β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C))) 0) =
                  ∑ l ∈ Finset.univ.filter (fun l => l ∈ Cj),
                    β l * (β k * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => by by_cases h : l ∈ Cj <;> simp only [h, ↓reduceIte]
              rw [hsf]
              have hf : Finset.univ.filter (fun l => l ∈ Cj) = Cj := by ext l; simp
              rw [hf, ← Finset.sum_mul]; ring
            · rw [if_neg hk]; exact Finset.sum_eq_zero fun l _ => if_neg (fun h => hk h.1)
          rw [Finset.sum_congr rfl fun k _ => h1 k]
          have hsf2 : (∑ k : {v : V // v ≠ x}, @ite ℝ (k ∈ Ci) (Classical.propDecidable _)
              (β k * (∑ l ∈ Cj, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C)) 0) =
              ∑ k ∈ Finset.univ.filter (fun k => k ∈ Ci),
                β k * (∑ l ∈ Cj, β l) * (edgeWeight E' F' * ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by by_cases h : k ∈ Ci <;> simp only [h, ↓reduceIte]
          rw [hsf2]
          have hf : Finset.univ.filter (fun k => k ∈ Ci) = Ci := by ext k; simp
          rw [hf, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [hcol]; dsimp only [cs, Ci, Cj]; rw [← Finset.mul_sum]; ring
    · rw [if_neg hF']
      have hz0 : (1 + μ x + ∑ k : {v : V // v ≠ x}, β k) *
          @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j)
            (Classical.propDecidable _)
            (edgeWeight E' F' * ∏ C ∈ (compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 = 0 := by
        rw [if_neg (fun h => hF' h.1), mul_zero]
      have hz1 : ∑ k : {v : V // v ≠ x}, β k * @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
          (fromEdgeSet (edgeSub E' F')).Reachable k k ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
          ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
          (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [if_neg (fun h => hF' h.1), mul_zero]
      have hz2 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l *
          @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
            (fromEdgeSet (edgeSub E' F')).Reachable k l ∧ (fromEdgeSet (edgeSub E' F')).Reachable i j ∧
            ¬ (fromEdgeSet (edgeSub E' F')).Reachable k i) (Classical.propDecidable _)
            (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') i), compWeight μ' C) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hF' h.1), mul_zero]
      have hz3 : ∑ k : {v : V // v ≠ x}, ∑ l : {v : V // v ≠ x}, β k * β l *
          @ite ℝ ((fromEdgeSet (edgeSub E' F')).IsAcyclic ∧
            (fromEdgeSet (edgeSub E' F')).Reachable k i ∧ (fromEdgeSet (edgeSub E' F')).Reachable l j ∧
            ¬ (fromEdgeSet (edgeSub E' F')).Reachable k l) (Classical.propDecidable _)
            (edgeWeight E' F' * ∏ C ∈ ((compSets (edgeSub E' F')).erase (compOf (edgeSub E' F') k)).erase (compOf (edgeSub E' F') l), compWeight μ' C) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hF' h.1), mul_zero]
      rw [hz0, hz1, hz2, hz3]; ring
  rw [hR_sum]
  refine Finset.sum_congr rfl fun F' _ => ?_
  by_cases hF' : (fromEdgeSet (edgeSub E' F')).IsAcyclic
  · rw [if_pos hF']
    let cs := compSets (edgeSub E' F')
    let Ci := compOf (edgeSub E' F') i
    let Cj := compOf (edgeSub E' F') j
    have hCi_mem : Ci ∈ cs := compSets_mem_iff.mpr ⟨i, rfl⟩
    have hCj_mem : Cj ∈ cs := compSets_mem_iff.mpr ⟨j, rfl⟩
    by_cases hij : (fromEdgeSet (edgeSub E' F')).Reachable i j
    · rw [if_pos hij]
      have hterm (I : Finset {v : V // v ≠ x}) :
          edgeWeight E' F' * (∏ u ∈ I, β u) *
            @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic ∧
              (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable i.1 j.1)
              (Classical.propDecidable _)
              (∏ C ∈ (compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
                (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) i.1), compWeight μ C) 0 =
          edgeWeight E' F' *
            @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
              ((∏ u ∈ I, β u) *
                if Ci ∈ cs.filter fun C => (I ∩ C).Nonempty then
                  ∏ C ∈ cs \ (cs.filter fun C => (I ∩ C).Nonempty), (1 + ∑ w ∈ C, μ w.1)
                else
                  (1 + μ x + ∑ C ∈ cs.filter fun C => (I ∩ C).Nonempty, ∑ w ∈ C, μ w.1) *
                    ∏ C ∈ (cs \ (cs.filter fun C => (I ∩ C).Nonempty)).erase Ci, (1 + ∑ w ∈ C, μ w.1)) 0 := by
        rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).2 i j]
        by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
        · rw [if_pos ⟨⟨hF', hg⟩, Or.inl hij⟩, if_pos hg]
          by_cases hCi : Ci ∈ cs.filter fun C => (I ∩ C).Nonempty
          · rw [if_pos hCi]
            have hxi : (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x i.1 := by
              obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hCi).2
              exact (reachable_star_union x (edgeSub E' F') I).1 i |>.mpr
                ⟨u, (Finset.mem_inter.mp hu).1, (mem_compOf.mp (Finset.mem_inter.mp hu).2).symm⟩
            rw [← compOf_eq_iff.mpr hxi, prod_compWeight_star_union_erase_x]; ring
          · rw [if_neg hCi]
            have hno : ¬ (I ∩ Ci).Nonempty := fun hm => hCi (Finset.mem_filter.mpr ⟨hCi_mem, hm⟩)
            rw [prod_compWeight_star_union_erase_u x μ (edgeSub E' F') I i hno]; ring
        · rw [if_neg (fun h => hg h.1.2), if_neg hg]; ring
      rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
      congr 1
      rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
        (fun U => if Ci ∈ U then ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1)
          else (1 + μ x + ∑ C ∈ U, ∑ w ∈ C, μ w.1) * ∏ C ∈ (cs \ U).erase Ci, (1 + ∑ w ∈ C, μ w.1))]
      let aC (C : Finset {v : V // v ≠ x}) := 1 + ∑ w ∈ C, μ w.1
      let bC (C : Finset {v : V // v ≠ x}) := ∑ w ∈ C, β w
      let fC (C : Finset {v : V // v ≠ x}) := ∑ w ∈ C, μ w.1
      have hab (C : Finset {v : V // v ≠ x}) : aC C + bC C = compWeight μ' C := by
        dsimp [aC, bC, compWeight, μ']; rw [Finset.sum_add_distrib]; ring
      -- Split `∑ U ∈ cs.powerset` into `Ci ∈ U` and `Ci ∉ U`!
      rw [← Finset.sum_filter_add_sum_filter_not cs.powerset (fun U => Ci ∈ U)]
      have hpart1 : ∑ U ∈ cs.powerset.filter (fun U => Ci ∈ U),
          (∏ C ∈ U, bC C) * (if Ci ∈ U then ∏ C ∈ cs \ U, aC C
            else (1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ (cs \ U).erase Ci, aC C) =
          bC Ci * ∏ C ∈ cs.erase Ci, compWeight μ' C := by
        have h1 : ∀ U ∈ cs.powerset.filter (fun U => Ci ∈ U),
            (∏ C ∈ U, bC C) * (if Ci ∈ U then ∏ C ∈ cs \ U, aC C
              else (1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ (cs \ U).erase Ci, aC C) =
            (∏ C ∈ U, bC C) * ∏ C ∈ cs \ U, aC C := fun U hU => by rw [if_pos (Finset.mem_filter.mp hU).2]
        rw [Finset.sum_congr rfl h1, sum_powerset_mem cs aC bC hCi_mem]
        simp_rw [hab]
      have hpart2 : ∑ U ∈ cs.powerset.filter (fun U => Ci ∉ U),
          (∏ C ∈ U, bC C) * (if Ci ∈ U then ∏ C ∈ cs \ U, aC C
            else (1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ (cs \ U).erase Ci, aC C) =
          (1 + μ x) * ∏ C ∈ cs.erase Ci, compWeight μ' C +
          ∑ C₀ ∈ cs.erase Ci, fC C₀ * bC C₀ * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C := by
        have hf : cs.powerset.filter (fun U => Ci ∉ U) = (cs.erase Ci).powerset := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
        rw [hf]
        have h2 : ∀ U ∈ (cs.erase Ci).powerset,
            (∏ C ∈ U, bC C) * (if Ci ∈ U then ∏ C ∈ cs \ U, aC C
              else (1 + μ x + ∑ C ∈ U, fC C) * ∏ C ∈ (cs \ U).erase Ci, aC C) =
            (1 + μ x) * ((∏ C ∈ U, bC C) * ∏ C ∈ cs.erase Ci \ U, aC C) +
            (∑ C ∈ U, fC C) * ((∏ C ∈ U, bC C) * ∏ C ∈ cs.erase Ci \ U, aC C) := by
          intro U hU
          have hnot : Ci ∉ U := (Finset.subset_erase.mp (Finset.mem_powerset.mp hU)).2
          rw [if_neg hnot]
          have hsd : (cs \ U).erase Ci = cs.erase Ci \ U := by ext C; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
          rw [hsd]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_powerset_prod, sum_powerset_sum_mul_prod]
        simp_rw [hab]
      rw [hpart1, hpart2]
      -- Use `fC C₀ = compWeight μ' C₀ - (1 + bC C₀)` to match RHS!
      have hf_id (C₀ : Finset {v : V // v ≠ x}) (hC₀ : C₀ ∈ cs.erase Ci) :
          fC C₀ * bC C₀ * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C =
          bC C₀ * ∏ C ∈ cs.erase Ci, compWeight μ' C -
          bC C₀ * (1 + bC C₀) * ∏ C ∈ (cs.erase Ci).erase C₀, compWeight μ' C := by
        have hfc : fC C₀ = compWeight μ' C₀ - (1 + bC C₀) := by
          dsimp [fC, bC, compWeight, μ']; rw [Finset.sum_add_distrib]; ring
        rw [hfc, ← Finset.mul_prod_erase (cs.erase Ci) (compWeight μ') hC₀]; ring
      rw [Finset.sum_congr rfl hf_id, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.add_sum_erase cs bC hCi_mem]
      dsimp [bC]; ring
    · rw [if_neg hij]
      have hne_ij : Ci ≠ Cj := fun h => hij (compOf_eq_iff.mp h)
      have hCj_er : Cj ∈ cs.erase Ci := Finset.mem_erase.mpr ⟨hne_ij.symm, hCj_mem⟩
      have hterm (I : Finset {v : V // v ≠ x}) :
          edgeWeight E' F' * (∏ u ∈ I, β u) *
            @ite ℝ ((fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).IsAcyclic ∧
              (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable i.1 j.1)
              (Classical.propDecidable _)
              (∏ C ∈ (compSets (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).erase
                (compOf (starEdges x I ∪ liftEdgeSet x (edgeSub E' F')) i.1), compWeight μ C) 0 =
          edgeWeight E' F' *
            @ite ℝ (∀ C ∈ cs, (I ∩ C).card ≤ 1) (Classical.propDecidable _)
              ((∏ u ∈ I, β u) *
                if Ci ∈ cs.filter (fun C => (I ∩ C).Nonempty) ∧ Cj ∈ cs.filter (fun C => (I ∩ C).Nonempty) then
                  ∏ C ∈ cs \ (cs.filter fun C => (I ∩ C).Nonempty), (1 + ∑ w ∈ C, μ w.1)
                else 0) 0 := by
        rw [acyclic_star_union, (reachable_star_union x (edgeSub E' F') I).2 i j]
        have hri : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u i) ↔
            Ci ∈ cs.filter fun C => (I ∩ C).Nonempty := by
          simp only [Finset.mem_filter, hCi_mem, true_and, Finset.Nonempty, Finset.mem_inter, Ci, mem_compOf]
          exact ⟨fun ⟨u, huI, hui⟩ => ⟨u, huI, hui.symm⟩, fun ⟨u, huI, hiu⟩ => ⟨u, huI, hiu.symm⟩⟩
        have hrj : (∃ u ∈ I, (fromEdgeSet (edgeSub E' F')).Reachable u j) ↔
            Cj ∈ cs.filter fun C => (I ∩ C).Nonempty := by
          simp only [Finset.mem_filter, hCj_mem, true_and, Finset.Nonempty, Finset.mem_inter, Cj, mem_compOf]
          exact ⟨fun ⟨u, huI, huj⟩ => ⟨u, huI, huj.symm⟩, fun ⟨u, huI, hju⟩ => ⟨u, huI, hju.symm⟩⟩
        by_cases hg : ∀ C ∈ cs, (I ∩ C).card ≤ 1
        · by_cases hboth : Ci ∈ cs.filter (fun C => (I ∩ C).Nonempty) ∧ Cj ∈ cs.filter (fun C => (I ∩ C).Nonempty)
          · have hxi : (fromEdgeSet (starEdges x I ∪ liftEdgeSet x (edgeSub E' F'))).Reachable x i.1 :=
              (reachable_star_union x (edgeSub E' F') I).1 i |>.mpr (hri.mpr hboth.1)
            rw [if_pos ⟨⟨hF', hg⟩, Or.inr ⟨hri.mpr hboth.1, hrj.mpr hboth.2⟩⟩,
                if_pos hg, if_pos hboth, ← compOf_eq_iff.mpr hxi,
                prod_compWeight_star_union_erase_x]; ring
          · rw [if_neg (fun h => hboth (h.2.elim (fun h1 => (hij h1).elim) (fun ⟨h1, h2⟩ => ⟨hri.mp h1, hrj.mp h2⟩))),
                if_pos hg, if_neg hboth]; ring
        · rw [if_neg (fun h => hg h.1.2), if_neg hg]; ring
      rw [Finset.sum_congr rfl fun I _ => hterm I, ← Finset.mul_sum]
      congr 1
      rw [sum_I_good_eq_powerset cs (compSets_pairwise_disjoint _) (compSets_cover _) β
        (fun U => if Ci ∈ U ∧ Cj ∈ U then ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) else 0)]
      have hfilt : (∑ U ∈ cs.powerset, (∏ C ∈ U, ∑ w ∈ C, β w) *
            if Ci ∈ U ∧ Cj ∈ U then ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) else 0) =
          ∑ U ∈ cs.powerset.filter (fun U => Ci ∈ U ∧ Cj ∈ U),
            (∏ C ∈ U, ∑ w ∈ C, β w) * ∏ C ∈ cs \ U, (1 + ∑ w ∈ C, μ w.1) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
      rw [hfilt, sum_powerset_mem2 cs (fun C => 1 + ∑ w ∈ C, μ w.1) (fun C => ∑ w ∈ C, β w) hCi_mem hCj_er]
      have hprod : ∏ C ∈ (cs.erase Ci).erase Cj, (1 + ∑ w ∈ C, μ w.1 + ∑ w ∈ C, β w) =
          ∏ C ∈ (cs.erase Ci).erase Cj, compWeight μ' C :=
        Finset.prod_congr rfl fun C _ => by dsimp [compWeight, μ']; rw [Finset.sum_add_distrib]; ring
      rw [hprod]
  · rw [if_neg hF']
    exact Finset.sum_eq_zero fun I _ => by rw [acyclic_star_union, if_neg (fun h => hF' h.1.1), mul_zero]

end VertexRemoval

end ForestStability

