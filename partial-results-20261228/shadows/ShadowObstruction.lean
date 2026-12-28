import ShadowLinkRigidity

/-!
# Localized moment obstruction

The only sets that need to be tested are nonempty sets of size less
than d. A weight is tested just at one such set and at its proper
supersets of size at most d.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d : ℕ} {F : Finset (Finset α)}
variable {S T U : Finset α} {μ : F → ℚ}

def LowGap (d : ℕ) (F : Finset (Finset α)) (S : Finset α) (μ : F → ℚ) : Prop :=
  S.Nonempty ∧ S.card < d ∧ moment μ S ≠ 0 ∧
    ∀ U : Finset α, S ⊂ U → U.card ≤ d → moment μ U = 0

def NoGap (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, ∀ μ : F → ℚ, ¬ LowGap d F S μ

def restrictTo (S : Finset α) (μ : F → ℚ) (A : F) : ℚ :=
  if S ⊆ A.val then μ A else 0

theorem moment_restrictTo (S : Finset α) (μ : F → ℚ) (U : Finset α) :
    moment (restrictTo S μ) U = moment μ (S ∪ U) := by
  unfold moment restrictTo
  refine sum_congr rfl ?_
  intro A _
  by_cases hsa : S ⊆ A.val <;> simp [union_subset_iff, hsa]

theorem LowGap.restrict (h : LowGap d F S μ) : LowGap d F S (restrictTo S μ) := by
  obtain ⟨hne, hlt, hm, hz⟩ := h
  refine ⟨hne, hlt, ?_, ?_⟩
  · rwa [moment_restrictTo, union_idempotent]
  · intro U hu hc
    rw [moment_restrictTo, union_eq_right.mpr hu.1]
    exact hz U hu hc

theorem LowGap.exists_member (h : LowGap d F S μ) : ∃ A ∈ F, S ⊆ A :=
  hull_of_nonzero h.2.2.1

theorem NoGap.propagate (h : NoGap d F) (hS : S.Nonempty) (hc : S.card ≤ d)
    (hz : ∀ T : Finset α, S ⊆ T → T.card = d → moment μ T = 0) :
    moment μ S = 0 := by
  generalize hk : d - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases hc.eq_or_lt with he | hlt
    · exact hz _ Subset.rfl he
    by_contra hn
    apply h S μ
    refine ⟨hS, hlt, hn, ?_⟩
    intro U hu hu'
    have hh := card_lt_card hu
    exact ih (d - U.card) (by omega) (S := U) (hS.mono hu.1) hu'
      (fun T hut => hz _ (hu.1.trans hut)) rfl

theorem NoGap.supported (h : NoGap d F) (hμ : Dual d F T μ) :
    SupportedDual d F T μ := by
  refine ⟨hμ, ?_⟩
  intro S hs hn
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with hh | hh
    · rw [hh] at hn
      exact (hn (empty_subset _)).elim
    · exact hh
  refine h.propagate hne hs ?_
  intro U hu hc
  rw [hμ.values U hc, if_neg (fun hut => hn (hu.trans (le_of_eq hut)))]

theorem LowGap.implies_mixed (h : LowGap d F S μ) (hsize : Large d F) :
    ∃ A ∈ F, ∃ B ∈ F, S ⊆ A ∧ S ⊆ B ∧ A.card < B.card := by
  classical
  obtain ⟨hne, hlt, hm, hz⟩ := h
  obtain ⟨A, ha, hsa⟩ := hull_of_nonzero hm
  by_contra hn
  have heq (B : F) (hb : S ⊆ B.val) : B.val.card = A.card := by
    rcases lt_trichotomy B.val.card A.card with h1 | h2 | h3
    · exact (hn ⟨_, B.property, A, ha, hb, hsa, h1⟩).elim
    · exact h2
    · exact (hn ⟨A, ha, _, B.property, hsa, hb, h3⟩).elim
  let D := A \ S ∪ (F.biUnion id \ S)
  have hsum : (∑ i ∈ D, moment μ (insert i S)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have hnS : i ∉ S := (mem_union.mp hi).elim
      (fun h' => (mem_sdiff.mp h').2) (fun h' => (mem_sdiff.mp h').2)
    apply hz
    · exact ⟨subset_insert _ _, fun h' => hnS (h' (mem_insert_self _ _))⟩
    · rw [card_insert_of_notMem hnS]
      omega
  have he : ∑ i ∈ D, moment μ (insert i S) = ((A.card - S.card : ℕ) : ℚ) * moment μ S := by
    unfold moment
    rw [sum_comm, mul_sum]
    refine sum_congr rfl ?_
    intro B _
    by_cases hsb : S ⊆ B.val
    · have hsub : B.val \ S ⊆ D := by
        intro i hi
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_biUnion.mpr ⟨B.val, B.property, (mem_sdiff.mp hi).1⟩, (mem_sdiff.mp hi).2⟩)
      rw [if_pos hsb, ← sum_subset hsub (f := fun i => if insert i S ⊆ B.val then μ B else 0)
        (by
          intro i hi hn'
          apply if_neg
          intro his
          have hnS : i ∉ S := (mem_union.mp hi).elim
            (fun h' => (mem_sdiff.mp h').2) (fun h' => (mem_sdiff.mp h').2)
          exact hn' (mem_sdiff.mpr ⟨(insert_subset_iff.mp his).1, hnS⟩))]
      calc
        _ = ∑ _i ∈ B.val \ S, μ B :=
          sum_congr rfl fun i hi => if_pos (insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1, hsb⟩)
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsb, heq B hsb]
    · simp [insert_subset_iff, hsb]
  have hc := hsize A ha
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (show A.card - S.card ≠ 0 by omega)) hm
    (he.symm.trans hsum)

variable [Fintype α]

theorem LinkEquations.noGap (h : LinkEquations d F) : NoGap d F := by
  intro S μ hg
  obtain ⟨w, hw⟩ := h S hg.1 hg.2.1 hg.exists_member
  apply hg.2.2.1
  rw [moment_from_link μ S w hw]
  refine sum_eq_zero ?_
  intro i hi
  have hn := (mem_sdiff.mp hi).2
  have hlt := hg.2.1
  have hsub : S ⊂ insert i S :=
    ⟨subset_insert _ _, fun h' => hn (h' (mem_insert_self _ _))⟩
  rw [hg.2.2.2 _ hsub (by rw [card_insert_of_notMem hn]; omega), mul_zero]

theorem NoGap.injective (h : NoGap d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) : Function.Injective (incidence d F) := by
  intro μ ν he
  have hz : incidence d F (μ - ν) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply positive_moments_injective hd hac hvc hsize
  intro S hs hc
  exact h.propagate hs hc (fun T _ => exact_moments_zero hz T)

theorem noGap_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (h : NoGap d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hinj := h.injective hd hac hvc hsize
  refine ⟨card_le_shadow_of_injective hinj, ?_, layer_eq_card⟩
  intro he
  have hsur : Function.Surjective (incidence d F) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d F) ?_).mp hinj
    simpa only [Module.finrank_pi, Fintype.card_coe] using he
  have hall : ∀ T ∈ shadow d F, ∃ μ, SupportedDual d F T μ := by
    intro T ht
    obtain ⟨μ, hμ⟩ := of_incidence_surjective hsur ⟨T, ht⟩
    exact ⟨μ, h.supported hμ⟩
  exact (difference_shadow hd hne hac hvc hsize (difference_of_supported hac hvc hall)).2.mp he

end VCShadow
