import ShadowReduction

/-!
# Local linear equations also force rigidity

The coefficients below may be signed and may depend on the lower face.
An off-face vanishing condition on the dual rows is sufficient. The
antichain condition recovers the constant moment from a complement.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}
variable {T E B : Finset α} {μ : F → ℚ}

/-- Only moments outside the interval of subsets of T must vanish. -/
def SupportedDual (d : ℕ) (F : Finset (Finset α)) (T : Finset α) (μ : F → ℚ) : Prop :=
  Dual d F T μ ∧ ∀ S : Finset α, S.card ≤ d → ¬ S ⊆ T → moment μ S = 0

theorem SupportedDual.no_external_omission (h : SupportedDual d F T μ)
    (hm : Missing d F E B) (hne : moment μ E ≠ 0) : B ⊆ T := by
  by_contra hnot
  have hz := hm.cell_zero μ
  rw [cell_formula_between μ B (E \ B) disjoint_sdiff (by
    rw [union_sdiff_of_subset hm.sub]
    intro U hbu _ hu
    have := hm.size
    exact h.2 U (by omega) (fun hut => hnot (hbu.trans hut))),
    union_sdiff_of_subset hm.sub] at hz
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne hz

variable [Fintype α]

theorem LinkEquations.supported (hl : LinkEquations d F) (h : Dual d F T μ) :
    SupportedDual d F T μ := by
  refine ⟨h, ?_⟩
  intro S hs hn
  generalize hk : d - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases hs.eq_or_lt with he | hlt
    · rw [h.values S he, if_neg (fun heq => hn (le_of_eq heq))]
    have hne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with hh | hh
      · exact (hn (hh.symm ▸ empty_subset _)).elim
      · exact hh
    by_cases hex : ∃ A ∈ F, S ⊆ A
    · obtain ⟨w, hw⟩ := hl S hne hlt hex
      rw [moment_from_link μ S w hw]
      refine sum_eq_zero ?_
      intro i hi
      have hc := card_insert_of_notMem (mem_sdiff.mp hi).2
      rw [ih (d - (insert i S).card) (by omega) (insert i S) (by omega)
        (fun hit => hn ((subset_insert _ _).trans hit)) rfl, mul_zero]
    · exact sum_eq_zero fun A _ => if_neg fun hsa => hex ⟨_, A.property, hsa⟩

theorem SupportedDual.on_star (h : SupportedDual d F T μ)
    (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (A : F) (hta : T ⊆ A.val) : μ A = moment μ ∅ := by
  apply eq_empty_moment hac hvc
  intro S hs hne hc
  apply h.2 S hc
  intro hst
  obtain ⟨i, hi⟩ := hne
  exact (mem_sdiff.mp (hs hi)).2 (hta (hst hi))

theorem SupportedDual.on_supersets (h : SupportedDual d F T μ)
    (hac : IsAC F) (hvc : F.vcDim ≤ d) (hte : T ⊆ E) :
    moment μ E = ((univ.filter (fun A : F => E ⊆ A.val)).card : ℚ) * moment μ ∅ := by
  unfold moment
  rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro A ha
  exact h.on_star hac hvc A (hte.trans (mem_filter.mp ha).2)

theorem SupportedDual.nonzero (h : SupportedDual d F T μ)
    (hac : IsAC F) (hvc : F.vcDim ≤ d) (hte : T ⊆ E)
    (he : InHull F E) : moment μ E ≠ 0 := by
  have hne : moment μ ∅ ≠ 0 := by
    intro hz
    have h1 := h.1.one
    rw [h.on_supersets hac hvc Subset.rfl, hz, mul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨A, ha, hea⟩ := he
  have hmem : (univ.filter (fun U : F => E ⊆ U.val)).Nonempty :=
    ⟨⟨A, ha⟩, mem_filter.mpr ⟨mem_univ _, hea⟩⟩
  rw [h.on_supersets hac hvc hte]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hmem).ne') hne

theorem supported_omits_empty (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hall : ∀ T ∈ shadow d F, ∃ μ, SupportedDual d F T μ)
    (he : E ∈ shadow (d + 1) F) : Missing d F E ∅ := by
  obtain ⟨B, hb⟩ := exists_missing hvc (mem_shadow.mp he).1
  have heq : B = ∅ := by
    rw [← subset_empty]
    intro i hi
    obtain ⟨μ, hμ⟩ := hall _ (subface he (hb.sub hi))
    have hn := hμ.nonzero hac hvc (erase_subset _ _) (mem_shadow.mp he).2
    exact (notMem_erase i E (hμ.no_external_omission hb hn hi)).elim
  rwa [heq] at hb

theorem difference_of_supported (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hall : ∀ T ∈ shadow d F, ∃ μ, SupportedDual d F T μ) :
    ∀ A ∈ F, ∀ B ∈ F, (B \ A).card ≤ d := by
  intro A ha B hb
  by_contra! hlt
  obtain ⟨E, _, he, hc⟩ := exists_subsuperset_card_eq
    (empty_subset (B \ A)) (n := d+1) (by simp) hlt
  have hf : E ∈ shadow (d+1) F := mem_shadow.mpr ⟨hc, B, hb, he.trans sdiff_subset⟩
  have hm := supported_omits_empty hac hvc hall hf
  exact hm.absent A ha (disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp he).2)

theorem link_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F) (hvc : F.vcDim ≤ d)
    (hsize : Large d F) (hl : LinkEquations d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hinj := link_incidence_injective hd hac hvc hsize hl
  refine ⟨card_le_shadow_of_injective hinj, ?_, layer_eq_card⟩
  intro he
  have hsur : Function.Surjective (incidence d F) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := incidence d F) ?_).mp hinj
    simpa only [Module.finrank_pi, Fintype.card_coe] using he
  have hall : ∀ T ∈ shadow d F, ∃ μ, SupportedDual d F T μ := by
    intro T ht
    obtain ⟨μ, hμ⟩ := of_incidence_surjective hsur ⟨T, ht⟩
    exact ⟨μ, hl.supported hμ⟩
  exact (difference_shadow hd hne hac hvc hsize (difference_of_supported hac hvc hall)).2.mp he

end VCShadow
