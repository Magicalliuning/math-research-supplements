import SimplexBarrier

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n k : ℕ} {K : Set (V d)} {A : Finset (V d)}

lemma domination_bound {ν μ : Measure (V d)} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : ν.restrict (A : Set (V d))ᶜ ≤ μ) {S : Set (V d)} (hs : MeasurableSet S) :
    |ν.real S - μ.real S| ≤ ν.real A := by
  have he (T : Set (V d)) (ht : MeasurableSet T) : ν.real T ≤ ν.real A + μ.real T := by
    have hsub : T ⊆ (A : Set (V d)) ∪ (T ∩ (A : Set (V d))ᶜ) := by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ?_))
    rw [← measureReal_restrict_apply ht]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h T)
  have hc := he _ hs.compl
  rw [measureReal_compl hs,measureReal_compl hs,probReal_univ,probReal_univ] at hc
  exact abs_le.mpr ⟨by linarith,by linarith [he _ hs]⟩

lemma atom_bound (hk : IsConvexBody K) {B : Set (V d)} (hb : MeasurableSet B)
    (ha : (A : Set (V d)) ⊆ B)
    (hs : ∀ u : Fin (n+1) → V d, (∀ i, u i ∈ B) → (∑ i, u i) = (n+1) • center K →
      ∀ i, u i ∉ A)
    {ν : Measure (V d)} [IsProbabilityMeasure ν]
    (hdom : ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K)
    (h : Joint (fixedSum (n+1) K ((n+1) • center K)) (fun _ => ν)) :
    ν.real A ≤ (n:ℝ) * (1-(uniformOn K).real B) := by
  have := uniformOn_probability hk
  obtain ⟨π,hπ,hx,hm⟩ := h
  change ∀ i, π.map (fun x => x i) = ν at hm
  let J := (@Finset.univ (Fin (n+1)) _).erase 0
  let F (i : Fin (n+1)) := {u : Fin (n+1) → V d | u i ∈ Bᶜ}
  have hsub : (fun u : Fin (n+1) → V d => u 0) ⁻¹' (A : Set (V d)) ≤ᵐ[π]
      ⋃ i ∈ J, F i := by
    filter_upwards [hx] with u hu
    intro h0
    by_contra hbad
    have hmem (i : Fin (n+1)) : u i ∈ B := by
      by_cases he : i = 0
      · rw [he]; exact ha h0
      · by_contra hn
        exact hbad (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,hn⟩⟩)
    exact hs u hmem hu.2 0 h0
  have he (i : Fin (n+1)) : π.real (F i) = ν.real Bᶜ := by
    rw [← hm i,SimplexCone.map_real (measurable_pi_apply i) hb.compl]
    rfl
  have hx' : ν.real Bᶜ ≤ (uniformOn K).real Bᶜ := by
    have hsub' : Bᶜ ⊆ (A : Set (V d))ᶜ := compl_subset_compl.mpr ha
    have hle := hdom Bᶜ
    rw [Measure.restrict_apply hb.compl,inter_eq_self_of_subset_left hsub'] at hle
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hν : ν.real Bᶜ ≤ 1-(uniformOn K).real B := by
    rw [measureReal_compl hb,probReal_univ]
    rw [measureReal_compl hb,probReal_univ,measureReal_compl hb,probReal_univ] at hx'
    exact hx'
  rw [← hm 0,SimplexCone.map_real (μ := π) (measurable_pi_apply (0 : Fin (n+1))) A.measurableSet]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top π _) (measure_mono_ae hsub))
    ((measureReal_biUnion_finset_le J F).trans ?_)
  simp only [he,Finset.sum_const,J,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg _)

/-- On every simplex one can force every relaxed law for the indicated
interior contacts to have arbitrarily little atomic mass on the contacts.
The same bound controls the discrepancy on every measurable set. -/
theorem simplex_atom_limit (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (hd : 2 ≤ d) (he : k+2 = d+1) {ε : ℝ} (hε : 0 < ε) :
    let K := body b
    Exact (k+2) K ∧
    ∃ A B, InteriorSimplex K A ∧ IsCompact B ∧ (A : Set (V d)) ⊆ B ∧ B ⊆ K ∧
      1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real B ∧
      1 - ε < (uniformOn K).real B ∧ PairFree k K A B ∧
      ∀ (ν : Measure (V d)), IsProbabilityMeasure ν →
        ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K →
        Joint (fixedSum (k+2) K ((k+2) • center K)) (fun _ => ν) →
        ν.real A < ε ∧ ∀ S, MeasurableSet S → |ν.real S - (uniformOn K).real S| < ε := by
  have := uniformOn_probability (simplex_body b)
  let δ := min (1/((k+2:ℕ):ℝ)) (min ε (ε / ((k+1:ℕ):ℝ)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,B,hA,hB,ha,hb,hv,hs⟩ := simplex_sparse b hd he hδ
  refine ⟨(simplex_mix (by omega) b).exact _ he.ge,A,B,hA,hB,ha,hb,
    lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hv,
    lt_of_le_of_lt (sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) _) hv,
    sparse_pair_free (by omega) ha hb hs,?_⟩
  intro ν hν hdom hj
  have hh := atom_bound (simplex_body b) hB.measurableSet ha hs hdom hj
  have hlt : 1-(uniformOn (body b)).real B < ε / ((k+1:ℕ):ℝ) :=
    (sub_lt_comm.mp hv).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ (by positivity),mul_comm] at hlt
  have h := hh.trans_lt hlt
  exact ⟨h,fun S hS => (domination_bound hdom hS).trans_lt h⟩

end Wang
