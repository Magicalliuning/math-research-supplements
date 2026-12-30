import Quadrature

/-!
Monotone inner exhaustion in the original volume normalization. The chosen
points for a scalar test may vary with the approximating body.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set Filter Topology
open scoped ENNReal

private abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem volume_body_pos {d : ℕ} {K : Set (X d)} (hK : IsConvexBody K) :
    0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2) (measure_mono interior_subset)

theorem uniformOn_tendsto_of_exhaustion {d : ℕ} {K : Set (X d)} (hK : IsConvexBody K)
    {P : ℕ → Set (X d)} (hp : ∀ j, IsCompact (P j)) (hmono : Monotone P)
    (he : (⋃ j, P j) =ᵐ[volume] K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}
    (hf : Continuous f) :
    Tendsto (fun j => ∫ x, f x ∂uniformOn (P j)) atTop (𝓝 (∫ x, f x ∂uniformOn K)) := by
  have hv : Tendsto (fun j => volume (P j)) atTop (𝓝 (volume K)) := by
    rw [← measure_congr he]
    exact tendsto_measure_iUnion_atTop hmono
  have hn : (volume K).toReal ≠ 0 :=
    (ENNReal.toReal_pos (volume_body_pos hK).ne' hK.1.measure_lt_top.ne).ne'
  have hvol := ((ENNReal.tendsto_toReal hK.1.measure_lt_top.ne).comp hv).inv₀ hn
  have hi : IntegrableOn f (⋃ j, P j) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set he]
    exact ContinuousOn.integrableOn_compact hK.1 hf.continuousOn
  have hlim := tendsto_setIntegral_of_monotone (fun j => (hp j).measurableSet) hmono hi
  rw [setIntegral_congr_set he] at hlim
  simpa only [uniformOn, integral_smul_measure, ENNReal.toReal_inv, Function.comp_apply]
    using hvol.smul hlim

theorem mix_of_exhaustion {d n : ℕ} (hn : 0 < n) {K : Set (X d)} (hK : IsConvexBody K)
    {P : ℕ → Set (X d)} (hp : ∀ j, IsCompact (P j)) (hmono : Monotone P)
    (hsub : ∀ j, P j ⊆ K) (he : (⋃ j, P j) =ᵐ[volume] K)
    (hmix : ∀ᶠ j in atTop, IsConvexBody (P j) ∧ CompletelyMixable n (uniformOn (P j))) :
    CompletelyMixable n (uniformOn K) := by
  classical
  apply (body_quadrature_iff hn hK).2
  intro f hf
  have hchoose (j : ℕ) : ∃ x : Fin n → X d,
      (IsConvexBody (P j) ∧ CompletelyMixable n (uniformOn (P j))) →
        (∀ i, x i ∈ K) ∧
        ∑ i, x i = n • (∫ y, y ∂uniformOn (P j)) ∧
        ∑ i, f (x i) = (n : ℝ) * ∫ y, f y ∂uniformOn (P j) := by
    by_cases h : IsConvexBody (P j) ∧ CompletelyMixable n (uniformOn (P j))
    · obtain ⟨x,hx,hv,hs⟩ := (body_quadrature_iff hn h.1).mp h.2 f hf
      exact ⟨x,fun _ => ⟨fun i => hsub j (hx i),hv,hs⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose x hx using hchoose
  have hxK : ∀ᶠ j in atTop, x j ∈ {z : Fin n → X d | ∀ i, z i ∈ K} :=
    hmix.mono fun j h => (hx j h).1
  obtain ⟨y,hy,φ,hφ,hlim⟩ := (isCompact_pi_infinite (fun _ : Fin n => hK.1)).isSeqCompact.subseq_of_frequently_in hxK.frequently
  have hφm := hφ.tendsto_atTop.eventually hmix
  refine ⟨y,hy,?_,?_⟩
  · have hc : Continuous (fun z : Fin n → X d => ∑ i, z i) := by fun_prop
    have ha := (hc.tendsto y).comp hlim
    have hb := (uniformOn_tendsto_of_exhaustion hK hp hmono he
      (f := fun z => z) continuous_id).comp hφ.tendsto_atTop
    have ht : Tendsto (fun j => n • ∫ z, z ∂uniformOn (P (φ j))) atTop
        (𝓝 (n • ∫ z, z ∂uniformOn K)) := hb.const_smul n
    exact tendsto_nhds_unique ha (ht.congr' (hφm.mono fun j h => (hx (φ j) h).2.1.symm))
  · have hc : Continuous (fun z : Fin n → X d => ∑ i, f (z i)) := by fun_prop
    have ha := (hc.tendsto y).comp hlim
    have hb := (uniformOn_tendsto_of_exhaustion hK hp hmono he hf).comp hφ.tendsto_atTop
    have ht : Tendsto (fun j => (n : ℝ) * ∫ z, f z ∂uniformOn (P (φ j))) atTop
        (𝓝 ((n : ℝ) * ∫ z, f z ∂uniformOn K)) := hb.const_mul (n : ℝ)
    exact tendsto_nhds_unique ha (ht.congr' (hφm.mono fun j h => (hx (φ j) h).2.2.symm))

#print axioms uniformOn_tendsto_of_exhaustion
#print axioms mix_of_exhaustion

end OMA.S_finance_convex_body_complete_mixability
