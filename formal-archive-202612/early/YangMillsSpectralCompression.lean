import YangMillsMomentumCovariance

namespace YangMillsSpectralCompression
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
variable {H : HilbertSpace}

theorem compressed (E : EnergyMomentumMeasure H) {s : Set Spacetime} (hs : MeasurableSet s)
    (v : H.carrier) : E.diagonal (E.projection s v) = (E.diagonal v).restrict s := by
  ext t ht
  rw [Measure.restrict_apply ht]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  change ((E.diagonal _).real t : ℂ) = ((E.diagonal _).real (t ∩ s) : ℂ)
  rw [E.diagonalIdentity ht,E.diagonalIdentity (ht.inter hs)]
  have right : E.projection t (E.projection s v) = E.projection (t ∩ s) v := DFunLike.congr_fun (E.intersection ht hs) v
  rw [right,← E.selfAdjoint hs,ContinuousLinearMap.adjoint_inner_left]
  have innerP := DFunLike.congr_fun (E.intersection hs (ht.inter hs)) v
  change E.projection s (E.projection (t ∩ s) v) = _ at innerP
  rw [show s ∩ (t ∩ s) = t ∩ s by ext p; simp] at innerP
  rw [innerP]

/-- Quadratic control for all states is equivalent to ordinary pointwise
control on the union of diagonal supports. No cyclic-vector assumption. -/
theorem readings_iff (E : EnergyMomentumMeasure H) (F : Spacetime → ℝ)
    (hF : Continuous F) (integrable : ∀ v, Integrable F (E.diagonal v)) (c : ℝ) :
    (∀ v, (∫ p, F p ∂E.diagonal v) ≤ ∫ _ : Spacetime, c ∂E.diagonal v) ↔
      ∀ p ∈ visible E, F p ≤ c := by
  constructor
  · intro h p hp
    by_contra! worse
    obtain ⟨b,hb,hl⟩ := exists_between worse
    let s := {q | b < F q}
    have hs : IsOpen s := isOpen_lt continuous_const hF
    obtain ⟨v,hv⟩ := mem_iUnion.mp hp
    have positive := (Measure.mem_support_iff_forall _).mp hv s (hs.mem_nhds hl)
    have comp := h (E.projection s v)
    rw [compressed E hs.measurableSet] at comp
    have lower : (∫ _ : Spacetime, b ∂(E.diagonal v).restrict s) ≤ ∫ q in s, F q ∂E.diagonal v :=
      integral_mono_ae (integrable_const _) (integrable v).integrableOn
        ((ae_restrict_mem hs.measurableSet).mono fun _ hq => le_of_lt hq)
    have Hm := lower.trans comp
    simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at Hm
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hb (ENNReal.toReal_pos positive.ne' (measure_ne_top _ _)))) Hm
  · intro h v
    apply integral_mono_ae (integrable v) (integrable_const _)
    have supported : ∀ᵐ p ∂E.diagonal v, p ∈ (E.diagonal v).support := Measure.support_mem_ae
    exact supported.mono fun p hp => h p (mem_iUnion.mpr ⟨v,hp⟩)

theorem total_mass (E : EnergyMomentumMeasure H) (v : H.carrier) :
    (E.diagonal v).real univ = ‖v‖^2 := by
  have hu := congrArg Complex.re (E.diagonalIdentity MeasurableSet.univ v)
  simpa [E.univ,← Complex.ofReal_pow,← norm_sq_eq_re_inner] using hu

end
end YangMillsSpectralCompression
