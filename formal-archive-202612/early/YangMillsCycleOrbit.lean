import YangMillsCycleGeometry
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsCut YangMillsResponse MeasureTheory Filter Set TopologicalSpace
open scoped Topology RealInnerProductSpace
noncomputable section
variable {g : GaugeGroup} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The exclusion is only of vectors fixed by the entire identity component.
It also works when the original matrix gauge group is disconnected. -/
def NoComponentFixed (ρ : g.image →* E →L[ℝ] E) :=
  ∀ v : E, (∀ z ∈ connectedComponent (1:g.image), ρ z v = v) → v = 0

theorem unit_displacement (ρ : g.image →* E →L[ℝ] E) (cρ : Continuous ρ)
    (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖) (nf : NoComponentFixed ρ) (v : E) (hv : ‖v‖ = 1) :
    ∃ z ∈ connectedComponent (1:g.image), 1 ≤ dist (ρ z v) v := by
  let : CompactSpace g.image := compact_image g
  let H := Subgroup.connectedComponentOfOne g.image
  let : CompactSpace H := isCompact_iff_compactSpace.mp (show IsCompact (H:Set g.image) from isClosed_connectedComponent.isCompact)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let K : PositiveCompacts H := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure K
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure K
  let f (h : H) := ρ h.val v
  have cf : Continuous f := (cρ.comp continuous_subtype_val).clm_apply continuous_const
  have avg : (∫ h, f h ∂μ) = 0 := by
    apply nf
    intro z hz
    let h : H := ⟨z,hz⟩
    rw [← (ρ z).integral_comp_comm (compact_int μ cf)]
    have he (a : H) : ρ z (f a) = f (h*a) := by
      change ρ z (ρ _ v) = ρ (z * a.val) v
      rw [map_mul]; rfl
    simp_rw [he]
    have hh := measurePreserving_mul_left μ h
    conv_rhs => rw [← hh.map_eq,integral_map hh.measurable.aemeasurable (by rw [hh.map_eq]; exact (compact_int μ cf).aestronglyMeasurable)]
  by_contra! h
  have half (z : H) : (1/2 : ℝ) ≤ inner ℝ v (f z) := by
    have hs : dist (f z) v < 1 := h z z.property
    rw [dist_comm, dist_eq_norm] at hs
    have he := norm_sub_sq_real v (f z)
    have hn : ‖f z‖ = 1 := (nρ z v).trans hv
    rw [hv,hn] at he
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg (v-f z)]) hs]
  have chi : Continuous (fun z => inner ℝ v (f z)) := continuous_const.inner cf
  have hcontra := integral_mono (integrable_const (1/2:ℝ)) (compact_int μ chi) half
  rw [integral_const,probReal_univ,one_smul,integral_inner (compact_int μ cf),avg,inner_zero_right] at hcontra
  norm_num at hcontra

end
end YangMillsCycle
