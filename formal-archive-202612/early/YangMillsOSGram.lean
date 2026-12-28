import YangMillsOSLocalization

/-! The two independent positions of a reflected Wilson test give the
diagonal heat of the Bochner-smeared state. This is a Hilbert-space identity
for arbitrary bounded heat operators and integrable plant vectors. -/
namespace YangMillsOSGram
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set YangMillsPhaseInfrared
open scoped Topology ComplexConjugate
noncomputable section

variable {K : HilbertSpace}
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {u : X → K.carrier} {v : Y → K.carrier}

theorem integral_left (hu : Integrable u μ) (y : K.carrier) :
    (∫ x, inner ℂ (u x) y ∂μ) = inner ℂ (∫ x, u x ∂μ) y := by
  calc
    _ = ∫ x, conj (inner ℂ y (u x)) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => (inner_conj_symm ..).symm
    _ = _ := by rw [integral_conj,integral_inner hu,inner_conj_symm]

theorem paired_integral (hu : Integrable u μ) (hv : Integrable v ν)
    (U : K.carrier →L[ℂ] K.carrier) :
    (∫ x, ∫ y, inner ℂ (u x) (U (v y)) ∂ν ∂μ) =
      inner ℂ (∫ x, u x ∂μ) (U (∫ y, v y ∂ν)) := by
  have hU := U.integrable_comp hv
  simp_rw [integral_inner hU, U.integral_comp_comm hv]
  exact integral_left hu _

/-- A pair-kernel identity on individual positions implies the exact
phase heat readout for an averaged plant. In particular, the comparison
holds for the same smearing width at all tested times. -/
theorem smeared_reading (E : EnergyMomentumMeasure K) (U : ℕ → K.carrier →L[ℂ] K.carrier)
    (spec : ∀ w n, inner ℂ w (U n w) = (heat (E.diagonal w) n : ℂ))
    (hu : Integrable u μ) (W : ℕ → X → X → ℂ)
    (kernel : ∀ n, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W n x y = inner ℂ (u x) (U n (u y))) (n : ℕ) :
    (∫ x, ∫ y, W n x y ∂μ ∂μ) = (heat (E.diagonal (∫ x, u x ∂μ)) n : ℂ) := by
  calc
    _ = ∫ x, ∫ y, inner ℂ (u x) (U n (u y)) ∂μ ∂μ :=
      integral_congr_ae ((kernel n).mono (fun _ hy => integral_congr_ae hy))
    _ = _ := (paired_integral hu hu (U n)).trans (spec _ n)

end
end YangMillsOSGram
