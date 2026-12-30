import YangMillsDampedGradient
import YangMillsSharpGradient

namespace YangMillsMassThreshold
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsAxialLorentz YangMillsMomentumCovariance YangMillsLightfrontWindow
open YangMillsDampedGradient YangMillsSharpGradient MeasureTheory Set
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def threshold (m : ℝ) := Real.sqrt (peak m)*Real.exp (-peak m)

/-- For each prescribed mass m, the stated coefficient is exactly the
threshold for absence of the open energy band. Endpoint spectral weight is allowed. -/
theorem band_iff_sharp (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection (band m) = 0 ↔
      ∀ p ∈ visible T.energyMomentum, weight p ≤ threshold m := by
  constructor
  · intro gap p hp
    have cone := in_cone T w hp
    have ht : 0 ≤ time p := time_nonneg_of_cone cone
    by_cases pos : 0 < time p
    · exact envelope ht (transverse_lower T w hm gap hp pos)
    · have hz : time p=0 := le_antisymm (le_of_not_gt pos) ht
      have hx : |p 0|=0 := le_antisymm ((axial_le_time cone).trans_eq hz) (abs_nonneg _)
      unfold weight threshold
      rw [hx,zero_mul]
      positivity
  · intro bound
    apply (open_zero _ (band_open m)).mpr
    intro p hp hb
    obtain ⟨ht,hl⟩ := hb
    let u := peak m
    have hu : 1 ≤ u := peak_ge m
    have hu0 : 0 < u := by linarith
    have hu2 : u^2-u=m^2 := peak_eq m
    have low : transverseSq p < m^2 := by
      unfold transverseSq
      nlinarith [(sq_lt_sq₀ ht.le hm.le).mpr hl,sq_nonneg (p 0)]
    have admissible : transverseSq p ≤ u^2 := by linarith
    obtain ⟨q,hq,eqt,eqx⟩ := at_energy T w hp ht hu0 admissible
    have h := bound q hq
    change |q 0| *Real.exp (-time q) ≤ Real.sqrt u*Real.exp (-u) at h
    rw [eqt,eqx,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have h' := (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp h
    have strict : u < u^2-transverseSq p := by linarith
    exact (not_le_of_gt (Real.sqrt_lt_sqrt hu0.le strict)) h'

theorem band_iff_sharp_gram (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection (band m) = 0 ↔
    ∀ v, (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) ≤ (threshold m)^2 * ‖v‖^2 := by
  let c := threshold m / Real.exp (-1)
  have hc : 0 ≤ c := by unfold c threshold; positivity
  have cancel : c*Real.exp (-1) = threshold m := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have bridge := gram_iff T w hc
  rw [cancel] at bridge
  exact (band_iff_sharp T w hm).trans bridge.symm

end
end YangMillsMassThreshold
