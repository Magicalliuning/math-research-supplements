import YangMillsDampedGradient
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace YangMillsObserverGap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsDampedGradient YangMillsMomentumCovariance YangMillsLightfrontWindow
open MeasureTheory Set Filter
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

def collar (m : ℝ) : Set Spacetime := {p | m/2 < time p ∧ time p < m}

theorem collar_open (m : ℝ) : IsOpen (collar m) := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  exact (isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)

/-- A hole just below a proposed mass already rules out *all* strictly
positive energies below it, by raising a visible momentum with a boost. -/
theorem band_iff_collar (T : WightmanTheory H L) (w : T.W0) {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection (band m)=0 ↔ T.energyMomentum.projection (collar m)=0 := by
  rw [open_zero _ (band_open m),open_zero _ (collar_open m)]
  constructor
  · intro empty p hp hc
    exact empty p hp ⟨(half_pos hm).trans hc.1,hc.2⟩
  · intro empty p hp low
    obtain ⟨a,ha,ham⟩ := exists_between (max_lt (show time p < m from low.2) (half_lt_self hm))
    have atp : time p < a := (le_max_left _ _).trans_lt ha
    have half : m/2 < a := (le_max_right _ _).trans_lt ha
    have sqr : transverseSq p ≤ a^2 := by
      unfold transverseSq
      have h := (sq_le_sq₀ low.1.le (low.1.trans atp).le).mpr atp.le
      linarith [sq_nonneg (p 0)]
    obtain ⟨q,hq,et,_⟩ := at_energy T w hp low.1 (low.1.trans atp) sqr
    exact empty q hq ⟨et.symm ▸ half,et.symm ▸ ham⟩

/-- When a positive seed detects the selected PVM on open collars, the
zero of a nonnegative observer density at a strictly positive energy m
is sufficient. Integrability and positivity on the collar are explicit. -/
theorem band_of_density_zero (T : WightmanTheory H L) (w : T.W0)
    (ν : Measure Spacetime) {m : ℝ} (hm : 0 < m)
    (detect : ν (collar m)=0 → T.energyMomentum.projection (collar m)=0)
    (k : Spacetime → ℝ) (ki : Integrable k ν) (kn : 0 ≤ᵐ[ν] k)
    (kp : ∀ p ∈ collar m, 0 < k p) (empty : ∫ p, k p ∂ν = 0) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  apply (band_iff_collar T w hm).mpr
  apply detect
  have zero : k =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae kn ki).mp empty
  apply measure_mono_null (t := {p | k p ≠ 0}) (fun p hp => (kp p hp).ne')
  exact ae_iff.mp zero
end
end YangMillsObserverGap
