import YangMillsTwistMoment
import Mathlib.Analysis.Fourier.ZMod

/-! Exact probabilities of a phase of one physical spatial displacement.
The group order is the physical period, independent of the refinement. -/
namespace YangMillsCyclicSector
open scoped BigOperators
noncomputable section
variable {N : ℕ} [NeZero N]

def coeff (j h : ZMod N) : ℂ := (N : ℂ)⁻¹ * ZMod.stdAddChar (h*j)

theorem coefficient_mass (j : ZMod N) : ∑ h, ‖coeff j h‖ = 1 := by
  simp [coeff,ZMod.stdAddChar_apply,Circle.norm_coe,ZMod.card,NeZero.ne N]

theorem recovery (p : ZMod N → ℂ) (j : ZMod N) :
    ∑ h, coeff j h * (ZMod.dft p h) = p j := by
  have h := congrFun (ZMod.dft.symm_apply_apply p) j
  rw [ZMod.invDFT_apply] at h
  simpa only [coeff,smul_eq_mul,Finset.mul_sum,mul_assoc] using h

theorem sector_error (p twisted : ZMod N → ℂ) (j : ZMod N) {e : ℝ}
    (err : ∀ h, ‖ZMod.dft p h-twisted h‖ ≤ e) :
    ‖p j-∑ h, coeff j h*twisted h‖ ≤ e := by
  nth_rw 1 [← recovery p j]
  exact YangMillsTwistMoment.filter_stability _ _ _ _ (coefficient_mass j) fun h _ => err h

theorem window_count (F : Finset (ZMod N)) (p : ZMod N → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (cap : ∀ j ∈ F, p j ≤ u) :
    (∑ j ∈ F, p j) ≤ (N : ℝ)*u := by
  have h : F.card ≤ N := by simpa only [ZMod.card] using Finset.card_le_univ F
  calc
    _ ≤ ∑ _j ∈ F, u := Finset.sum_le_sum cap
    _ = (F.card : ℝ)*u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu

end
end YangMillsCyclicSector
