import Mathlib

namespace YangMillsWallMoments
open Finset
noncomputable section

/-- Tail of the Coulomb curvature and the gradient of the cutoff times
the potential are squared before summing on four-dimensional shells. -/
theorem cutoff_budget {tail transition volume R C : ℝ} (hR : 0<R)
    (t : tail ≤ C/R^4) (v : volume ≤ C*R^4)
    (a : transition ≤ volume/R^8) :
    tail+transition ≤ 2*C/R^4 := by
  have h := div_le_div_of_nonneg_right v (show 0≤R^8 by positivity)
  have eq : C*R^4/R^8 = C/R^4 := by field_simp
  calc
    _ ≤ C/R^4+C/R^4 := add_le_add t (a.trans (h.trans_eq eq))
    _ = _ := by ring

/-- Eliminate the unknown random wall mean from two Gaussian moments.
Inputs are for the cost multiplied by two. The three errors refer to
the global variance, the expected conditional noncentrality, and the
law of total variance with its conditional Gaussian variance. -/
theorem squared_deficit {r h H V wall shift ε₁ ε₂ ε₃ : ℝ} (hh : 0≤h)
    (glob : |V-2*r*H^2|≤ε₁) (mean : |shift-r*(H-h)|≤ε₂)
    (conditional : |wall-(V-2*r*h^2-4*h*shift)|≤ε₃) :
    |wall-2*r*(H-h)^2| ≤ ε₃+ε₁+4*h*ε₂ := by
  have h₁ := abs_le.mp glob
  have h₂ := abs_le.mp mean
  have h₃ := abs_le.mp conditional
  have hl := mul_le_mul_of_nonneg_left h₂.1 hh
  have hu := mul_le_mul_of_nonneg_left h₂.2 hh
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁.1,h₁.2,h₃.1,h₃.2,hl,hu]

theorem eighth_power {V d R r C ε : ℝ} (hr : 0≤r) (hR : 0<R)
    (hd : 0≤d) (deficit : d≤C/R^4)
    (variance : V≤r/2*d^2+ε) :
    V≤(r*C^2/2)/R^8+ε := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd deficit 2)
    (show 0≤r/2 by positivity)
  calc
    _ ≤ _ := variance
    _ ≤ r/2*(C/R^4)^2+ε := by linarith only [h]
    _ = _ := by field_simp

/-- Zero covariance with another box after subtracting each boundary
predictor gives an exact far-field covariance on the common exterior. -/
theorem covariance_replacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y gx gy : E) (outsideX : inner ℝ (x-gx) y=0)
    (outsideY : inner ℝ gx (y-gy)=0) :
    inner ℝ x y=inner ℝ gx gy ∧ |inner ℝ x y| ≤ ‖gx‖*‖gy‖ := by
  rw [inner_sub_left] at outsideX
  rw [inner_sub_right] at outsideY
  have h := (sub_eq_zero.mp outsideX).trans (sub_eq_zero.mp outsideY)
  exact ⟨h,h ▸ abs_real_inner_le_norm gx gy⟩

/-- A bound through the lattice radius R and a common far-wall error
give a fixed-coupling homogeneous susceptibility estimate. -/
theorem near_far_sum {I : Type*} [Fintype I] (near : Finset I) (v : I → ℝ)
    {nearCap plateau : ℝ} (hn : ∑ i∈near, v i ≤ nearCap)
    (hp : 0 ≤ plateau) (hf : ∀ i∉near, v i ≤ plateau) :
    ∑ i, v i ≤ nearCap + Fintype.card I * plateau := by
  classical
  have h : ∑ i∈(univ \ near), v i ≤ ∑ _i∈(univ \ near), plateau :=
    sum_le_sum fun i hi => hf i (mem_sdiff.mp hi).2
  have hcard : ((univ \ near).card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ _
  have hcap := mul_le_mul_of_nonneg_right hcard hp
  simp only [sum_const,nsmul_eq_mul] at h
  have decomp := sum_sdiff (s₁ := near) (s₂ := univ) (f := v) (subset_univ _)
  linarith only [hn,h.trans hcap,decomp]

end
end YangMillsWallMoments
