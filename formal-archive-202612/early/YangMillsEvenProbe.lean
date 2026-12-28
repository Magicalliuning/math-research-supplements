import Mathlib

namespace YangMillsEvenProbe
open MeasureTheory
noncomputable section

/-- The first-order error cancels in expectation when the unshifted
noise is centered Gaussian and the bounded probe is even. The
argument accepts any two shifts with equal expectations. -/
theorem quadratic_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (plus minus center : Ω → ℝ) (C : ℝ)
    (ip : Integrable plus μ) (im : Integrable minus μ) (ic : Integrable center μ)
    (symm : ∫ z, plus z ∂μ = ∫ z, minus z ∂μ)
    (taylor : ∀ z, |plus z + minus z - 2*center z| ≤ 2*C) :
    |(∫ z, plus z ∂μ)-(∫ z, center z ∂μ)| ≤ C := by
  let f := fun z => plus z + minus z - 2*center z
  have einf : Integrable f μ := (ip.add im).sub (ic.const_mul 2)
  have ident : ∫ z, f z ∂μ = 2*((∫ z, plus z ∂μ)-(∫ z, center z ∂μ)) := by
    unfold f
    rw [integral_sub (f:=fun z => plus z+minus z) (g:=fun z => 2*center z) (ip.add im) (ic.const_mul 2),integral_add ip im,integral_const_mul,←symm]
    ring
  have low := integral_mono (integrable_const (μ:=μ) (-(2*C))) einf
    (fun z => (abs_le.mp (taylor z)).1)
  have high := integral_mono einf (integrable_const (μ:=μ) (2*C))
    (fun z => (abs_le.mp (taylor z)).2)
  rw [ident] at low high
  simp only [integral_const,probReal_univ,one_smul] at low high
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem heat_plateau {v w E C B : ℝ} (close : |v-w| ≤ E)
    (decay : w ≤ C*B) (floorBound : E ≤ C*B) : v ≤ 2*C*B := by
  linarith [(abs_le.mp close).2]

end
end YangMillsEvenProbe
