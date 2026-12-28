import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

namespace YangMillsGoodFiber
open MeasureTheory
noncomputable section

/-- Squared-error projection onto constants in an actual probability fiber. -/
theorem least_squares {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : Y → ℝ) (hi : Integrable f μ) (hii : Integrable (fun y => f y^2) μ) (b : ℝ) :
    (∫ y, (f y-b)^2 ∂μ) = (∫ y, (f y-(∫ z, f z ∂μ))^2 ∂μ) + ((∫ z, f z ∂μ)-b)^2 := by
  have eqn (a : ℝ) : (∫ y, (f y-a)^2 ∂μ) = (∫ y, f y^2 ∂μ)-2*a*(∫ y, f y ∂μ)+a^2 := by
    have hm : Integrable (fun y => 2*a*f y) μ := hi.const_mul _
    simp_rw [show ∀ y, (f y-a)^2 = (f y^2-2*a*f y)+a^2 by intro y; ring]
    have hs : Integrable (fun y => f y^2-2*a*f y) μ := hii.sub hm
    rw [integral_add hs (integrable_const _),integral_sub hii hm,integral_const_mul]
    simp
  rw [eqn,eqn]
  ring

/-- A common likelihood floor for any predictor from the previous slice gives
a lower bound by the variance over the current good fiber. Both laws here
are normalized on their respective fibers; r need not integrate to one. -/
theorem regression {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (σ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (f : Y → ℝ) (g : X → ℝ) (r : Y → X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (floor : ∀ y x, a ≤ r y x)
    (fi : Integrable f ν) (fii : Integrable (fun y => f y^2) ν)
    (gi : Integrable g σ) (gii : Integrable (fun x => g x^2) σ)
    (i1 : ∀ y, Integrable (fun x => (f y-g x)^2) σ)
    (i2 : ∀ y, Integrable (fun x => r y x*(f y-g x)^2) σ)
    (i3 : Integrable (fun y => (f y-(∫ x, g x ∂σ))^2) ν)
    (i4 : Integrable (fun y => ∫ x, r y x*(f y-g x)^2 ∂σ) ν) :
    a*(∫ y, (f y-(∫ z, f z ∂ν))^2 ∂ν) ≤ ∫ y, ∫ x, r y x*(f y-g x)^2 ∂σ ∂ν := by
  let b := ∫ x, g x ∂σ
  have loc (y : Y) : a*(f y-b)^2 ≤ ∫ x, r y x*(f y-g x)^2 ∂σ := by
    have est := integral_mono ((i1 y).const_mul a) (i2 y)
      (fun x => mul_le_mul_of_nonneg_right (floor y x) (sq_nonneg (f y-g x)))
    rw [integral_const_mul] at est
    apply le_trans _ est
    apply mul_le_mul_of_nonneg_left _ ha
    simp_rw [show ∀ x, (f y-g x)^2=(g x-f y)^2 by intro x; ring]
    rw [least_squares σ g gi gii (f y)]
    have pos : 0 ≤ ∫ x, (g x-(∫ z, g z ∂σ))^2 ∂σ := integral_nonneg (fun x => sq_nonneg (g x-(∫ z, g z ∂σ)))
    dsimp only [b]
    linarith
  have bound := integral_mono (i3.const_mul a) i4 loc
  rw [integral_const_mul,least_squares ν f fi fii] at bound
  linarith [mul_nonneg ha (sq_nonneg ((∫ z, f z ∂ν)-(∫ x, g x ∂σ)))]

/-- Conditioning the row on a common good latent set before comparing it
avoids paying for the normalization of the unrestricted Wilson row. -/
theorem restricted_floor {p w z m b t : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hz : 0 < z)
    (hb : 0 ≤ b) (hw : b ≤ w) (cap : z ≤ m) (mass : t ≤ p) :
    t*b/m ≤ p*w/z := by
  apply (div_le_div_iff₀ hm hz).mpr
  have h₁ := mul_le_mul mass hw hb hp
  exact mul_le_mul h₁ cap hz.le (mul_nonneg hp (hb.trans hw))

end
end YangMillsGoodFiber
