import YangMillsGroundForm
import YangMillsKineticHaar

import YangMillsGoodFiber
import Mathlib.Tactic

namespace YangMillsPairedCut
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer MeasureTheory
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

/-- Only move the temporal Haar link, keeping the latent previous slice V fixed. -/
theorem align_left (a τ : Temporal g l) (U V : Slice g l) (e : SpatialEdge l) :
    mixed (gauge a U) V (a*τ) e = a e.1 * mixed U V τ e * (a e.1)⁻¹ := by
  simp [mixed,YangMillsWilsonTransfer.gauge,mul_assoc]

theorem align_right (a τ : Temporal g l) (U V : Slice g l) (e : SpatialEdge l) :
    mixed V (gauge a U) (τ*a⁻¹) e = mixed V U τ e := by
  simp [mixed,YangMillsWilsonTransfer.gauge,mul_assoc]

/-- On the two cuts the changes of variables have opposite orientations.
Their joint product Haar law is preserved conditional on a fixed pair of
endpoints, even when the integrating bridge couples the two latent slices. -/
theorem align_pair_preserves (C : WilsonFamily g) (a b : Temporal g l) :
    MeasurePreserving (fun p : Temporal g l × Temporal g l => (a*p.1, p.2*b⁻¹))
        ((timeHaar C l).prod (timeHaar C l)) ((timeHaar C l).prod (timeHaar C l)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := YangMillsCycle.right_invariant C
  have left : MeasurePreserving (fun τ : Temporal g l => a*τ) (timeHaar C l) (timeHaar C l) :=
    measurePreserving_pi (α := fun _ : SpatialSite l => g.image) (β := fun _ : SpatialSite l => g.image)
      _ _ (fun v => measurePreserving_mul_left C.haar (a v))
  have right : MeasurePreserving (fun τ : Temporal g l => τ*b⁻¹) (timeHaar C l) (timeHaar C l) :=
    measurePreserving_pi (α := fun _ : SpatialSite l => g.image) (β := fun _ : SpatialSite l => g.image)
      _ _ (fun v => measurePreserving_mul_right C.haar (b v)⁻¹)
  exact left.prod right

/-- At a fixed pair of boundary slices, integration over the two open
arcs factorizes. The two source-weighted arc functions need only be
integrable with respect to their separate reference measures. -/
theorem open_arcs {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : X → ℝ) (B : Y → ℝ) :
    (∫ p, A p.1 * B p.2 ∂μ.prod ν)=(∫ x, A x ∂μ)*(∫ y, B y ∂ν) := by
  exact integral_prod_mul A B

theorem pair_floor {B a b : ℝ} (ha : Real.exp (-B) ≤ a) (hb : Real.exp (-B) ≤ b) :
    Real.exp (-(2*B)) ≤ a*b := by
  rw [show -(2*B) = -B + -B by ring, Real.exp_add]
  exact mul_le_mul ha hb (Real.exp_pos _).le ((Real.exp_pos _).le.trans ha)

/-- Square-integrable tails for the moving-cut comparison, using the actual
cutoff source measure. Fourth moments suffice without a uniform point bound. -/
theorem source_tail {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    {M : ℝ} (hM : 0 < M) (h : Integrable (fun x => f x^4) μ)
    (t : Integrable (fun x => if M < abs (f x) then f x^2 else 0) μ) :
    M^2*(∫ x, if M < abs (f x) then f x^2 else 0 ∂μ) ≤ ∫ x, f x^4 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono (t.const_mul _) h
  intro x
  dsimp only
  split_ifs with hm
  · have hs := (sq_le_sq₀ hM.le (abs_nonneg _)).mpr hm.le
    rw [sq_abs] at hs
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (f x))]
  · rw [mul_zero]; positivity
end
end YangMillsPairedCut
