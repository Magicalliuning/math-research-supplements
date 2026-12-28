import YangMillsStarGain
import YangMillsStarReflection
import YangMillsStarMaxwell

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set YangMillsWilsonLink YangMillsStarCover YangMillsStarSource
open YangMillsStarRemainder YangMillsStarMaxwell YangMillsStarReflection
open scoped BigOperators

example {l : ℕ+} (hl : 2 ∣ l.val) (p : Face l) :
    ∃! k : Fin 4, chosen hl (boundary p k) := unique_pivot hl p

example {l : ℕ+} {g : GaugeGroup} (hl : 2 ∣ l.val) (C : WilsonFamily g) (β : ℝ)
    (F : Configuration g l → ℝ) (cF : Continuous F) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) =
      (∫ v, ∫ z, (∏ e, Real.exp (-β*localAction hl (exterior hl v) e (z e))) *
        F (fill hl (exterior hl v) z) ∂Measure.pi (fun _ : Pivot hl => C.haar)
          ∂Measure.pi (fun _ : Retained hl => C.haar)) /
      (∫ v : Retained hl → g.image, ∏ e, ∫ u, Real.exp (-β*localAction hl (exterior hl v) e u)
        ∂C.haar ∂Measure.pi (fun _ : Retained hl => C.haar)) := wilson_reading hl C β F cF

example (L A : ℝ → ℝ) (hL : ∀ t, HasDerivAt L (A t) t)
    (hA : ∀ x t : ℝ, 0 ≤ x → x ≤ t → 0 < t → A t*x ≤ A x*t)
    (hm : MonotoneOn (fun t => t*(1-A t)) (Ici 0)) (hu : ∀ t : ℝ, 0 ≤ t → t*(1-A t) ≤ 3/2)
    (β d : ℝ) (hb : 3 ≤ β) (hd : d ∈ Icc 0 6) :
    β*d^2/64 ≤ L (6*β)-L (β*(6-d))-(β*A (6*β)/6)*(6*d-d^2/2) :=
  remainder_lower L A hL hA hm hu hb hd.1 hd.2

example {I : Type*} [Fintype I] (b : I → Fin 6 → ℝ) (u : I → ℝ) :
    (∑ e, ∑ i, (b e i-u e)^2) - (∑ e, ∑ i, (b e i-center (b e))^2) =
      ∑ e, (∑ i, (u e-b e i))^2 / 6 := schur_correction b u

example {g : GaugeGroup} {l : ℕ+} (hl : 2 ∣ l.val) (U : Configuration g l) :
    retained hl (reflect U) = reflectRetained hl (retained hl U) := reflection_equivariant hl U
#print axioms YangMillsStarCover.parity_cover
#print axioms YangMillsStarCover.straight
#print axioms YangMillsStarCover.parity_step
#print axioms YangMillsStarCover.unique_pivot
#print axioms YangMillsStarCover.chosen_boundary
#print axioms YangMillsStarCover.cost_fill
#print axioms YangMillsStarCover.action_split
#print axioms YangMillsStarCover.weight_split
#print axioms YangMillsStarCover.marginal_weight
#print axioms YangMillsStarCover.marginal_product_source
#print axioms YangMillsStarDisorder.private_link_gain
#print axioms YangMillsStarGain.effective_gain
#print axioms YangMillsStarMaxwell.center_residual
#print axioms YangMillsStarMaxwell.complete_square
#print axioms YangMillsStarMaxwell.schur_minimum
#print axioms YangMillsStarMaxwell.schur_correction
#print axioms YangMillsStarMaxwell.pair_variance
#print axioms YangMillsStarMaxwell.pair_first
#print axioms YangMillsStarMaxwell.pair_second
#print axioms YangMillsStarRadial.potential_sandwich
#print axioms YangMillsStarRadial.observable_bounds
#print axioms YangMillsStarRadial.coefficient_bounds
#print axioms YangMillsStarReflection.parity_site
#print axioms YangMillsStarReflection.reflection_chosen
#print axioms YangMillsStarReflection.two_translation
#print axioms YangMillsStarReflection.reflection_equivariant
#print axioms YangMillsStarReflection.pairing_preserved
#print axioms YangMillsStarRemainder.remainder_lower
#print axioms YangMillsStarRemainder.loop_threshold
#print axioms YangMillsStarSource.assemble
#print axioms YangMillsStarSource.split_integral
#print axioms YangMillsStarSource.wilson_reading
