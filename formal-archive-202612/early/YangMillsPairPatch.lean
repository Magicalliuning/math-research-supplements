import YangMillsMomentumCovariance
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib

namespace YangMillsPairPatch
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

def pairLaw (μ ν : ProbabilityMeasure Spacetime) : ProbabilityMeasure Spacetime :=
  (μ.prod ν).map (measurable_fst.add measurable_snd).aemeasurable

/-- Each native separated two-word approximant is normalized by its own
norm. A product of single-word weights therefore bounds the limiting
probability of an actual finite four-momentum window from below. -/
theorem packet_lower (μ ν : ProbabilityMeasure Spacetime)
    (ρ : ℕ → ProbabilityMeasure Spacetime) (weak : Tendsto ρ atTop (𝓝 (pairLaw μ ν)))
    {A B U : Set Spacetime} 
    (op : IsOpen U) (inc : ∀ p ∈ A, ∀ q ∈ B, p+q ∈ U) :
    (μ : Measure Spacetime) A * (ν : Measure Spacetime) B ≤
      liminf (fun n => (ρ n : Measure Spacetime) U) atTop := by
  have upper := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op
  apply le_trans _ upper
  change _ ≤ ((↑(μ.prod ν) : Measure (Spacetime × Spacetime)).map (fun z => z.1+z.2)) U
  rw [Measure.map_apply (show Measurable (fun z : Spacetime × Spacetime => z.1+z.2) from measurable_fst.add measurable_snd) op.measurableSet]
  change _ ≤ ((μ : Measure Spacetime).prod (ν : Measure Spacetime)) _
  rw [← Measure.prod_prod]
  exact measure_mono (fun z hz => inc z.1 hz.1 z.2 hz.2)

/-- The sum of two points with single-packet weight in every
neighbourhood belongs to the closed physical support, provided the
two-packet law is a weak limit of laws carried by that support. -/
theorem add_in_support (μ ν : ProbabilityMeasure Spacetime) (S : Set Spacetime)
    (ρ : ℕ → ProbabilityMeasure Spacetime) (weak : Tendsto ρ atTop (𝓝 (pairLaw μ ν)))
    (carried : ∀ n, (ρ n : Measure Spacetime) (closure S)ᶜ=0)
    {p q : Spacetime} (hp : p ∈ (μ : Measure Spacetime).support)
    (hq : q ∈ (ν : Measure Spacetime).support) : p+q ∈ closure S := by
  by_contra h
  let U := (closure S)ᶜ
  have op : IsOpen U := isClosed_closure.isOpen_compl
  have near : (fun z : Spacetime × Spacetime => z.1+z.2) ⁻¹' U ∈ 𝓝 (p,q) :=
    (continuous_fst.add continuous_snd).continuousAt (op.mem_nhds h)
  rw [nhds_prod_eq] at near
  obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp near
  obtain ⟨X,hXA,hXo,hpX⟩ := mem_nhds_iff.mp hA
  obtain ⟨Y,hYB,hYo,hqY⟩ := mem_nhds_iff.mp hB
  have b := packet_lower μ ν ρ weak op
    (fun x hx y hy => sub (show (x,y) ∈ A ×ˢ B from ⟨hXA hx,hYB hy⟩))
  have z : (fun n => (ρ n : Measure Spacetime) U) = fun _ => 0 := funext carried
  rw [z,liminf_const] at b
  exact (not_le_of_gt (ENNReal.mul_pos
    ((Measure.mem_support_iff_forall _).mp hp X (hXo.mem_nhds hpX)).ne'
    ((Measure.mem_support_iff_forall _).mp hq Y (hYo.mem_nhds hqY)).ne')) b

end
end YangMillsPairPatch
