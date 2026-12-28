import YangMillsPhaseInfrared
import Mathlib.Order.Filter.Curry

/-! The thermal test uses the same mesh-then-volume order as the site. -/
namespace YangMillsOrderedHeat
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPhaseInfrared Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev cutoffs : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

variable {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {T : Hierarchy C}

theorem period_tendsto (C : WilsonFamily g) (o : ℕ → ℕ) (ho : StrictMono o) :
    Tendsto (fun z : ℕ × ℕ => ((C.period (o z.1)).val : ℝ)) cutoffs atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (C.periodStrict.comp ho).tendsto_atTop
  apply tendsto_atTop.mpr
  intro m
  exact eventually_curry_iff.mpr ((h.eventually_ge_atTop m).mono (fun _ hh => Eventually.of_forall fun _ => hh))

theorem probe_limit (P : T.Properties order) (a : WilsonProbe C) :
    Tendsto (fun z : ℕ × ℕ => a.finiteReading z.2 (order z.1)) cutoffs (𝓝 (a.limitReading T)) := by
  obtain ⟨suit,row,hr,hl⟩ := P.wilson a.arity a.tokens a.test
  have outer : Tendsto (fun k => (row (order k)).re) atTop (𝓝 (a.limitReading T)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [suit,Metric.tendsto_nhds.mp outer (ε/2) (half_pos hε)] with k hk hnear
  have inner : Tendsto (fun N => a.finiteReading N (order k)) atTop (𝓝 (row (order k)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hr _ hk)
  filter_upwards [Metric.tendsto_nhds.mp inner (ε/2) (half_pos hε)] with N hN
  exact (dist_triangle _ _ _).trans_lt (by linarith)

theorem probe_average (P : T.Properties order) (a : WilsonProbe C)
    (hi : Integrable (fun z : Points a.arity × T.Character =>
      a.test z.1 * T.correlation (some z.2) (T.project ∘ a.tokens) z.1)
      (volume.prod T.phaseMeasure)) :
    Tendsto (fun z : ℕ × ℕ => a.finiteReading z.2 (order z.1)) cutoffs
      (𝓝 (∫ j, a.phaseReading T j ∂T.phaseMeasure)) := by
  rw [a.mixture T P.reconstruction hi]
  exact probe_limit P a

end
end YangMillsOrderedHeat
