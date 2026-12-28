import YangMillsThermalBridge
import YangMillsThermalCurvature
import YangMillsOrderedHeat
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Ordered finite Wilson tests, including approximations by finite linear
combinations. The unresolved assumptions refer to periodic realizations of
word probes and late-time curvature of the finite neutral correlations. -/
namespace YangMillsWilsonHeat
open MeasureTheory ProbabilityTheory Filter Set YangMillsOrderedHeat YangMillsPhaseInfrared
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Topology
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {T : Hierarchy C}

abbrev Bundle (C : WilsonFamily g) := List (ℝ × WilsonProbe C)
def evaluate (q : Bundle C) (v : WilsonProbe C → ℝ) := (q.map fun x => x.1 * v x.2).sum

theorem bundle_limit (P : T.Properties o) (q : Bundle C) :
    Tendsto (fun z : ℕ × ℕ => evaluate q (fun a => a.finiteReading z.2 (o z.1))) cutoffs
      (𝓝 (evaluate q (fun a => a.limitReading T))) := by
  induction q with
  | nil => exact tendsto_const_nhds
  | cons x q ih =>
    exact ((probe_limit P x.2).const_mul x.1).add ih

theorem limit_of_approximating_probes (P : T.Properties o) (v : ℕ × ℕ → ℝ) (A : ℝ)
    (approximation : ∀ ε : ℝ, 0 < ε → ∃ q : Bundle C,
      dist (evaluate q (fun a => a.limitReading T)) A < ε ∧
        ∀ᶠ z : ℕ × ℕ in cutoffs, dist (v z) (evaluate q (fun a => a.finiteReading z.2 (o z.1))) < ε) :
    Tendsto v cutoffs (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨q,ha,hv⟩ := approximation (ε/3) h
  filter_upwards [hv, Metric.tendsto_nhds.mp (bundle_limit P q) (ε/3) h] with z hz hq
  exact (dist_triangle4 (v z) (evaluate q (fun a => a.finiteReading z.2 (o z.1)))
    (evaluate q (fun a => a.limitReading T)) A).trans_lt (by linarith)

abbrev phaseMeasureOf {I : Type*} [MeasurableSpace I] (K : Kernel I unitInterval) [IsFiniteKernel K] (i : I) :
    FiniteMeasure unitInterval := ⟨K i, inferInstance⟩

/-- A window estimate in terms of finite observable second differences.
All estimates use the original mesh-then-volume cutoff filter. The unselected
limit is allowed to be a full-support mixture of different spectral laws. -/
theorem band_of_wilson_curvature (P : T.Properties o) (ho : StrictMono o) (m : ℝ)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (σ : List (T.labels.carrier × YangMills.TestFunction) → ℕ × ℕ → FiniteMeasure ℝ)
    (b : List (T.labels.carrier × YangMills.TestFunction) → ℕ × ℕ → ℝ) (hb : ∀ w i, 0 ≤ b w i)
    (K : List (T.labels.carrier × YangMills.TestFunction) → Kernel T.Character unitInterval)
    [∀ w, IsFiniteKernel (K w)]
    (hc : ∀ w n, Continuous (fun j => YangMillsHausdorff.moment (phaseMeasureOf (K w) j) n))
    (selected : ∀ w, phaseMeasureOf (K w) T.selected =
      YangMillsDampedWindows.encoded t τ ht.le hτ.le (YangMillsInteriorWindows.wordEnergy T w))
    (probes : ∀ w (n : ℕ) (ε : ℝ), 0 < ε → ∃ q : Bundle C,
      dist (evaluate q (fun a => a.limitReading T))
        (∫ j, YangMillsHausdorff.moment (phaseMeasureOf (K w) j) n ∂T.phaseMeasure) < ε ∧
      ∀ᶠ z : ℕ × ℕ in cutoffs,
        dist (YangMillsPeriodicHeat.reading (σ w z) (b w z) ((C.period (o z.1)).val : ℝ) (t+(n:ℝ)*τ))
          (evaluate q (fun a => a.finiteReading z.2 (o z.1))) < ε)
    (estimate : ∀ w (d : ℝ), 0 < d → d < m → ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 ≤ s ∧
      ∀ᶠ z : ℕ × ℕ in cutoffs, YangMillsThermalCurvature.curvature
        (σ w z) (b w z) ((C.period (o z.1)).val : ℝ) s τ ≤ ε * Real.exp (-s*d)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let : cutoffs.NeBot := by
    refine ⟨fun he => ?_⟩
    have h : ∀ᶠ _ in cutoffs, False := by rw [he]; simp
    obtain ⟨_,hk⟩ := (eventually_curry_iff.mp h).exists
    exact hk.exists.choose_spec
  let : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  let M (w : List (T.labels.carrier × YangMills.TestFunction)) : FiniteMeasure unitInterval :=
    ⟨(K w) ∘ₘ T.phaseMeasure,inferInstance⟩
  have avg (w) (n : ℕ) :
      (∫ j, YangMillsHausdorff.moment (phaseMeasureOf (K w) j) n ∂T.phaseMeasure) =
        YangMillsHausdorff.moment (M w) n := by
    let f (x : unitInterval) := (x:ℝ)^n
    have hi : Integrable f ((K w) ∘ₘ T.phaseMeasure) := (continuous_subtype_val.pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    change (∫ j, (∫ x, f x ∂(K w j)) ∂T.phaseMeasure) = ∫ x, f x ∂((K w) ∘ₘ T.phaseMeasure)
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    exact (ProbabilityTheory.Kernel.integral_comp hi).symm
  refine YangMillsThermalBridge.band_of_averaged_periodic_windows T P.reconstruction m ht hτ σ b
    _ (period_tendsto C o ho) hb (fun w => phaseMeasureOf (K w)) M hc avg ?_ selected ?_
  · intro w n
    rw [← avg]
    exact limit_of_approximating_probes P _ _ (probes w n)
  · intro w a d ha had hd
    exact YangMillsThermalCurvature.window_tendsto_of_curvature (σ w) (b w) _ (period_tendsto C o ho)
      hτ ha (estimate w d (ha.trans_le had) hd)

end
end YangMillsWilsonHeat
