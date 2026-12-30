import YangMillsCutEndpoint
import YangMillsHaarProbe
import YangMillsPlaquette
namespace YangMillsCut
open YangMillsResponse
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
def susceptibility (C : WilsonFamily g) (β : ℝ) (m : Mask l) (p : Face l) : ℂ :=
  ∫ t in (0:ℝ)..β, cov (tilt C β m t) (observable p) (fun U => (seam m U:ℂ))

/-- The signed covariance with the total seam action, integrated over the entire
physical coupling interval, is fixed exactly for EACH crossed face. -/
theorem face_sum_rule (C : WilsonFamily g) (β : ℝ) {m : Mask l} {p : Face l} (hp : p ∈ seams m) :
    susceptibility C β m p = ↑((∫ u, penalty u ∂C.haar) - ∫ U, cost U p ∂wilsonLaw g l β C.haar) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let J (U : Configuration g l) : ℂ := seam m U
  have cJ : Continuous J := Complex.continuous_ofReal.comp (seam_cont m)
  have cp : Continuous (observable (g := g) p) := Complex.continuous_ofReal.comp (cost_cont p)
  have hc {H : Configuration g l → ℂ} (ch : Continuous H) : Continuous (fun t => tilt C β m t H) :=
    continuous_iff_continuousAt.mpr fun t => (avg_deriv (prior C l) (bulk_cont β m) (seam_cont m) ch t).continuousAt
  have cs : Continuous (fun t => cov (tilt C β m t) (observable p) J) :=
    (hc (cp.mul cJ)).sub ((hc cp).mul (hc cJ))
  have hd (t : ℝ) : HasDerivAt (fun t => tilt C β m t (observable p))
      (-cov (tilt C β m t) (observable p) J) t :=
    avg_deriv (prior C l) (bulk_cont β m) (seam_cont m) cp t
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (cs.neg.intervalIntegrable 0 β)
  rw [intervalIntegral.integral_neg,physical_endpoint,cut_face_mean C β hp] at hh
  change -(susceptibility C β m p) = ∫ U, (cost U p:ℂ) ∂wilsonLaw g l β C.haar - _ at hh
  rw [integral_complex_ofReal] at hh
  rw [Complex.ofReal_sub]
  linear_combination -hh

theorem uniform_susceptibility (C : WilsonFamily g) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ β, B ≤ β → ∀ (l : ℕ+) (m : Mask l) (p : Face l), p ∈ seams m →
      ‖susceptibility C β m p - ↑(∫ u, penalty u ∂C.haar)‖ < ε := by
  obtain ⟨B,hB⟩ := uniform_face_mean C hε
  refine ⟨B, ?_⟩
  intro β hβ l m p hp
  have hn : 0 ≤ ∫ U, cost U p ∂wilsonLaw g l β C.haar := integral_nonneg fun U => (unitary_trace_cost_bounds _).1
  rw [face_sum_rule C β hp,Complex.ofReal_sub,sub_right_comm,sub_self,zero_sub,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact hB β hβ l p

theorem haar_cost_pos (C : WilsonFamily g) (hg : g.IsSimple) : 0 < ∫ u, penalty u ∂C.haar := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have hi := compact_int C.haar (penalty_cont (g := g))
  rw [integral_pos_iff_support_of_nonneg (f := penalty (g := g)) (fun u => (unitary_trace_cost_bounds u).1) hi]
  have hs : Function.support (penalty (g := g)) = ({1}: Set g.image)ᶜ := by
    ext u
    by_cases h : u=1
    · simp [h,penalty_one]
    · simp [Function.mem_support,(penalty_pos u h).ne',h]
  rw [hs,measure_compl (measurableSet_singleton _) (measure_ne_top _ _),haar_one_zero C hg]
  simp

theorem running_susceptibility (C : WilsonFamily g) (W : WilsonRegularity C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (m : Mask (C.period p * C.denominator N)) (q : Face _), q ∈ seams m →
      ‖susceptibility C (C.beta N p) m q - ↑(∫ u, penalty u ∂C.haar)‖ < ε := by
  obtain ⟨B,hB⟩ := uniform_susceptibility C hε
  filter_upwards [YangMillsInfrared.beta_eventually_exceeds W B] with N hN
  exact fun p => hB _ (hN p).le _

end
end YangMillsCut
