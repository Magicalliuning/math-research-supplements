import YangMillsCyclePerimeter
import YangMillsPhaseInfrared
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPhaseInfrared MeasureTheory Filter Set
open scoped Topology
noncomputable section
universe u
variable {g : GaugeGroup} {C : WilsonFamily g}
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual finite Wilson path readings, with at least R physical length in singly
sampled links. The external observable may vary with both cutoffs. -/
def BareReading (C : WilsonFamily g) (ρ : g.image →* E →L[ℝ] E) (R : ℝ) (N p : ℕ) (x : ℝ) : Prop :=
  ∃ (l : ℕ+) (s : List (Edge l)) (tails : Edge l → List (Step l))
    (L : Configuration g l → (E →L[ℝ] E) →L[ℝ] ℝ),
    s.Pairwise separated ∧ (∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) ∧
      Continuous L ∧ (∀ U Z, L (put s U Z) = L U) ∧ (∀ U, ‖L U‖ ≤ 1) ∧
      R ≤ s.length*C.mesh N ∧ x = ∫ U, L U (ρ (pathProduct s tails U)) ∂wilsonLaw g l (C.beta N p) C.haar

theorem bare_readings_small (W : WilsonRegularity C) (ρ : g.image →* E →L[ℝ] E)
    (cρ : Continuous ρ) (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖) (nf : NoComponentFixed ρ)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p x, BareReading C ρ R N p x → |x| < ε := by
  let M := (|Real.log ε|+1)/R
  have hM : 0 < M := div_pos (by positivity) hR
  have hl : Real.exp (-M*R) < ε := by
    have he : M*R = |Real.log ε|+1 := div_mul_cancel₀ _ hR.ne'
    calc
      Real.exp (-M*R) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith [neg_abs_le (Real.log ε)])
      _ = _ := Real.exp_log hε
  filter_upwards [running_exterior_path.{u} C W M hM] with N hn
  intro p x hx
  obtain ⟨l,s,t,L,hs,ht,cL,fr,nL,hr,rfl⟩ := hx
  exact (hn p l s hs t ht E ρ cρ nρ nf L cL fr nL).trans_lt
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hM.le))).trans_lt hl)

/-- At a fixed hierarchy, a continuous nonnegative phase observable with such
bare representatives vanishes even at the specified selected character. -/
theorem selected_zero_of_bare_reading {o : ℕ → ℕ} (T : Hierarchy C) (P : T.Properties o)
    (W : WilsonRegularity C) (ρ : g.image →* E →L[ℝ] E) (cρ : Continuous ρ)
    (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖) (nf : NoComponentFixed ρ)
    (a : WilsonProbe C) {R : ℝ} (hR : 0 < R)
    (rep : ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, BareReading C ρ R N (o k) (a.finiteReading N (o k)))
    (hi : Integrable (fun z : Points a.arity × T.Character =>
      a.test z.1 * T.correlation (some z.2) (T.project ∘ a.tokens) z.1) (volume.prod T.phaseMeasure))
    (hc : Continuous (a.phaseReading T)) (nn : ∀ i, 0 ≤ a.phaseReading T i) :
    a.phaseReading T T.selected = 0 := by
  let : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := P.reconstruction.fullSupport
  have upper : a.limitReading T ≤ 0 := by
    by_contra! h
    have hb := bare_readings_small W ρ cρ nρ nf hR (half_pos h)
    have h₁ := a.limit_le P 1 (a.limitReading T/2) (by
      filter_upwards [rep] with k hk
      filter_upwards [hk,hb] with N hN hB
      rw [one_mul]
      exact (le_abs_self _).trans (hB _ _ hN).le)
    linarith
  have hz : (∫ i, a.phaseReading T i ∂T.phaseMeasure) = 0 :=
    le_antisymm ((a.mixture T P.reconstruction hi).le.trans upper) (integral_nonneg nn)
  have ii : Integrable (a.phaseReading T) T.phaseMeasure := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ae := (integral_eq_zero_iff_of_nonneg nn ii).mp hz
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq ae hc continuous_const) T.selected
end
end YangMillsCycle
