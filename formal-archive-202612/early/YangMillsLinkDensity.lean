import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-! Normalization of Wilson Boltzmann weights on one link with the exterior fixed.
Here time is not involved. All constants use the Haar probability on that link. -/

namespace YangMillsLinkDensity
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

/-- Visible in the Wilson density after fixing all links except e. -/
def actionOnLink {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (e : Site l × Axis) (u : g.image) : ℝ :=
  wilsonEnergy (Function.update U e u)

theorem continuous_actionOnLink {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (e : Site l × Axis) : Continuous (actionOnLink U e) := by
  have hlink (k : Site l × Axis) : Continuous fun u : g.image => Function.update U e u k := by
    by_cases h : k = e
    · subst k; simp only [Function.update_self]; exact continuous_id
    · simpa [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : g.image => U k))
  unfold actionOnLink wilsonEnergy
  apply continuous_finsetSum
  intro p _
  have hp : Continuous fun u : g.image =>
      plaquette (Function.update U e u) p.1 p.2.1.1 p.2.1.2 := by
    unfold plaquette
    exact (hlink _).mul ((hlink _).mul ((hlink _).inv.mul (hlink _).inv))
  have hm : Continuous fun u : g.image =>
      (plaquette (Function.update U e u) p.1 p.2.1.1 p.2.1.2).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hp)
  apply Continuous.sub continuous_const
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ => hm.matrix_elem i i)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def density (F : X → ℝ) (x : X) : ℝ := Real.exp (F x) / ∫ y, Real.exp (F y) ∂μ


private theorem integrable_exp_of_osc [Nonempty X] {F : X → ℝ} {b : ℝ} (hF : Measurable F)
    (osc : ∀ x y, F x - F y ≤ b) : Integrable (fun x => Real.exp (F x)) μ := by
  have ratio (x y : X) : Real.exp (F x) ≤ Real.exp b * Real.exp (F y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [osc x y])
  let o : X := Classical.choice ‹Nonempty X›
  have hint : Integrable (fun x => Real.exp (F x)) μ := by
    apply (integrable_const (Real.exp b * Real.exp (F o))).mono' (Real.measurable_exp.comp hF).aestronglyMeasurable
    exact Eventually.of_forall (fun x => by simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using ratio x o)
  exact hint

/-- A bound on all log-weight differences transfers to the normalized density,
without paying for the action of any plaquette not incident on this link. -/
theorem density_bounds [Nonempty X] {F : X → ℝ} {b : ℝ} (hF : Measurable F)
    (osc : ∀ x y, F x - F y ≤ b) :
    ∀ x, Real.exp (-b) ≤ density μ F x ∧ density μ F x ≤ Real.exp b := by
  have ratio (x y : X) : Real.exp (F x) ≤ Real.exp b * Real.exp (F y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [osc x y])
  have hint := integrable_exp_of_osc μ hF osc
  have hZ := integral_exp_pos hint
  intro x
  have upper : (∫ y, Real.exp (F y) ∂μ) ≤ Real.exp b * Real.exp (F x) := by
    simpa using integral_mono hint (integrable_const _) (fun y => ratio y x)
  have lower : Real.exp (F x) ≤ Real.exp b * (∫ y, Real.exp (F y) ∂μ) := by
    rw [← integral_const_mul]
    simpa using integral_mono (integrable_const _) (hint.const_mul (Real.exp b)) (fun y => ratio x y)
  unfold density
  constructor
  · apply (le_div_iff₀ hZ).mpr
    rw [Real.exp_neg, inv_mul_eq_div]
    exact (div_le_iff₀ (Real.exp_pos b)).mpr (by simpa only [mul_comm] using upper)
  · exact (div_le_iff₀ hZ).mpr lower

/-- Measure inequality, including all measurable events at once. -/
theorem minorization [Nonempty X] {F : X → ℝ} {b : ℝ} (hF : Measurable F)
    (osc : ∀ x y, F x - F y ≤ b) :
    ENNReal.ofReal (Real.exp (-b)) • μ ≤ μ.withDensity (fun x => ENNReal.ofReal (density μ F x)) := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal ((density_bounds μ hF osc x).1)))

theorem normalized [Nonempty X] {F : X → ℝ} {b : ℝ} (hF : Measurable F)
    (osc : ∀ x y, F x - F y ≤ b) :
    IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (density μ F x))) := by
  have hi := integrable_exp_of_osc μ hF osc
  have hz := integral_exp_pos hi
  have hd : Integrable (density μ F) μ := hi.div_const _
  have hnn : 0 ≤ᵐ[μ] density μ F := Filter.Eventually.of_forall fun x =>
    div_nonneg (Real.exp_pos _).le hz.le
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd hnn]
  unfold density
  rw [integral_div, div_self hz.ne', ENNReal.ofReal_one]

end
end YangMillsLinkDensity
