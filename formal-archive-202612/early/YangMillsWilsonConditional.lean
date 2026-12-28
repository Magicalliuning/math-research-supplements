import YangMillsWilsonLink
import YangMillsLinkDensity

/-! The conditional Gibbs specification obtained by freezing all exterior links
in the Wilson action, then normalizing against the remaining Haar probability. -/

namespace YangMillsWilsonConditional
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsLinkDensity MeasureTheory Filter Set
open scoped Topology

noncomputable section
variable {g : GaugeGroup} {l : ℕ+}


/-- Telescoping single-link replacements gives an explicit estimate for any
finite block, uniformly in all links outside that block. -/
theorem action_oscillation_block (B : Finset (Edge l)) (U V : Configuration g l)
    (agree : ∀ f, f ∉ B → U f = V f) :
    |wilsonEnergy U - wilsonEnergy V| ≤ 12 * (B.card : ℝ) := by
  classical
  induction B using Finset.induction_on generalizing U with
  | empty =>
    have h : U = V := funext (fun f => agree f (by simp))
    simp [h]
  | @insert e B he ih =>
    let M : Configuration g l := Function.update U e (V e)
    have h1 : |wilsonEnergy U - wilsonEnergy M| ≤ 12 := by
      apply action_oscillation U M e
      intro f hf
      simp [M, Function.update_of_ne hf]
    have h2 : |wilsonEnergy M - wilsonEnergy V| ≤ 12 * (B.card : ℝ) := by
      apply ih
      intro f hf
      by_cases h : f = e
      · subst f; simp [M]
      · simpa [M, Function.update_of_ne h] using agree f (by simp [h,hf])
    calc
      _ ≤ |wilsonEnergy U - wilsonEnergy M| + |wilsonEnergy M - wilsonEnergy V| :=
        abs_sub_le _ _ _
      _ ≤ _ := by rw [Finset.card_insert_of_notMem he, Nat.cast_add_one]; linarith

def logWeight (U : Configuration g l) (e : Edge l) (β : ℝ) (u : g.image) : ℝ :=
  -β * actionOnLink U e u

theorem logWeight_oscillation (U : Configuration g l) (e : Edge l) (β : ℝ) (x y : g.image) :
    logWeight U e β x - logWeight U e β y ≤ 12 * |β| := by
  have hos := action_oscillation (Function.update U e x) (Function.update U e y) e
    (fun f h => by simp [Function.update_of_ne h])
  change -β * wilsonEnergy _ - -β * wilsonEnergy _ ≤ _
  calc
    _ = -β * (wilsonEnergy (Function.update U e x) - wilsonEnergy (Function.update U e y)) := by ring
    _ ≤ |-β * (wilsonEnergy (Function.update U e x) - wilsonEnergy (Function.update U e y))| := le_abs_self _
    _ ≤ _ := by rw [abs_mul, abs_neg, mul_comm (12:ℝ)]; exact mul_le_mul_of_nonneg_left hos (abs_nonneg _)

def linkLaw (μ : Measure g.image) (U : Configuration g l) (e : Edge l) (β : ℝ) : Measure g.image :=
  μ.withDensity fun x => ENNReal.ofReal (density μ (logWeight U e β) x)

theorem linkDensity_bounds (μ : Measure g.image) [IsProbabilityMeasure μ]
    (U : Configuration g l) (e : Edge l) (β : ℝ) (u : g.image) :
    Real.exp (-(12 * |β|)) ≤ density μ (logWeight U e β) u ∧
    density μ (logWeight U e β) u ≤ Real.exp (12 * |β|) := by
  exact density_bounds μ (measurable_const.mul (continuous_actionOnLink U e).measurable)
    (logWeight_oscillation U e β) u

theorem linkLaw_minorizes_haar (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :
    ENNReal.ofReal (Real.exp (-(12 * |β|))) • C.haar ≤ linkLaw C.haar U e β := by
  let : IsProbabilityMeasure C.haar := C.probability
  exact minorization C.haar (measurable_const.mul (continuous_actionOnLink U e).measurable)
    (logWeight_oscillation U e β)

theorem linkLaw_normalized (μ : Measure g.image) [IsProbabilityMeasure μ]
    (U : Configuration g l) (e : Edge l) (β : ℝ) :
    IsProbabilityMeasure (linkLaw μ U e β) :=
  normalized μ (measurable_const.mul (continuous_actionOnLink U e).measurable) (logWeight_oscillation U e β)

/-- When the two neighborhoods of plaquettes are disjoint, changing the other
link adds only a constant to the one-link action, independent of its value. -/
theorem distant_action_diff (U V : Configuration g l) (e f : Edge l)
    (hd : Disjoint (neighborhood e) (neighborhood f))
    (agree : ∀ k, k ≠ f → U k = V k) (x y : g.image) :
    actionOnLink U e x - actionOnLink U e y = actionOnLink V e x - actionOnLink V e y := by
  unfold actionOnLink
  have he (W : Configuration g l) : ∀ k, k ≠ e → Function.update W e x k = Function.update W e y k :=
    fun k hk => by simp [Function.update_of_ne hk]
  rw [action_diff _ _ e (he U), action_diff _ _ e (he V)]
  apply Finset.sum_congr rfl
  intro p hp
  have notf : p ∉ neighborhood f := fun h => Finset.disjoint_left.mp hd hp h
  have same (z : g.image) : cost (Function.update U e z) p = cost (Function.update V e z) p := by
    apply cost_eq_off f _ p notf
    intro k hk
    by_cases h : k = e
    · subst k; simp
    · simpa [Function.update_of_ne h] using agree k hk
  rw [same x, same y]

theorem distant_linkLaw (μ : Measure g.image) (U V : Configuration g l) (e f : Edge l)
    (hd : Disjoint (neighborhood e) (neighborhood f))
    (agree : ∀ k, k ≠ f → U k = V k) (β : ℝ) :
    linkLaw μ U e β = linkLaw μ V e β := by
  let b := logWeight U e β 1 - logWeight V e β 1
  have hlog (x : g.image) : logWeight U e β x = b + logWeight V e β x := by
    have h := distant_action_diff U V e f hd agree x 1
    dsimp [b, logWeight]
    linear_combination -β * h
  have hweight (x : g.image) : Real.exp (logWeight U e β x) =
      Real.exp b * Real.exp (logWeight V e β x) := by rw [hlog, Real.exp_add]
  unfold linkLaw density
  simp_rw [hweight]
  rw [integral_const_mul]
  congr 1
  funext x
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero b)]

end
end YangMillsWilsonConditional
