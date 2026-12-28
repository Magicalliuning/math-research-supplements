import YangMillsLightfrontWindow
import Mathlib.Topology.Algebra.Module.Cardinality

namespace YangMillsNullSlices
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsAxialLorentz YangMillsMomentumCovariance YangMillsLightfrontWindow
open MeasureTheory Set Function
noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

private def c (r : ℝ) := (Real.exp r + (Real.exp r)⁻¹)/2
private def b (r : ℝ) := (Real.exp r - (Real.exp r)⁻¹)/2
private theorem hyp (r : ℝ) : (c r)^2-(-(b r))^2=1 := by
  unfold c b; field_simp; ring
private theorem orients (r : ℝ) : |-(b r)| ≤ c r := by
  rw [abs_neg]; apply abs_le.mpr
  unfold c b
  constructor <;> linarith [Real.exp_pos r,inv_pos.mpr (Real.exp_pos r)]
private def boost (r : ℝ) := lorentz (s := 1) (Or.inl rfl) (hyp r) (orients r)

private theorem continuous_action {C B : ℝ → ℝ} (hC : Continuous C) (hB : Continuous B) :
    Continuous fun r => action 1 (C r) (B r) := by
  have hmat : Continuous fun r => mat 1 (C r) (B r) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
  exact (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hmat

private theorem boost_cont : Continuous boost := by
  have hc : Continuous c := by unfold c; rw [show (fun r : ℝ => (Real.exp r+(Real.exp r)⁻¹)/2) = (fun r => (Real.exp r+Real.exp (-r))/2) by ext; rw [Real.exp_neg]]; fun_prop
  have hb : Continuous b := by unfold b; rw [show (fun r : ℝ => (Real.exp r-(Real.exp r)⁻¹)/2) = (fun r => (Real.exp r-Real.exp (-r))/2) by ext; rw [Real.exp_neg]]; fun_prop
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  exact ⟨continuous_action hc hb.neg,continuous_action hc (continuous_const.mul hb.neg)⟩

private theorem null_level (T : WightmanTheory H L) (w : T.W0)
    (ell : Spacetime → ℝ) (hell : Continuous ell) (scale : ℝ → ℝ)
    (hscale : Function.Injective scale) (hzero : scale 0 = 1)
    (move : ∀ r p, ell ((boost r).val.inv.adjoint p) = scale r*ell p) {k : ℝ} (hk : k ≠ 0) :
    T.energyMomentum.projection {p | ell p = k} = 0 := by
  let E := T.energyMomentum
  let S := {p | ell p=k}
  have hs : MeasurableSet S := (isClosed_eq hell continuous_const).measurableSet
  apply (zero_iff_null _ hs).mpr
  intro v
  let g (r : ℝ) := T.poincare.coordinates.symm (boost r,0)
  let U (r : ℝ) := T.poincare.onStates (g r) v
  have hu : Continuous U := (T.poincare.stronglyContinuous v).comp
    (T.poincare.coordinates.symm.continuous.comp (boost_cont.prodMk continuous_const))
  let A (r : ℝ) := {p | scale r*ell p=k}
  have ht (r) : MeasurableSet (A r) := (isClosed_eq (continuous_const.mul hell) continuous_const).measurableSet
  have disj : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    change scale i*ell p=k at hi
    change scale j*ell p=k at hj
    have hn : ell p ≠ 0 := fun hz => hk (by simpa [hz] using hi.symm)
    exact hij (hscale (mul_right_cancel₀ hn (hi.trans hj.symm)))
  have count := Measure.countable_meas_pos_of_disjoint_iUnion (μ := E.diagonal v) ht disj
  let f (r : ℝ) := (inner ℂ (U r) (E.projection S (U r))).re
  have hf : Continuous f := Complex.continuous_re.comp (hu.inner ((E.projection S).continuous.comp hu))
  have readout (r : ℝ) : f r = (E.diagonal v).real (A r) := by
    have h := congrArg Complex.re (E.diagonalIdentity hs (U r))
    change _ = f r at h
    rw [← h]
    change (T.energyMomentum.diagonal (T.poincare.onStates (g r) v) S).toReal = _
    rw [diagonal_map T w,Measure.map_apply (ContinuousLinearMap.measurable _) hs]
    have hg := T.poincare.coordinates.apply_symm_apply (boost r,0)
    change T.poincare.coordinates (g r) = (boost r,0) at hg
    rw [hg]
    have he : (boost r).val.inv.adjoint ⁻¹' S = A r := Set.ext fun p => by
      change (ell ((boost r).val.inv.adjoint p) = k) ↔ _
      rw [move]; rfl
    rw [he]; rfl
  have all : f = fun _ => 0 := by
    apply Continuous.ext_on (count.dense_compl ℝ) hf continuous_const
    intro r hr
    rw [readout]
    have hz : E.diagonal v (A r) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hr)
    simp [Measure.real,hz]
  have eq := (readout 0).symm.trans (congrFun all 0)
  have ha : A 0=S := by ext p; change (scale 0*ell p=k) ↔ _; rw [hzero,one_mul]; rfl
  rw [ha] at eq
  exact ((ENNReal.toReal_eq_zero_iff _).mp eq).resolve_right (measure_ne_top _ _)

theorem plus_level_zero (T : WightmanTheory H L) (w : T.W0) {k : ℝ} (hk : k ≠ 0) :
    T.energyMomentum.projection {p | plus p = k} = 0 := by
  apply null_level T w plus ((PiLp.continuous_apply 2 _ timeAxis).add (PiLp.continuous_apply 2 _ 0))
    Real.exp Real.exp_injective Real.exp_zero _ hk
  intro r p
  rw [boost,dual_action]
  change plus (stretch 1 (Real.exp r) p) = _
  simpa only [one_mul,plus] using stretch_plus 1 (Real.exp r) p

theorem minus_level_zero (T : WightmanTheory H L) (w : T.W0) {k : ℝ} (hk : k ≠ 0) :
    T.energyMomentum.projection {p | minus p = k} = 0 := by
  apply null_level T w minus ((PiLp.continuous_apply 2 _ timeAxis).sub (PiLp.continuous_apply 2 _ 0))
    (fun r => Real.exp (-r)) (Real.exp_injective.comp neg_injective) (by simp) _ hk
  intro r p
  rw [boost,dual_action,Real.exp_neg]
  change minus (stretch 1 (Real.exp r) p) = _
  simpa only [one_mul,minus,div_eq_mul_inv,mul_comm] using stretch_minus 1 (Real.exp r) p
end
end YangMillsNullSlices
