import YangMillsLightfrontWindow
import Mathlib.Topology.Algebra.Module.Cardinality

namespace YangMillsVelocityPlane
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

/-- A constant longitudinal velocity strictly between the two light speeds.
The positive minus coordinate removes the vacuum and the two null rays. -/
def plane (k : ℝ) : Set Spacetime := {p | plus p = k*minus p ∧ 0 < minus p}

private theorem measurable_plane (k : ℝ) : MeasurableSet (plane k) := by
  have t : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have x : Continuous (fun p : Spacetime => p 0) := PiLp.continuous_apply 2 _ 0
  exact (isClosed_eq (t.add x) (continuous_const.mul (t.sub x))).measurableSet.inter
    (isOpen_lt continuous_const (t.sub x)).measurableSet

private theorem pull_plane (k r : ℝ) :
    (boost r).val.inv.adjoint ⁻¹' plane k = plane (k/(Real.exp r)^2) := by
  ext p
  rw [boost,dual_action]
  change (plus (stretch 1 (Real.exp r) p) = k*minus (stretch 1 (Real.exp r) p) ∧
    0 < minus (stretch 1 (Real.exp r) p)) ↔ _
  rw [stretch_plus,stretch_minus,one_mul]
  change (Real.exp r*plus p = k*(minus p/Real.exp r) ∧ _) ↔
    (plus p = k/(Real.exp r)^2*minus p ∧ 0 < minus p)
  rw [div_pos_iff_of_pos_right (Real.exp_pos r)]
  apply and_congr_left
  intro _
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith only [h]

/-- For the actual W0 representation, every subluminal plane has
zero joint spectral projection. No assumption of a gap or of a
separable Hilbert space is used. -/
theorem subluminal_plane (T : WightmanTheory H L) (w : T.W0) {k : ℝ} (hk : 0<k) :
    T.energyMomentum.projection (plane k) = 0 := by
  let E := T.energyMomentum
  apply (zero_iff_null _ (measurable_plane k)).mpr
  intro v
  let A := fun r : ℝ => plane (k/(Real.exp r)^2)
  have disj : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    obtain ⟨ei,hm⟩ := hi
    obtain ⟨ej,_⟩ := hj
    have same := mul_right_cancel₀ (ne_of_gt hm) (ei.symm.trans ej)
    have cross := (div_eq_div_iff (by positivity) (by positivity)).mp same
    apply hij
    apply Real.exp_injective
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp
    nlinarith only [mul_left_cancel₀ (ne_of_gt hk) cross]
  have count := Measure.countable_meas_pos_of_disjoint_iUnion (μ := E.diagonal v)
    (fun r => measurable_plane (k/(Real.exp r)^2)) disj
  let g (r : ℝ) := T.poincare.coordinates.symm (boost r,0)
  let U (r : ℝ) := T.poincare.onStates (g r) v
  have hu : Continuous U := (T.poincare.stronglyContinuous v).comp
    (T.poincare.coordinates.symm.continuous.comp (boost_cont.prodMk continuous_const))
  let f (r : ℝ) := (inner ℂ (U r) (E.projection (plane k) (U r))).re
  have hf : Continuous f := Complex.continuous_re.comp
    (hu.inner ((E.projection (plane k)).continuous.comp hu))
  have readout (r : ℝ) : f r = (E.diagonal v).real (A r) := by
    have h := congrArg Complex.re (E.diagonalIdentity (measurable_plane k) (U r))
    change _ = f r at h
    rw [← h]
    change (T.energyMomentum.diagonal (T.poincare.onStates (g r) v) (plane k)).toReal = _
    rw [diagonal_map T w,Measure.map_apply (ContinuousLinearMap.measurable _) (measurable_plane k)]
    have hg : T.poincare.coordinates (g r) = (boost r,0) := T.poincare.coordinates.apply_symm_apply _
    rw [hg]
    change ((E.diagonal v) ((boost r).val.inv.adjoint ⁻¹' plane k)).toReal = _
    rw [pull_plane]; rfl
  have all : f = fun _ => 0 := by
    apply Continuous.ext_on (count.dense_compl ℝ) hf continuous_const
    intro r hr
    rw [readout]
    have hz : E.diagonal v (A r) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hr)
    simp [Measure.real,hz]
  have eq := (readout 0).symm.trans (congrFun all 0)
  have ha : A 0 = plane k := by simp [A]
  rw [ha] at eq
  exact ((ENNReal.toReal_eq_zero_iff _).mp eq).resolve_right (measure_ne_top _ _)

theorem spatial_zero_plane (T : WightmanTheory H L) (w : T.W0) :
    T.energyMomentum.projection {p | 0 < time p ∧ p 0 = 0} = 0 := by
  have h : {p : Spacetime | 0 < time p ∧ p 0 = 0} = plane 1 := by
    ext p
    change (0 < time p ∧ p 0 = 0) ↔ (time p+p 0=1*(time p-p 0) ∧ 0<time p-p 0)
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [h]
  exact subluminal_plane T w zero_lt_one

/-- Removing this actual spectral null plane preserves the low-window
test in the selected representation at each proposed cutoff. -/
theorem band_away_from_plane (T : WightmanTheory H L) (w : T.W0) (m : ℝ) :
    T.energyMomentum.projection (band m) = 0 ↔
    T.energyMomentum.projection ((band m) \ plane 1) = 0 := by
  let E := T.energyMomentum
  have hb := (band_open m).measurableSet
  have hp := measurable_plane 1
  rw [zero_iff_null _ hb,zero_iff_null _ (hb.diff hp)]
  constructor
  · intro h v
    exact measure_mono_null Set.sdiff_subset (h v)
  · intro h v
    have zero := (zero_iff_null E hp).mp (subluminal_plane T w zero_lt_one) v
    have sub : band m ⊆ (band m \ plane 1) ∪ plane 1 := by
      intro p hmem
      by_cases hplane : p ∈ plane 1
      · exact Or.inr hplane
      · exact Or.inl ⟨hmem,hplane⟩
    exact measure_mono_null sub (measure_union_null (h v) zero)

end
end YangMillsVelocityPlane
