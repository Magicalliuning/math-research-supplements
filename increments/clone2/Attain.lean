import Critical
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp

/-! Maximum and homogeneous comparison at fixed left operators. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder

variable {H : Type} [Fintype H] [DecidableEq H]

def energy (X : Cell → Op H) : ℝ := ∑ x, mass (X x)

omit [DecidableEq H] in
theorem energy_eq (X : Cell → Op H) : energy X = weight (marg X) := rfl

omit [DecidableEq H] in
theorem mass_nn (X : Op H) : 0 ≤ mass X :=
  Complex.re_le_re (posSemidef_self_mul_conjTranspose X).trace_nonneg

open scoped Matrix.Norms.Frobenius in
theorem mass_frobenius (X : Op H) : mass X = ‖X‖^2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [mass, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Complex.sq_norm, Complex.mul_conj]

omit [DecidableEq H] in
@[fun_prop]
theorem continuous_mass : Continuous (mass : Op H → ℝ) :=
  Complex.continuous_re.comp (continuous_id.mul continuous_id.matrix_conjTranspose).matrix_trace

open scoped Matrix.Norms.Frobenius in
theorem compact_states (H : Type) [Fintype H] [DecidableEq H] :
    IsCompact {X : Cell → Op H | energy X = 1} := by
  have hn := isCompact_pi_infinite (X := fun _ : Cell => Op H)
    (s := fun _ => Metric.closedBall (0 : Op H) 1) (fun _ => isCompact_closedBall _ _)
  refine hn.of_isClosed_subset (isClosed_eq ?_ continuous_const) ?_
  · exact continuous_finsetSum _ fun i _ => continuous_mass.comp (continuous_apply i)
  · intro X h i
    have he : mass (X i) ≤ 1 := by
      change energy X = 1 at h
      rw [← h]
      exact Finset.single_le_sum (f := fun i => mass (X i)) (fun x _ => mass_nn _) (Finset.mem_univ i)
    rw [mass_frobenius] at he
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith

abbrev ListU (H : Type) := Cell → Op H

def allowed (H : Type) [Fintype H] [DecidableEq H] : Set (ListU H) :=
  {U | ∀ i, U i ∈ unitaryGroup H ℂ}

def raw (T : Tests H) (X U V W : ListU H) : ℝ :=
  (∑ x, mass (T.joint x * X x)) + mass (∑ x, X x * U x) / 16 +
  (∑ i, mass (∑ j, T.row i * (X (i,j) * V (i,j)))) / 4 +
  (∑ j, mass (∑ i, T.col j * (X (i,j) * W (i,j)))) / 4

omit [DecidableEq H] in
theorem cont_raw {E : Type} [TopologicalSpace E] (T : Tests H) (X U V W : E → ListU H)
    (hx : Continuous X) (hu : Continuous U) (hv : Continuous V) (hw : Continuous W) :
    Continuous (fun a => raw T (X a) (U a) (V a) (W a)) := by
  have ap {F : E → ListU H} (h : Continuous F) (i : Cell) :
      Continuous (fun x => F x i) := (continuous_apply i).comp h
  unfold raw
  refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finsetSum _ fun i _ =>
      continuous_mass.comp (continuous_const.mul (ap hx i))
  · exact (continuous_mass.comp (continuous_finsetSum _ fun i _ =>
      (ap hx i).mul (ap hu i))).div_const _
  · exact (continuous_finsetSum _ fun i _ => continuous_mass.comp
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((ap hx (i,j)).mul (ap hv (i,j))))).div_const _
  · exact (continuous_finsetSum _ fun j _ => continuous_mass.comp
      (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((ap hx (i,j)).mul (ap hw (i,j))))).div_const _

private theorem max_four {E : Type} [TopologicalSpace E] {A B : Set E}
    (a : IsCompact A) (b : IsCompact B) (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ B)
    (F : E → E → E → E → ℝ)
    (h : Continuous fun z : E × E × E × E => F z.1 z.2.1 z.2.2.1 z.2.2.2) :
    ∃ X U V W, X ∈ A ∧ U ∈ B ∧ V ∈ B ∧ W ∈ B ∧
      ∀ x u v w, x ∈ A → u ∈ B → v ∈ B → w ∈ B → F x u v w ≤ F X U V W := by
  obtain ⟨z, hz, he⟩ := (a.prod (b.prod (b.prod b))).exists_isMaxOn
      ⟨(x,y,y,y),hx,hy,hy,hy⟩ h.continuousOn
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,
    fun x u v w h1 h2 h3 h4 => he (show (x,u,v,w) ∈ A ×ˢ B ×ˢ B ×ˢ B from ⟨h1,h2,h3,h4⟩)⟩

theorem raw_score (T : Tests H) (X : ListU H) (U : Rotations H) :
    score T X U = raw T X U.globalU U.rowU U.colU := rfl

set_option maxHeartbeats 600000 in
theorem max_square (T : Tests H) (X₀ : Cell → Op H) (h₀ : energy X₀ = 1) :
    ∃ (X : Cell → Op H) (U : Rotations H), energy X = 1 ∧
      ∀ (Y : Cell → Op H) (V : Rotations H), energy Y = 1 →
        score T Y V ≤ score T X U := by
  have hc : IsCompact (allowed H) := isCompact_pi_infinite
    (X := fun _ : Cell => Op H) (s := fun _ => (unitaryGroup H ℂ : Set (Op H)))
    (fun _ => unitary_compact H)
  have hi : (fun _ => (1 : Op H)) ∈ allowed H := fun _ => one_mem _
  let f := fun a : ListU H × ListU H × ListU H × ListU H =>
    raw T a.1 a.2.1 a.2.2.1 a.2.2.2
  have hf : Continuous f := cont_raw T _ _ _ _ continuous_fst continuous_snd.fst
    continuous_snd.snd.fst continuous_snd.snd.snd
  obtain ⟨X,u,v,w,hx,hu,hv,hw,he⟩ := max_four (compact_states H) hc X₀ h₀ _ hi (raw T) hf
  refine ⟨X, ⟨u,v,w,hu,hv,hw⟩, hx, fun Y V hy => ?_⟩
  rw [raw_score, raw_score]
  exact he Y V.globalU V.rowU V.colU hy V.gUnit V.rUnit V.cUnit

omit [DecidableEq H] in
theorem scale_mass (r : ℝ) (X : Op H) : mass (r • X) = r^2 * mass X := by
  simp only [mass, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

omit [DecidableEq H] in
theorem scale_energy (r : ℝ) (X : Cell → Op H) :
    energy (fun x => r • X x) = r^2 * energy X := by
  simp only [energy, scale_mass, Finset.mul_sum]

theorem scale_score (T : Tests H) (r : ℝ) (X : Cell → Op H) (U : Rotations H) :
    score T (fun x => r • X x) U = r^2 * score T X U := by
  simp only [score, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, scale_mass,
    ← Finset.mul_sum]
  ring

open scoped Matrix.Norms.Frobenius in
theorem homogeneous (T : Tests H) (t : ℝ) (h : ∀ X : Cell → Op H, ∀ U : Rotations H,
    energy X = 1 → score T X U ≤ t) (X : Cell → Op H) (U : Rotations H) :
    score T X U ≤ t * energy X := by
  by_cases hp : 0 < energy X
  · let r := (Real.sqrt (energy X))⁻¹
    have hr : r^2 * energy X = 1 := by
      unfold r
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    have hb := h (fun i => r • X i) U ((scale_energy r X).trans hr)
    rw [scale_score] at hb
    have hn : 0 < r^2 := by unfold r; positivity
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [mul_left_comm, hr, mul_one]
    exact hb
  · have he (i) : mass (X i) ≤ 0 := le_trans
      (Finset.single_le_sum (f := fun i => mass (X i)) (fun x _ => mass_nn _) (Finset.mem_univ i))
      (le_of_not_gt hp)
    have hz (i) : X i = 0 := by
      have h0 := le_antisymm (he i) (mass_nn (X i))
      rw [mass_frobenius, sq_eq_zero_iff, norm_eq_zero] at h0
      exact h0
    simp [score, energy, hz, mass]

end Clone2
