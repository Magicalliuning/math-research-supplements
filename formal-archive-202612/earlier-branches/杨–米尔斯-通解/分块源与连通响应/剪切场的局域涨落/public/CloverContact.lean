import Mathlib

/-! Finite Hilbert estimates for a local Wilson residual.
The link distributions, footprints, and covariance identities are inputs. -/

noncomputable section
namespace CloverContact
open Finset
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι]

omit [InnerProductSpace ℝ E] in
theorem row (R : ι → ι → Prop) [DecidableRel R]
    (hr : ∀ i, (univ.filter (R i)).card ≤ 5) (f : ι → E) :
    ∑ i, ∑ j, (if R i j then ‖f i‖ ^ 2 else 0) ≤ 5 * ∑ i, ‖f i‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr i) (sq_nonneg _)

theorem sparse (R : ι → ι → Prop) [DecidableRel R] (rs : ∀ i j, R i j ↔ R j i)
    (hr : ∀ i, (univ.filter (R i)).card ≤ 5)
    (f : ι → E) (ho : ∀ i j, ¬R i j → ⟪f i, f j⟫ = 0) :
    ‖∑ i, f i‖ ^ 2 ≤ 5 * ∑ i, ‖f i‖ ^ 2 := by
  let A (i j : ι) := if R i j then ‖f i‖ ^ 2 else (0 : ℝ)
  have hs (i j : ι) : 2 * ⟪f i, f j⟫ ≤ A i j + A j i := by
    by_cases h : R i j
    · simp only [A, if_pos h, if_pos ((rs i j).mp h)]
      have h0 := sq_nonneg ‖f i - f j‖
      rw [norm_sub_sq_real] at h0
      linarith
    · have h' : ¬ R j i := mt (rs j i).mp h
      simp [A, h, h', ho i j h]
  have hsum := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => hs i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, ← sum_inner,
    real_inner_self_eq_norm_sq] at hsum
  have ht : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  have hb : ∑ i, ∑ j, A i j ≤ 5 * ∑ i, ‖f i‖ ^ 2 := row R hr f
  linarith

theorem gain (y w : E) (v : ℝ) (h : ⟪y,w⟫ = v) (g : ‖w‖^2 ≤ 5*v) :
    ‖y - (1/5:ℝ) • w‖ ^ 2 + v/5 ≤ ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, h, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/5)]
  linarith

theorem obstruction (y w a : E) (v : ℝ) (h : ⟪y,w⟫ = v)
    (g : ‖w‖^2 ≤ 5*v) (ha : ⟪a,w⟫ = 0) :
    v/5 ≤ ‖y-a‖^2 := by
  have he : ⟪y-a,w⟫ = v := by rw [inner_sub_left,h,ha,sub_zero]
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (gain (y-a) w v he g)

theorem rescaled {β t u c : ℝ} (hc : 0 ≤ c) (ht : c ≤ β*t) (hu : c ≤ β*u) :
    c^2/(5 * 256) ≤ (β/16)^2 * (t*u)/5 := by
  have he := mul_le_mul ht hu hc (hc.trans ht)
  nlinarith

open MeasureTheory

theorem score_lower {β v d : ℝ} (hβ : 0 < β) (hd : 1/2 ≤ d)
    (h : d^2 ≤ 6*β*v) : 1/(24*β) ≤ v := by
  rw [div_le_iff₀ (by positivity : 0 < 24 * β)]
  nlinarith

/-- The good-event step for the sum of the two conditional deficits,
scaled by eight times the representation dimension. -/
theorem good_mass {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    (hm : MeasurableSet {x | f x ≤ 1})
    (h : ∫ x, f x ∂μ ≤ 1/2) : 1/2 ≤ μ.real {x | f x ≤ 1} := by
  let S := {x | f x ≤ 1}
  have g : MeasureTheory.Integrable (S.indicator (fun _ => (1:ℝ))) μ :=
    (MeasureTheory.integrable_const 1).indicator hm
  have he : ∀ x, (1:ℝ) ≤ f x + S.indicator (fun _ => (1:ℝ)) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_left (hp x)
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact (lt_of_not_ge hx).le
  have hr := MeasureTheory.integral_mono (MeasureTheory.integrable_const (1:ℝ)) (hf.add g) he
  simp only [Pi.add_apply] at hr
  erw [MeasureTheory.integral_add hf g, MeasureTheory.integral_indicator_one hm] at hr
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hr
  linarith

end CloverContact
#print axioms CloverContact.row
#print axioms CloverContact.sparse
#print axioms CloverContact.gain
#print axioms CloverContact.obstruction
#print axioms CloverContact.rescaled
#print axioms CloverContact.score_lower
#print axioms CloverContact.good_mass
