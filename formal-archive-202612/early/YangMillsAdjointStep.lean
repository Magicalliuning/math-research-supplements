import Mathlib.Tactic

/-! When the six *oriented* staples of the actual Wilson exterior are
near the realized link, their relative lift is reconstructible from SO(3). -/
namespace YangMillsAdjointStep
open scoped BigOperators RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem staples_close (u v w : E) {r : ℝ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hw : ‖w‖=1) (h1 : 1-r ≤ inner ℝ u v) (h2 : 1-r ≤ inner ℝ u w)
    (hr : r < 1/4) : 0 < inner ℝ v w := by
  have vbound : ‖v-u‖^2 ≤ 2*r := by
    rw [norm_sub_sq_real,hu,hv,real_inner_comm u v]; linarith
  have wbound : ‖u-w‖^2 ≤ 2*r := by
    rw [norm_sub_sq_real,hu,hw]; linarith
  have dist : ‖v-w‖ ≤ ‖v-u‖ + ‖u-w‖ := norm_sub_le_norm_sub_add_norm_sub v u w
  have sqdist := sq_le_sq' (by linarith [norm_nonneg (v-w),norm_nonneg (v-u),norm_nonneg (u-w)] :
    -(‖v-u‖ + ‖u-w‖) ≤ ‖v-w‖) dist
  rw [norm_sub_sq_real v w,hv,hw] at sqdist
  nlinarith [sq_nonneg (‖v-u‖-‖u-w‖)]

theorem six_staple_length (u : E) (v : Fin 6 → E) {r : ℝ} (hu : ‖u‖=1)
    (hv : ∀ i, ‖v i‖=1) (hf : ∀ i, 1-r ≤ inner ℝ u (v i)) :
    6*(1-r) ≤ ‖∑ i, v i‖ ∧ ‖∑ i, v i‖ ≤ 6 := by
  constructor
  · calc
      _ = ∑ _i : Fin 6, (1-r) := by simp; ring
      _ ≤ ∑ i, inner ℝ u (v i) := Finset.sum_le_sum fun i _ => hf i
      _ = inner ℝ u (∑ i, v i) := (inner_sum _ _ _).symm
      _ ≤ ‖u‖ * ‖∑ i, v i‖ := real_inner_le_norm _ _
      _ = _ := by rw [hu,one_mul]
  · exact (norm_sum_le _ _).trans_eq (by simp [hv])

/-- A local estimator agrees with the true component kernel except at rare
orientations. Its discrepancy in averaged TV costs only the true marginal. -/
theorem mixture_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bad : Finset ι) (p a : ι → ℝ) (b : ℝ) (hp : ∀ i, 0 ≤ p i)
    (good : ∀ i ∉ bad, a i=b) (cap : ∀ i ∈ bad, |a i-b| ≤ 1) :
    |∑ i, p i * (a i-b)| ≤ ∑ i ∈ bad, p i := by
  have eqn : (∑ i, p i * (a i-b)) = ∑ i ∈ bad, p i * (a i-b) := by
    symm; apply Finset.sum_subset (Finset.subset_univ bad)
    intro i _ hi; rw [good i hi]; ring
  rw [eqn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i hi => by
    rw [abs_mul,abs_of_nonneg (hp i)]
    simpa using mul_le_mul_of_nonneg_left (cap i hi) (hp i)
end YangMillsAdjointStep
