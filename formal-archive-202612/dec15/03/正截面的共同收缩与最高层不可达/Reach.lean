import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped RealInnerProductSpace

namespace Reach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def Step (P H : E) : Prop := ‖H‖^2 ≤ ⟪P,H⟫

theorem disk {P H : E} (h : Step P H) : ‖(2:ℝ) • H - P‖ ≤ ‖P‖ := by
  unfold Step at h
  have ha := norm_sub_sq_real ((2:ℝ) • H) P
  rw [norm_smul, Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      real_inner_smul_left, real_inner_comm P H] at ha
  nlinarith [norm_nonneg P, norm_nonneg ((2:ℝ) • H - P)]

theorem support {P H : E} (h : Step P H) (A : E) :
    2*⟪H,A⟫ ≤ ⟪P,A⟫+‖P‖*‖A‖ := by
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm ((2:ℝ) • H - P) A)
  rw [inner_sub_left, real_inner_smul_left] at hb
  linarith [mul_le_mul_of_nonneg_right (disk h) (norm_nonneg A)]

theorem decreasing {P H : E} (h : Step P H) : ‖H‖ ≤ ‖P‖ := by
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm P H)
  unfold Step at h
  nlinarith [norm_nonneg P, norm_nonneg H]

theorem scalar (r x y l : ℝ) (hr : 0 < r) (hy : 0 ≤ r+y)
    (ha : 2*r^2 ≤ r+x) (hb : x+y ≤ l*r) :
    r+y ≤ (1+l/2)^2/2 := by
  have hp : 0 ≤ (2+l)*r := by nlinarith
  have hq : 0 ≤ 2*r+x+y := by nlinarith
  have hs : (2*r+x+y)^2 ≤ ((2+l)*r)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (2+l)*r-(2*r+x+y) by nlinarith)
      (show 0 ≤ (2+l)*r+(2*r+x+y) by linarith)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_right ha hy]

theorem bound {R P H u : E} (hu : ‖u‖ = 1) (hr : ‖R‖ = 1)
    (a : Step R P) (b : Step P H) :
    ‖H‖+⟪H,u⟫ ≤ (1+‖R+u‖/2)^2/2 := by
  by_cases hz : H = 0
  · subst H
    rw [norm_zero, zero_add, inner_zero_left]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have ha := support a H
  rw [hr,one_mul] at ha
  have hy := abs_real_inner_le_norm H u
  rw [hu,mul_one] at hy
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (R+u) H)
  rw [inner_add_left,real_inner_comm H u] at hb
  unfold Step at b
  exact scalar ‖H‖ ⟪R,H⟫ ⟪H,u⟫ ‖R+u‖ (norm_pos_iff.mpr hz)
    (by linarith [(abs_le.mp hy).1]) (by linarith) hb

theorem reach (X : ℕ → E) (n : ℕ) (step : ∀ i, i ≤ n → Step (X i) (X (i+1)))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) : ‖X j‖ ≤ ‖X i‖ := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (decreasing (step j (by omega))) (ih (by omega))

-- The last parent of any sufficiently high point beats each of the first three heights.
theorem record (X : ℕ → E) (u : E) (n : ℕ) (hu : ‖u‖ = 1) (hr : ‖X 0‖ = 1)
    (step : ∀ i, i ≤ n → Step (X i) (X (i+1)))
    (high : (1+‖X 0+u‖/2)^2/4 < ⟪X (n+1),u⟫) :
    2 < n ∧ ∀ i ≤ 2, ⟪X i,u⟫ < ⟪X n,u⟫ := by
  have hh := support (step n le_rfl) u
  rw [hu,mul_one] at hh
  have reflS (T : E) : Step T T := by unfold Step; rw [real_inner_self_eq_norm_sq]
  have hx (i : ℕ) (hi : i ≤ 2) (hin : i ≤ n) : ⟪X i,u⟫ < ⟪X n,u⟫ := by
    have hx' : ‖X i‖+⟪X i,u⟫ ≤ (1+‖X 0+u‖/2)^2/2 := by
      match i with
      | 0 => exact bound hu hr (reflS _) (reflS _)
      | 1 => exact bound hu hr (reflS _) (step 0 (by omega))
      | 2 => exact bound hu hr (step 0 (by omega)) (step 1 (by omega))
      | _+3 => omega
    linarith [reach X n step hin le_rfl]
  have hn : 2 < n := by
    by_contra! h
    exact lt_irrefl _ (hx n h le_rfl)
  exact ⟨hn,fun i hi => hx i hi (by omega)⟩

theorem penalty (X : ℕ → E) (u : E) (n : ℕ) (hu : ‖u‖ = 1) (hr : ‖X 0‖ = 1)
    (step : ∀ i, i ≤ n → Step (X i) (X (i+1)))
    (band : ∀ i j, 0 < i → i ≤ n → 0 < j → j ≤ n →
      0 ≤ ⟪X i,u⟫ → ⟪X j,u⟫ ≤ ⟪X i,u⟫)
    (low : ⟪X 1,u⟫ < 0 → 2 ≤ n → 0 ≤ ⟪X 2,u⟫) :
    ⟪X (n+1),u⟫ ≤ (1+‖X 0+u‖/2)^2/4 := by
  by_contra! high
  obtain ⟨hn,h⟩ := record X u n hu hr step high
  by_cases hh : 0 ≤ ⟪X 1,u⟫
  · exact not_lt_of_ge (band 1 n (by omega) (by omega) (by omega) le_rfl hh) (h 1 (by omega))
  · exact not_lt_of_ge (band 2 n (by omega) (by omega) (by omega) le_rfl
      (low (lt_of_not_ge hh) (by omega))) (h 2 le_rfl)

theorem originCost (x g h : ℝ) :
    12*g^2*x+24*g*h*x^2+12*h^2*x^3 = 12*x*(g+h*x)^2 := by ring

theorem cancel (t : ℝ) :
    6*t^2*(t/3)^2+8*t*(t/3)^3+3*(t/3)^4 = t^4 := by ring

theorem clamp (l r : ℝ) (hr : -2 ≤ r) :
    (1+r/2)^2 + 2*(1+r/2)*((l-1/2)*r) ≤ (max 0 (1+l*r))^2 := by
  rcases le_total 0 (1+l*r) with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ((l-1/2)*r)]
  · rw [max_eq_left h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+r/2 by linarith) h,
      sq_nonneg (1+r/2)]

theorem tangent (l : ℝ) :
    (3 - 3/2 + 9/12 : ℝ) + 2*(l-1/2)*(-3/2 + 9/6) = 9/4 := by ring

theorem slope (k d V U : ℝ) (hd : 0 < d) (hv : U < V)
    (h : d+k*d*(U-V) ≤ 0) : 1/(V-U) ≤ k := by
  apply (div_le_iff₀ (by linarith : 0 < V-U)).mpr
  apply le_of_mul_le_mul_left _ hd
  linarith

#print axioms disk
#print axioms support
#print axioms decreasing
#print axioms scalar
#print axioms bound
#print axioms reach
#print axioms record
#print axioms penalty
#print axioms originCost
#print axioms cancel
#print axioms clamp
#print axioms tangent
#print axioms slope
end Reach
