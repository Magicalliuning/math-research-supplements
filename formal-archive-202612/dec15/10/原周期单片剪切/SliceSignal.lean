import Mathlib

/-!
Elementary pieces of the one-wall estimate. No measure-theoretic
or Wilson transfer construction is assumed to be formalized here.
-/
namespace SliceSignal
open Finset

theorem defect_split {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : x ≤ 1) (hf : y ≤ 1) :
    0 ≤ a * (1-x) + b * (1-y) := by
  exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr he))
    (mul_nonneg hb (sub_nonneg.mpr hf))

theorem opposite_weight (p q u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : u ≤ 1) (h2 : v ≤ 1)
    (hqp : q ≤ p) :
    p * u * (1-v) + q * (1-v*u) ≤ 2 * p * (1-v) + q * (1-u) := by
  have hA := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp h1)
    (sub_nonneg.mpr h2)
  have hB := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hq h1).trans hqp) (sub_nonneg.mpr h2)
  linarith

theorem tail_pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (x y : E)
    (h : ‖y‖ ≤ ‖x‖) :
    |inner ℝ x (T x) - inner ℝ y (T y)| ≤ 2 * ‖x‖ * ‖x-y‖ := by
  have hh : inner ℝ x (T x) - inner ℝ y (T y) =
      inner ℝ (x-y) (T x) + inner ℝ y (T (x-y)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hh]
  calc
    _ ≤ |inner ℝ (x-y) (T x)| + |inner ℝ y (T (x-y))| := abs_add_le _ _
    _ ≤ ‖x-y‖ * ‖x‖ + ‖x‖ * ‖x-y‖ :=
      add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul h (hc _) (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

theorem two_wall_defect {X : Type*} (s : Finset X) (w r f g : X → ℝ)
    (M : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M) :
    ∑ i ∈ s, w i * r i * (f i * g i) ≤
      M^2 * ∑ i ∈ s, w i * r i := by
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [mul_comm (M^2), sq]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hf i hi) (hg i hi) (abs_nonneg _) ((abs_nonneg _).trans (hf i hi))))
    (mul_nonneg (hw i hi) (hr i hi))

end SliceSignal
#print axioms SliceSignal.defect_split
#print axioms SliceSignal.opposite_weight
#print axioms SliceSignal.tail_pair
#print axioms SliceSignal.two_wall_defect
