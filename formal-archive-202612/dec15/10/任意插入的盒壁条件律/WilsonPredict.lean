import Mathlib

namespace WilsonPredict
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Simultaneous upper and lower comparison for loss under an
    arbitrary convex average of orthogonal projections, at one vector. -/
theorem projection_loss {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → E) (f g : E) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hg : ∑ i, w i • p i = g) (hp : ∀ i, inner ℝ f (p i) = ‖p i‖^2) :
    ‖f‖^2 - inner ℝ f g ≤ ‖f‖^2 - ‖g‖^2 ∧
    ‖f‖^2 - ‖g‖^2 ≤ 2 * (‖f‖^2 - inner ℝ f g) := by
  have test (x : E) : 2 * inner ℝ g x ≤ ‖g‖^2 + ‖x‖^2 := by
    have ht := sq_nonneg ‖g-x‖
    rw [norm_sub_sq_real] at ht
    linarith
  have key (i : ι) : w i * (2 * inner ℝ g (p i)) ≤
      w i * (‖g‖^2 + inner ℝ f (p i)) := by
    rw [hp i]
    exact mul_le_mul_of_nonneg_left (test _) (hw i)
  have add (x : E) : ∑ i, w i * inner ℝ x (p i) = inner ℝ x g := by
    rw [← hg, inner_sum]
    simp only [real_inner_smul_right]
  have h := sum_le_sum (s := univ) fun i _ => key i
  simp only [mul_left_comm (w _) (2 : ℝ), mul_add, sum_add_distrib,
    ← mul_sum, ← sum_mul, add, hw1, one_mul, real_inner_self_eq_norm_sq] at h
  have hh := test f
  rw [real_inner_comm] at hh
  constructor <;> linarith

/-- A lower bound on the retained quadratic form plus a uniform
    upper bound on its loss gives a relative overlap for all vectors. -/
theorem overlap {x y a c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (retained : c*a ≤ y) (lost : x-y ≤ C*a) :
    c/(c+C)*x ≤ y := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < c+C)]
  linarith only [mul_le_mul_of_nonneg_left lost hc.le,
    mul_le_mul_of_nonneg_left retained hC]

/-- Propagation of a lower moment ratio for a positive moment sequence.
    The initial ratio need not be a lower bound on its spectral support. -/
theorem ratio_step {a b c q : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : q*a ≤ b) (hlog : b^2 ≤ a*c) : q*b ≤ c := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right h hb, hlog]

theorem powers (a : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (h0 : 0 < a 0)
    (h : q * a 0 ≤ a 1)
    (hlog : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) (n : ℕ) :
    q^n * a 0 ≤ a n := by
  have aux (k : ℕ) : q^k * a 0 ≤ a k ∧ q * a k ≤ a (k+1) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have hk : 0 < a k := lt_of_lt_of_le (by positivity) ih.1
      have hn : q^(k+1) * a 0 ≤ a (k+1) := by
        rw [pow_succ', mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left ih.1 hq.le) ih.2
      exact ⟨hn, ratio_step hk (le_trans (by positivity) hn) ih.2 (hlog k)⟩
  exact (aux n).1

end WilsonPredict
#print axioms WilsonPredict.projection_loss
#print axioms WilsonPredict.overlap
#print axioms WilsonPredict.ratio_step
#print axioms WilsonPredict.powers
