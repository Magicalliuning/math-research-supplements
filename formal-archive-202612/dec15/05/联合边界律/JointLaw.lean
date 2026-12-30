import Mathlib

/-! Local algebra for the boundary-law note. No graph realisability assumptions
are discharged by these lemmas. -/
namespace BoundaryLaw

/-- On a single wiring, X gains J and J excludes the wired pair event. -/
theorem wire (h u p l j : ℝ) :
    (u - h*l + j) - (1-h*p)*u = j-h*(l-u*p) := by ring

/-- The two-copy test. -/
theorem copy_bound (j t N : ℝ) (hj : 0 ≤ j) (hn : N ≤ 1)
    (good : 0 ≤ N*j^2-t^2) : |t| ≤ j := by
  have hs : t^2 ≤ j^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg j)]
  rw [abs_le]; constructor <;> nlinarith

/-- Accumulated first-hit budget for a chain of quotients. -/
theorem telescope (n : ℕ) (s m b : ℕ → ℝ)
    (pos : ∀ i, 0 < s i)
    (step : ∀ i, i < n → |s (i+1) * (m (i+1)-m i)| ≤ b i) :
    |s n * (m n - m 0)| ≤ ∑ i ∈ Finset.range n, s n / s (i+1) * b i := by
  rw [← Finset.sum_range_sub m n, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have h₁ : 0 ≤ s n / s (i+1) := div_nonneg (pos n).le (pos _).le
  have he : s n * (m (i+1)-m i) =
      s n / s (i+1) * (s (i+1) * (m (i+1)-m i)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (pos _).ne']
  rw [he, abs_mul, abs_of_nonneg h₁]
  exact mul_le_mul_of_nonneg_left (step i (Finset.mem_range.mp hi)) h₁

theorem budget (n : ℕ) (s b : ℕ → ℝ)
    (pos : ∀ i, 0 < s i) (dec : Antitone s) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ Finset.range n, s n / s (i+1) * b i) ≤ ∑ i ∈ Finset.range n, b i := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_of_le_one_left (hb i)
    ((div_le_one (pos _)).mpr (dec (Nat.succ_le_of_lt (Finset.mem_range.mp hi))))

/-- If the initial ratio exceeds one, repetition amplifies it. -/
theorem amplify (r : ℝ) (a g : ℕ → ℝ) (hr : 1 < r) (h₀ : a 0 = 1)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 1)
    (ha : ∀ i, a (i+1) = a i * r / g i) (n : ℕ) : r^n ≤ a n := by
  induction n with
  | zero => simp [h₀]
  | succ i ih =>
    rw [pow_succ, ha, le_div_iff₀ (hg i).1]
    have hp : 0 < r := by linarith
    exact (mul_le_of_le_one_right (by positivity) (hg i).2).trans
      (mul_le_mul_of_nonneg_right ih hp.le)

/-- Formal self-gluing: the two gains are disjoint. -/
theorem self_glue (μ g : ℝ) (hg : 0 < g) :
    μ^2+2*μ*g-(μ+g)^2 < 0 := by nlinarith [sq_pos_of_pos hg]

/-- Formal one-layer output: gain forces the internal observed pair. -/
theorem one_layer (μ g y t : ℝ) (hg : 0 < g) (hy : y < 1) (ht : 0 < t) :
    0 < t*(μ*y+g)-(μ+g)*(t*y) := by
  rw [show t*(μ*y+g)-(μ+g)*(t*y) = t*g*(1-y) by ring]
  exact mul_pos (mul_pos ht hg) (sub_pos.mpr hy)

/-- Three-way wiring measured in the four nontrivial coordinates. -/
theorem three (h ui uj uk ut : ℝ) :
    h*((ui+ut)+(uj+ut)+(uk+ut)) - h*(ui+uj+uk+(2-h)*ut)
       = h*(1+h)*ut := by ring

#print axioms wire
#print axioms copy_bound
#print axioms telescope
#print axioms budget
#print axioms amplify
#print axioms self_glue
#print axioms one_layer
#print axioms three
end BoundaryLaw
