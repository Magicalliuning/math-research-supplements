import Mathlib
namespace WilsonIslands

/-- Symmetrizing a weighted pair of local projections. -/
theorem pair_identity (u v x : ℝ) :
    (u^2 + v^2)*x = 2*(u*v*x) + (u-v)^2*x := by ring

theorem pair_cost {u v x a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : -2*x ≤ a+b) (hd : (u-v)^2 ≤ d) :
    2*(u*v*x) - d*(a+b)/2 ≤ (u^2+v^2)*x := by
  rw [pair_identity]
  nlinarith only [mul_le_mul_of_nonneg_right hd (add_nonneg ha hb),
    mul_le_mul_of_nonneg_left hx (sq_nonneg (u-v))]

/-- Cauchy across all products at once. -/
theorem mixed_cost {x a b m W l : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hW : 0 ≤ W) (hl : 0 ≤ l) (hx : x^2 ≤ a*b)
    (hu : m*a ≤ W) (hv : m*b ≤ l^2*W) : m*x ≤ l*W := by
  have hs := mul_le_mul_of_nonneg_left hx (sq_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hv (mul_nonneg hm.le ha)
  have hw := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg l) hW)
  by_contra! hn
  have hz := pow_lt_pow_left₀ hn (mul_nonneg hl hW) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [hs,ht,hw,hz]

/-- One marked region in an unordered collection. -/
theorem marked_step {x y z d W l m : ℝ} (hm : 0 < m)
    (hd : 0 ≤ d) (hmix : m*x ≤ l*W)
    (hy : y ≤ W) (hz : z ≤ x + d*y) :
    z ≤ (l/m+d)*W := by
  have h : x ≤ l/m*W := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hy hd]

noncomputable def budget (l d : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((l+(i:ℝ)*d)/((i:ℝ)+1))

theorem marked_induction (u v : ℕ → ℝ) {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (ini : u 1 ≤ l)
    (count : ∀ n : ℕ, ((n:ℝ)+1)*v (n+1) ≤ u (n+1))
    (step : ∀ n : ℕ, u (n+2) ≤ (l/((n:ℝ)+1)+d)*u (n+1))
    (n : ℕ) : u (n+1) ≤ ((n:ℝ)+1)*budget l d (n+1) ∧
             v (n+1) ≤ budget l d (n+1) := by
  have hu : ∀ j : ℕ, u (j+1) ≤ ((j:ℝ)+1)*budget l d (j+1) := by
    intro j
    induction j with
    | zero => simpa [budget] using ini
    | succ j ih =>
      apply (step j).trans
      apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ l/((j:ℝ)+1)+d)).trans
      rw [show budget l d (j+1+1) =
           budget l d (j+1) * ((l+((j+1:ℕ):ℝ)*d)/(((j+1:ℕ):ℝ)+1)) by
           unfold budget; rw [Finset.prod_range_succ], Nat.cast_succ]
      apply le_of_eq
      field_simp
  exact ⟨hu n, le_of_mul_le_mul_left ((count n).trans (hu n)) (by positivity)⟩

theorem product_tail {q r M z : ℝ} {k : ℕ} (hr : 0 < r)
    (h : q*r^k ≤ z^k*M) : q ≤ (z/r)^k*M := by
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr _)]
  exact h

#print axioms pair_identity
#print axioms pair_cost
#print axioms mixed_cost
#print axioms marked_step
#print axioms marked_induction
#print axioms product_tail
end WilsonIslands
