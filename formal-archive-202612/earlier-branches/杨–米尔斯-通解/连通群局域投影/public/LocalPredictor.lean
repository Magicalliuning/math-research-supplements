import Mathlib

/-! Auxiliary inequalities for local Wilson prediction. The gauge theory,
cone filling, Maxwell comparison and passage to limits are paper proofs. -/
namespace LocalPredictor

/-- The two different small probabilities used on the cheap-boundary
and expensive-annuli events control opposite sides of the pairing. -/
theorem twoTails {a b s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a^2 ≤ s^2) (hb : b^2 ≤ t^2) : |a+b| ≤ s+t := by
  have ha' : |a| ≤ s := by nlinarith [sq_abs a]
  have hb' : |b| ≤ t := by nlinarith [sq_abs b]
  exact (abs_add_le _ _).trans (add_le_add ha' hb')

/-- Squared contraction on all chaos levels k ≥ 2. -/
theorem highOrder (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (u v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (h : ∀ k, u k ≤ q^(k+2) * v k) (n : ℕ) :
    ∑ k ∈ Finset.range n, u k ≤ q^2 * ∑ k ∈ Finset.range n, v k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (h k).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq hu (by omega)) (hv k)

/-- Error after comparison to a reference channel and back. -/
theorem compare (a b u v q e : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (he : 0 ≤ e) (ha : a ≤ u+e) (hb : v ≤ b+e) (h : u ≤ q*v) :
    a ≤ q*b + 2*e := by
  nlinarith only [ha, h, mul_le_mul_of_nonneg_left hb hq,
    mul_le_mul_of_nonneg_right hu he]

/-- Log convexity at s between h and 2s forces a lower bound on the
cost of concatenating two local comparisons at separation s. -/
theorem restart (h s a b c L : ℝ) (hp : 0 ≤ h) (ht : h < s)
    (low : -L ≤ b) (unit : a ≤ 0)
    (convex : (2*s-h)*b ≤ s*a + (s-h)*c) :
    -a - h*L/(s-h) ≤ c-2*b := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < s-h)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp unit, mul_le_mul_of_nonneg_left low hp]

/-- Delocalization by averaging translates of a wall test. -/
theorem translateBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (u : Fin n → E) (v : E) (hv : ‖v‖ ≤ 1)
    (a b e : ℝ)
    (near : ∀ i, a - b ≤ inner ℝ v (u i))
    (meet : ∀ i j, inner ℝ (u i) (u j) ≤ (if i = j then 1 else 0) + e) :
    (n:ℝ)*(a-b) ≤ Real.sqrt ((n:ℝ) + (n:ℝ)^2 * e) := by
  have hsq : ‖∑ i, u i‖^2 ≤ (n:ℝ) + (n:ℝ)^2 * e := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => meet i j))
    apply h.trans
    simp [Finset.sum_add_distrib]
    nlinarith
  calc
    _ = ∑ _ : Fin n, (a-b) := by simp [mul_sub]
    _ ≤ ∑ i, inner ℝ v (u i) := Finset.sum_le_sum (fun i _ => near i)
    _ = inner ℝ v (∑ i, u i) := (inner_sum _ _ _).symm
    _ ≤ ‖v‖ * ‖∑ i, u i‖ := real_inner_le_norm _ _
    _ ≤ ‖∑ i, u i‖ := mul_le_of_le_one_left (norm_nonneg _) hv
    _ ≤ _ := Real.le_sqrt_of_sq_le hsq

end LocalPredictor
#print axioms LocalPredictor.twoTails
#print axioms LocalPredictor.highOrder
#print axioms LocalPredictor.compare
#print axioms LocalPredictor.restart
#print axioms LocalPredictor.translateBound
