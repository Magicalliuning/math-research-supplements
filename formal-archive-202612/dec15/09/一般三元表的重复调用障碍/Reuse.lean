import Mathlib.Tactic

namespace Erdos564Reuse

/-- Two heavy children connected in the tested colour already exceed
    the parent's capacity. -/
theorem heavy (a b t : ℕ) (ha : t < 2*a) (hb : t < 2*b)
    (merge : a+b ≤ t) : False := by omega

/-- Number of times a path can use a child with at most half the capacity. -/
theorem halves (a : ℕ → ℕ) (small : ℕ → ℕ) (r : ℕ)
    (step : ∀ i < r, 2^(small i) * a (i+1) ≤ a i)
    (last : 1 ≤ a r) :
    2^(∑ i ∈ Finset.range r, small i) ≤ a 0 := by
  have h : 2^(∑ i ∈ Finset.range r, small i) * a r ≤ a 0 := by
    clear last
    induction r with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_add, mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (step j (by omega)))
        (ih (fun i hi => step i (by omega)))
  exact le_trans (Nat.le_mul_of_pos_right _ last) h

/-- Restricting to at least half of a set costs at most a factor two
    in the pointwise error rate. -/
theorem trim (W U E a p : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (big : W ≤ 2*U) (errors : E ≤ (a+4*p)*W) :
    E ≤ (2*a+8*p)*U := by
  nlinarith [mul_le_mul_of_nonneg_left big (show 0 ≤ a+4*p by positivity)]

/-- A specified differing coordinate forces a re-labelled or exceptional edge. -/
theorem forced {I : Type*} (base : Bool) (tag : I → Bool)
    (A : Set I) (goal : I → Bool) (hit : ∀ x ∈ A, tag x = goal x)
    (disagrees : ∃ x ∈ A, goal x ≠ base) :
    ¬ (∀ x, tag x = base) := by
  obtain ⟨x,hx,h⟩ := disagrees
  exact fun h' => h ((hit x hx).symm.trans (h' x))

/-- Accounting for a single unused row after repeated restrictions. -/
theorem fiber_bits (L row loss slack n b m target : ℝ)
    (capacity : n*(b+m+2) ≤ target-slack)
    (room : row+loss+1 ≤ slack) :
    L-target ≤ L-row-loss-1-n*(b+m+2) := by linarith

#print axioms heavy
#print axioms halves
#print axioms trim
#print axioms forced
#print axioms fiber_bits
end Erdos564Reuse
