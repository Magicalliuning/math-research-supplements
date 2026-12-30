import Mathlib
namespace WilsonSlow

/-- The term at j is the evolution from the last update of the marked coordinate. -/
theorem last_hit {R : Type*} [Ring R] (B A E X : R)
    (inv : (B+A)*E*X = E) (n : ℕ) :
    E = (∑ j ∈ Finset.range n, B^j*A*E*X^(j+1)) + B^n*E*X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h : B^n*E*X^n = B^n*A*E*X^(n+1) + B^(n+1)*E*X^(n+1) := by
      calc
        B^n*E*X^n = B^n*((B+A)*E*X)*X^n := by rw [inv]
        _ = _ := by
          rw [pow_succ B, pow_succ' X]
          noncomm_ring
    exact ih.trans (congrArg (_ + ·) h)

theorem geometric_comparison {a c r : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hc : c ≤ 1+a/4) (hr : 1-a/2 ≤ r) :
    (1-a)*c + a/4 ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-a by linarith)]

/-- A compressed slow vector has small leakage into the true fast complement. -/
theorem angle {a w x d : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 ≤ d)
    (hw : w ≤ a/2) (bound : a*x^2 ≤ w*x^2 + d*(x+d)) :
    x ≤ 4*d/a := by
  rw [le_div_iff₀ ha]
  by_contra! h
  have hx : 0 < x := pos_of_mul_pos_left (by linarith : 0 < x*a) ha.le
  have hxd : d < x := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right h hx,
             mul_le_mul_of_nonneg_right hw (sq_nonneg x),
             mul_le_mul_of_nonneg_left hxd.le hd]

#print axioms last_hit
#print axioms geometric_comparison
#print axioms angle
end WilsonSlow
