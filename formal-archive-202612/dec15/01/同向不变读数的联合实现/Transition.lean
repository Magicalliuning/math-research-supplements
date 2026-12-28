import Mathlib

namespace E86Transition

-- q is a conditional cell mass, d+1 directions are constrained.
theorem cell_drop (q : ℝ) (hq : 0 < q) (d : ℕ) :
    (1 / q^(d+1)) * q = 1 / q^d := by
  rw [pow_succ]
  field_simp

theorem collision_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i : ι) (hi : 0 < q i) :
    ∑ j : ι, q j * (if j = i then 1 / q i else 0) = 1 := by
  simp [mul_ite, hi.ne']

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

-- Use inner products directly, without spectral calculus.
theorem normal_pair (P Q : E → E)
    (adj : ∀ x y, ⟪P x, y⟫ = ⟪x, Q y⟫)
    (rev : ∀ x y, ⟪Q x, y⟫ = ⟪x, P y⟫)
    (gram : ∀ x y, ⟪P x, P y⟫ = ⟪Q x, Q y⟫) (y : E) :
    Q (P y) = P (Q y) := by
  have h (x : E) : ⟪x, Q (P y) - P (Q y)⟫ = 0 := by
    rw [inner_sub_right, ← adj, ← rev x (Q y), gram, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _))

theorem power_kernel (P Q : E → E)
    (adj : ∀ x y, ⟪P x, y⟫ = ⟪x, Q y⟫)
    (gram : ∀ x, ⟪P x, P x⟫ = ⟪Q x, Q x⟫)
    (r : ℕ) (x : E) (hx : P^[r+1] x = 0) : P x = 0 := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    apply ih
    rw [Function.iterate_succ_apply'] at hx
    have hn := gram (P^[r+1] x)
    rw [hx, inner_zero_left] at hn
    have hz : Q (P^[r+1] x) = 0 := inner_self_eq_zero.mp hn.symm
    have hz' : ⟪P^[r+1] x, P^[r+1] x⟫ = 0 := by
      conv_lhs => lhs; rw [Function.iterate_succ_apply']
      rw [adj, hz, inner_zero_right]
    exact inner_self_eq_zero.mp hz'
end

theorem paired_loss (a b c d x y : ℝ) (h : min (a+d) (b+c) ≤ 1) :
    a+b+c+d ≤ 2 + |a-x| + |b-x| + |c-y| + |d-y| := by
  rcases min_le_iff.mp h with h|h
  · linarith [neg_le_abs (a-x), le_abs_self (b-x), le_abs_self (c-y), neg_le_abs (d-y)]
  · linarith [le_abs_self (a-x), neg_le_abs (b-x), neg_le_abs (c-y), le_abs_self (d-y)]

theorem covariance_cancel (t b c : ℝ) :
    c*b - t*(t*b) - t*(t*b) + t^2*b = (c-t^2)*b := by ring

theorem probe_det (x y c : ℝ) (hu : x^2+y^2=1) (hc : c^2=1/2) :
    ((x+y)*c)*((x+y)*c) - ((y-x)*c)*((x-y)*c) = 1 := by
  calc
    _ = 2*c^2*(x^2+y^2) := by ring
    _ = 1 := by rw [hu, hc]; norm_num

theorem rotation_scale (u v c s t : ℝ) (h : c^2 + s^2 = 1) :
    (t*(c*u-s*v))^2 + (t*(s*u+c*v))^2 = t^2*(u^2+v^2) := by
  calc
    _ = t^2 * (u^2+v^2) * (c^2+s^2) := by ring
    _ = _ := by rw [h, mul_one]

theorem fork_separation (t : ℝ) (ht : 0 < t) (hu : t < 1) (m : ℕ) :
    t^(m+2) < t^m := by
  rw [pow_add]
  exact mul_lt_of_lt_one_right (pow_pos ht _) (by nlinarith)

end E86Transition
#print axioms E86Transition.cell_drop
#print axioms E86Transition.collision_weight
#print axioms E86Transition.normal_pair
#print axioms E86Transition.power_kernel
#print axioms E86Transition.paired_loss
#print axioms E86Transition.covariance_cancel
#print axioms E86Transition.probe_det
#print axioms E86Transition.rotation_scale
#print axioms E86Transition.fork_separation
