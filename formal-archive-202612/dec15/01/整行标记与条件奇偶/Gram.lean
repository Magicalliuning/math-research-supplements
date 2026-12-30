import Mathlib

namespace E86Gram

open Finset
open scoped RealInnerProductSpace

-- The discarded covariance is a coefficient times a residual norm at most one.
theorem residual_credit (z a r : ℝ) (hz : z=a*r) (hr : r^2 ≤ 1) :
    z^2 ≤ a^2 := by
  rw [hz,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg a)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_tail (x y : E) (hy : ‖y‖ ≤ 1) :
    |⟪x,y⟫| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x y
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg x))

theorem discard_tail (x y x' y' : E) (hy : ‖y‖ ≤ 1) (hx : ‖x'‖ ≤ 1) :
    |⟪x,y⟫ - ⟪x',y'⟫| ≤ ‖x-x'‖ + ‖y-y'‖ := by
  have h := unit_tail (x-x') y hy
  have k := unit_tail (y-y') x' hx
  rw [inner_sub_left] at h
  rw [real_inner_comm, inner_sub_right] at k
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h, abs_le.mp k]

theorem aligned_bound (w p q : E) (D : ℝ) (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D) :
    ‖w‖^2/2-3*D^2 ≤ ⟪w+p,w+q⟫ := by
  have hd := (norm_nonneg p).trans hp
  have hwq := (abs_real_inner_le_norm w q).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg w))
  have hpw := (abs_real_inner_le_norm p w).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg w))
  have hpq := (abs_real_inner_le_norm p q).trans
    (mul_le_mul hp hq (norm_nonneg q) hd)
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith only [(abs_le.mp hwq).1, (abs_le.mp hpw).1,
    (abs_le.mp hpq).1, sq_nonneg (‖w‖-2*D)]

theorem matching_energy (u v : E) (C a : ℝ)
    (h : |C-⟪u,v⟫| ≤ 2*a) : ‖u-v‖^2 ≤ ‖u‖^2 + ‖v‖^2 - 2*C + 4*a := by
  rw [norm_sub_sq_real]
  linarith [(abs_le.mp h).2]

theorem step_variation (A B C D x y a : ℝ)
    (h : x ≤ A+B-2*C+4*a) (g : y ≤ C+D-2*A+4*a) :
    x+y ≤ (B-C)-(A-D)+8*a := by linarith

theorem total_variation (A C x y : ℕ → ℝ) (a : ℝ) (m : ℕ)
    (h : ∀ i < m, x i+y i ≤ (A i-C i)-(A (i+1)-C (i+1))+8*a) :
    ∑ i ∈ range m, (x i+y i) ≤ (A 0-C 0)-(A m-C m)+m*(8*a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g := ih (fun i hi => h i (by omega))
    rw [sum_range_succ,Nat.cast_succ]
    linarith [h m (by omega)]

theorem block_error (k L S a : ℝ) (hk : 0 < k) (hl : 0 ≤ L)
    (h : S ≤ 2+8*(k*L+1)*a) :
    L*S/k ≤ 8*L^2*a+L*(2+8*a)/k := by
  rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ (ne_of_gt hk)]
  nlinarith only [mul_le_mul_of_nonneg_left h hl]

theorem incompatible_square (x y D a s t : ℝ)
    (h : x^2/2-3*D^2 ≤ s) (k : y^2/2-3*D^2 ≤ t)
    (g : |s+t| ≤ 2*a) : x^2+y^2 ≤ 4*a+12*D^2 := by
  linarith [(abs_le.mp g).2]

theorem near_sign (x y D r : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (h : x^2+y^2 ≤ 4*r^2+12*D^2) : x+y+2*D ≤ 3*r+7*D := by
  have h1 : (x+y)^2 ≤ (3*r+5*D)^2 := by
    nlinarith only [h, sq_nonneg (x-y), sq_nonneg D, sq_nonneg r, mul_nonneg hr hd]
  by_contra! hh
  nlinarith only [h1, mul_pos (show 0 < x+y-(3*r+5*D) by linarith)
    (show 0 < x+y+(3*r+5*D) by linarith)]

theorem positive_potential (x y z c s t u : ℝ)
    (hc : c=1 ∨ c= -1) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (hu : u=1 ∨ u= -1) (hz : 0 ≤ z)
    (hp : s*t ≠ c → s*y+t*x ≤ z) (hq : s*u ≠ -c → s*y+u*x ≤ z) :
    s*y+t*x ≤ (x+c*y)*(t-u)/2+2*z := by
  rcases hc with rfl|rfl <;> rcases hs with rfl|rfl <;>
    rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;>
    norm_num at * <;> linarith

theorem tail_price (t h e a : ℝ) (he : 0 < e) (ha : a ≤ 1)
    (g : t-2*e ≤ a-h/e) : h ≤ e*(1-t+2*e) := by
  have p : h/e ≤ 1-t+2*e := by linarith
  rw [mul_comm e]
  exact (div_le_iff₀ he).mp p

theorem both_small (t L s r : ℝ) (hl : 0 < L) (hb : 2 ≤ L*t)
    (h : 2*t ≤ 2/L+(3+7*s*L)*r) :
    t ≤ (3+7*s*L)*r := by
  have hm : 2/L ≤ t := (div_le_iff₀ hl).mpr (by linarith)
  linarith

theorem both_cost (s L t r : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s^2=8) (hr : 0 ≤ r) (hl : L*t ≤ 3)
    (h : t ≤ (3+7*s*L)*r) : t^2 ≤ 64*r := by
  have hc : 3*t + 21*s ≤ 64 := by nlinarith
  have hd : t*(3+7*s*L) ≤ 64 := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left hl hs]
  nlinarith only [mul_le_mul_of_nonneg_left h ht.le, mul_le_mul_of_nonneg_right hd hr]

theorem explicit_gap (t r : ℝ) (h : t^2 ≤ 64*r) : t^4/4096 ≤ r^2 := by
  have hp : 0 ≤ 64*r+t^2 := by nlinarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hp]

end E86Gram

#print axioms E86Gram.residual_credit
#print axioms E86Gram.unit_tail
#print axioms E86Gram.discard_tail
#print axioms E86Gram.aligned_bound
#print axioms E86Gram.matching_energy
#print axioms E86Gram.step_variation
#print axioms E86Gram.total_variation
#print axioms E86Gram.block_error
#print axioms E86Gram.incompatible_square
#print axioms E86Gram.near_sign
#print axioms E86Gram.positive_potential
#print axioms E86Gram.tail_price
#print axioms E86Gram.both_small
#print axioms E86Gram.both_cost
#print axioms E86Gram.explicit_gap
