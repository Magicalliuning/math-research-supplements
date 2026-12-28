import Mathlib

namespace E86Variance

theorem positive_mean (a b : ℝ) :
    max a 0 ≤ (max (a+b) 0 + max (a-b) 0) / 2 := by
  have h := le_max_left (a+b) (0:ℝ)
  have k := le_max_left (a-b) (0:ℝ)
  have l := le_max_right (a+b) (0:ℝ)
  have m := le_max_right (a-b) (0:ℝ)
  apply max_le <;> linarith

theorem positive_gap (a b : ℝ) :
    |(max (a+b) 0 - max (a-b) 0) / 2| ≤ |b| := by
  rw [abs_le]
  have h := le_abs_self b
  have k := neg_le_abs b
  rcases le_total (a+b) 0 with h₁ | h₁ <;>
    rcases le_total (a-b) 0 with h₂ | h₂ <;>
    (first | rw [max_eq_right h₁] | rw [max_eq_left h₁]) <;>
    (first | rw [max_eq_right h₂] | rw [max_eq_left h₂]) <;>
    constructor <;> linarith

theorem parity_pair (a b u v d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ u) (hv : b ≤ v) :
    a*b - (d^2+e^2)/2 ≤ ((u+d)*(v+e)+(u-d)*(v-e))/2 := by
  nlinarith [mul_le_mul hu hv hb (ha.trans hu), sq_nonneg (d+e)]

theorem resample_cut (m t : ℝ) (hm : 1 < m) (ht : 2 ≤ m*t^2) :
    t^2/2 ≤ (m*t^2-1)/(m-1) := by
  rw [le_div_iff₀ (by linarith : 0 < m-1)]
  nlinarith [sq_nonneg t]

theorem reverse_jump (a b : ℝ) (ha : 1 ≤ a) (hb : b ≤ -1) :
    4 ≤ (a-b)^2 := by
  nlinarith [sq_nonneg (a-b-2)]

theorem transverse (a b : ℝ) : a+a-2*b = 2*(a-b) := by ring

theorem marginal_block (r l c b : ℝ) (hr : 0 < r) (hl : 0 ≤ l)
    (hc : 0 ≤ c) (hb : 0 ≤ c + r*b) (hs : 2*l ≤ r) :
    c/2 ≤ c + l*b := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_nonneg hl hb, mul_nonneg (sub_nonneg.mpr hs) hc]

theorem weight_loss (m t w : ℝ) (hm : (m-2)*t^2 ≤ 2) (hw : w=t^4/8) :
    2*(m-2)*w ≤ t^2/2 := by
  rw [hw]
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

theorem middle (mass weighted tail C t : ℝ)
    (hc : t^2/2 ≤ C) (hj : 8*C ≤ 4*(weighted+tail))
    (hw : weighted ≤ mass) (ht : tail ≤ t^2/2) : t^2/2 ≤ mass := by
  linarith

theorem no_replacement (N n w : ℝ) (hw : w ≤ 1/8) (hn : 1 ≤ n) (h : n ≤ w*N/4) :
    w*N/2 ≤ w*(N-2)-(n-1) := by linarith

theorem many_rows (N n w k : ℝ) (hw : w ≤ 1/8) (hn : 1 ≤ n)
    (h : n ≤ w*N/4) (hk : k ≤ (1-w)*(N-2)) : 2*n ≤ N-k := by linarith

theorem normalized (n : ℕ) (w t : ℝ) :
    (2:ℝ)^n/2 * (t^2/4*(w/2)^n) = t^2/8*w^n := by
  rw [div_pow]
  field_simp
  ring

theorem trace_factor (N k : ℝ) (hk : 1 ≤ k) (hr : k < N) :
    1 ≤ (N-1)/(N-k) := by
  rw [le_div_iff₀ (by linarith : 0 < N-k)]
  linarith

end E86Variance

#print axioms E86Variance.positive_mean
#print axioms E86Variance.positive_gap
#print axioms E86Variance.parity_pair
#print axioms E86Variance.resample_cut
#print axioms E86Variance.reverse_jump
#print axioms E86Variance.transverse
#print axioms E86Variance.marginal_block
#print axioms E86Variance.weight_loss
#print axioms E86Variance.middle
#print axioms E86Variance.no_replacement
#print axioms E86Variance.many_rows
#print axioms E86Variance.normalized
#print axioms E86Variance.trace_factor
