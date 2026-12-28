import Mathlib

namespace E86Blocks

-- Linear interpolation retains a fully priced side.
theorem left_blend (k u v a b c e t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : k + u*b ≤ c + e*u)
    (g : k + u*b + v*a + u*v ≤ c+e*(u+v)) :
    k + u*b + t*v*a + u*(t*v) ≤ c+e*(u+t*v) := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left g ht]

theorem right_blend (k u v a b c e t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : k + v*a ≤ c + e*v)
    (g : k + u*b + v*a + u*v ≤ c+e*(u+v)) :
    k + t*u*b + v*a + t*u*v ≤ c+e*(t*u+v) := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left g ht]

theorem correction (x y v : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
    x*(y+v) ≤ x*(1+v) := mul_le_mul_of_nonneg_left (by linarith) hx

theorem one_rectangle (a b u v z : ℝ) (hu : u=z) (hv : v=z) :
    u*b+v*a+u*v=z*(a+b)+z^2 := by rw [hu,hv]; ring

theorem cost_variation (u v U V a b e r : ℝ) (he : 0 ≤ e)
    (hu : |u-U| ≤ r) (hv : |v-V| ≤ r) (hU : |U| ≤ 1) (hV : |v| ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(u*b+v*a+u*v-e*(u+v))-(U*b+V*a+U*V-e*(U+V))| ≤ (4+2*e)*r := by
  have hr := (abs_nonneg _).trans hu
  have p : |(u-U)*b| ≤ r := by
    rw [abs_mul]; simpa using (mul_le_mul hu hb (abs_nonneg _) hr)
  have q : |(v-V)*a| ≤ r := by
    rw [abs_mul]; simpa using (mul_le_mul hv ha (abs_nonneg _) hr)
  have s : |(u-U)*v| ≤ r := by
    rw [abs_mul]; simpa using (mul_le_mul hu hV (abs_nonneg _) hr)
  have t : |(v-V)*U| ≤ r := by
    rw [abs_mul]; simpa using (mul_le_mul hv hU (abs_nonneg _) hr)
  have i : |(u-U)*e| ≤ r*e := by
    rw [abs_mul, abs_of_nonneg he]; exact mul_le_mul_of_nonneg_right hu he
  have j : |(v-V)*e| ≤ r*e := by
    rw [abs_mul, abs_of_nonneg he]; exact mul_le_mul_of_nonneg_right hv he
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp p, abs_le.mp q, abs_le.mp s, abs_le.mp t,
    abs_le.mp i, abs_le.mp j]

theorem bad_weight (J L B : ℝ) (h : 0 < J) :
    1/J+2/J^2*(2*J*L*B)=(1+4*L*B)/J := by field_simp; ring

theorem balance_gap (d z k e err K : ℝ)
    (h : d^2 ≤ K+err) (g : K ≤ k+2*e*z-2*z*d-z^2) :
    (d+z)^2 ≤ k+2*e*z+err := by linarith

theorem maximize_low (d z y e : ℝ) (hz : 0 ≤ z) (he : e ≤ y) (hy : 0 ≤ y)
    (h : (d+z)^2 ≤ y^2+2*e*z) : d ≤ y := by
  by_contra! h'
  have q : (y+z)^2 < (d+z)^2 := by
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < d+y+2*z by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right he hz, sq_nonneg z]

theorem maximize_high (d z k e : ℝ) (he : 0 < e)
    (h : (d+z)^2 ≤ k+2*e*z) : d ≤ (e^2+k)/(2*e) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*e)).mpr
  nlinarith [sq_nonneg (d+z-e)]

theorem critical (d k : ℝ) (hd : 0 < d)
    (h : d ≤ (d^2+k)/(2*d)) : d^2 ≤ k := by
  have t := (le_div_iff₀ (by positivity : 0 < 2*d)).mp h
  nlinarith

theorem empty_error (d k p w : ℝ) (h : d ≤ 1/2) (hd : 0 < d) (hk : k < d^2)
    (hp : k < p) (hw : d < w) (hb : w ≤ 2*(1-p)) :
    k < min p (1-p) := by
  exact lt_min hp (by nlinarith)

theorem two_tails (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    a+b-1 ≤ min a b := le_min (by linarith) (by linarith)

theorem force_many (left right n k : ℝ) (hn : 0 < n)
    (h : k/n < min (left/n) (right/n)) : k < left ∧ k < right := by
  rw [lt_min_iff] at h
  exact ⟨(div_lt_div_iff_of_pos_right hn).mp h.1, (div_lt_div_iff_of_pos_right hn).mp h.2⟩

theorem joint_diagonal (x y D : ℕ) (hx : x ≤ 1) (hy : y ≤ 1)
    (h : x+y ≤ D) (hD : 1 ≤ D) : x*y+1 ≤ D := by
  interval_cases x <;> interval_cases y <;> omega

theorem square_limit (c x n d : ℝ) (hc : 0 ≤ c) (h : c < x)
    (hu : x^2 ≤ 1/n+d) (hδ : 1/n < c^2-d) : False := by nlinarith

theorem shared_endpoint (a b z t : ℝ) (h : z^2 ≤ a+b-1) (hs : 0 ≤ t)
    (h' : a+b ≤ 1+t^2) : z ≤ t := by nlinarith

theorem chain_cancel (a b f d d' : ℝ) (h : a=d+f) (g : b=f+d') :
    b-a=d'-d := by linarith

theorem triple_excluded (x y u l : ℝ) (h : 2*u < l)
    (hx : x ≤ u) (hy : y ≤ u) (hl : l ≤ x+y) : False := by linarith

theorem triple_middle (x a t k : ℝ) (h : 2*a+t+k < 1)
    (hx : x ≤ a+t) (hy : 1-k-a ≤ x) : False := by linarith

theorem triple_window (a b c d : ℕ)
    (h : a+c ≤ 1) (g : b+d ≤ 1) : a+b+c+d ≤ 2 := by omega

theorem interval_transfer (w p d : ℝ) (hw : 2+d/8 < w) (hw' : w < 3-d^2/128)
    (h : 3*p ≤ w) (h' : w ≤ 2+p) :
    d/8 < p ∧ d^2/384 < 1-p := by constructor <;> linarith

end E86Blocks

#print axioms E86Blocks.left_blend
#print axioms E86Blocks.right_blend
#print axioms E86Blocks.correction
#print axioms E86Blocks.one_rectangle
#print axioms E86Blocks.cost_variation
#print axioms E86Blocks.bad_weight
#print axioms E86Blocks.balance_gap
#print axioms E86Blocks.maximize_low
#print axioms E86Blocks.maximize_high
#print axioms E86Blocks.critical
#print axioms E86Blocks.empty_error
#print axioms E86Blocks.two_tails
#print axioms E86Blocks.force_many
#print axioms E86Blocks.joint_diagonal
#print axioms E86Blocks.square_limit
#print axioms E86Blocks.shared_endpoint
#print axioms E86Blocks.chain_cancel
#print axioms E86Blocks.triple_excluded
#print axioms E86Blocks.triple_middle
#print axioms E86Blocks.triple_window
#print axioms E86Blocks.interval_transfer
