import Mathlib

namespace E86Chain

theorem positive_product (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    k-a*b+max a 0*max b 0=k := by
  rw [max_eq_left ha,max_eq_left hb]; ring

theorem low_case (a b k : ℝ) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hz : a ≤ 0) (h : k+a+b+1=0) :
    k-a*b+max a 0*max b 0 ≤ 0 := by
  rw [max_eq_right hz,zero_mul]
  nlinarith [mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)]

theorem upper_case (a b k : ℝ) (h : a ≤ 0) (hb : b ≤ 1) (hk : k ≤ a) :
    k-a*b+max a 0*max b 0 ≤ 0 := by
  rw [max_eq_right h,zero_mul]
  nlinarith

theorem positive_clip (a b u v : ℝ) (hu : a ≤ u) (hv : b ≤ v)
    (hu' : 0 ≤ u) (hv' : 0 ≤ v) : max a 0*max b 0 ≤ u*v :=
  mul_le_mul (max_le hu hu') (max_le hv hv') (le_max_right _ _) hu'

theorem cov_product (p k u v a b c d : ℝ) (h : k ≤ p+a*b-u*v)
    (hu : a ≤ u) (hv : b ≤ v) (hu' : 0 ≤ u) (hv' : 0 ≤ v)
    (he : a=c) (he' : b=d) : k ≤ p+c*d-max c 0*max d 0 := by
  subst c; subst d
  linarith [positive_clip a b u v hu hv hu' hv']

theorem both_increase (a b c d : ℤ)
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : c ≤ 1) (hd : d ≤ 1)
    (h₁ : a < c) (h₂ : b < d) (h : c+d ≤ 1) :
    (c-a)*(d-b) ≤ 2 := by
  have h₃ : 0 < c-a := by omega
  have h₄ : 0 < d-b := by omega
  have h₅ : c-a ≤ 2 := by omega
  have h₆ : d-b ≤ 2 := by omega
  rcases (show c-a=1 ∨ d-b=1 by omega) with h'|h' <;> rw [h'] <;> linarith

theorem common_pair (c o f r : ℝ) (hc : 0 < c) (ho : c < o)
    (hf : 2*o < f) (hr : o*f ≤ r) : 2*c^2 < r := by nlinarith

theorem disjoint_classes (a b θ κ : ℝ) (h : a+b ≤ 1+θ)
    (h' : 1+2*θ < 2-κ) : a+θ < 2-κ-b := by linarith

theorem lower_bound (a b d : ℝ) (ha : a ≤ 1-d/2) (hb : b ≤ 1-d/2+d/100)
    (hd : 0 < d) : a+b < 2-d/8 := by linarith

theorem overlap (d x : ℝ) (hd : 0 ≤ d) (h : x^2 ≤ 2*(d^2/128)) :
    x ≤ d/8 := by nlinarith

theorem split_code (x a b θ κ : ℝ) (h : 1 ≤ a+b)
    (hp : a+b ≤ 1+θ)
    (hs : x+b ≤ 1+θ ∨ 2-κ ≤ x+b) :
    x ≤ a+θ ∨ a+1-θ-κ ≤ x := by
  rcases hs with h₁|h₁
  · left; linarith
  · right; linarith

theorem near_small (a b x y θ : ℝ) (h : 1 ≤ a+b)
    (hx : x+b ≤ 1+θ) (hy : a+y ≤ 1+θ) : x+y ≤ 1+2*θ := by linarith

theorem force_touch (a x y θ κ : ℝ) (h : a < 1/2-θ-κ/2)
    (ht : 0 ≤ θ) (hx : x ≤ a+θ) (hy : y ≤ 1) : x+y+a < 2-κ := by linarith

theorem three_run (x y l σ : ℝ) (h : 2*σ < l) (hx : x ≤ σ)
    (hy : y ≤ σ) : x+y < l := by linarith

theorem one_gap (x y u v : ℝ) (h : 2*u < v) (hx : x ≤ u)
    (hy : y ≤ u) : x+y < v := by linarith

theorem four_choices (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (ht : a+b+c ≤ 2) (ht' : b+c+d ≤ 2)
    (hx : a=1 → c=1 → b=1) (hx' : b=1 → d=1 → c=1) : a+b+c+d ≤ 2 := by omega

theorem constants (d : ℝ) (hp : 0 < d) (hu : d ≤ 1/2) :
    2*(d/8) < 1/2-d^2/128-d/16 ∧
    2*(1/2+2*(d^2/128)+d/16) < 3/2-2*(d^2/128)-3*d/16 := by
  constructor <;> nlinarith [mul_nonneg hp.le (show 0 ≤ 1/2-d by linarith)]

theorem edge_avg (d r : ℝ) (hp : 0 < d) (hu : d ≤ 1/2)
    (hr : 0 ≤ r) (hs : r ≤ d/100) :
    1-d/2+r < (1-2*r)*(1-d^2/128-d/8) := by
  nlinarith [mul_nonneg hp.le (show 0 ≤ 1/2-d by linarith),
    mul_nonneg hr (sq_nonneg d),mul_nonneg hr hp.le]

theorem gluing (d r : ℝ) (hp : 0 < d) (hu : d ≤ 1/2)
    (hs : r ≤ d/100) : 1-d/2+r < 1-3*(d^2/128)/2-d/8-2*r := by
  nlinarith [mul_nonneg hp.le (show 0 ≤ 1/2-d by linarith)]

theorem gap_weight (l v p r : ℝ) (hl : 0 ≤ l) (hv : v ≤ 2)
    (h : l ≤ v) (hr : 0 ≤ r) (hp : p ≤ 1/2+r) :
    (l+v)/2-2*r ≤ p*l+(1-p)*v := by
  nlinarith [mul_nonneg (show 0 ≤ 1/2+r-p by linarith) (sub_nonneg.mpr h),
    mul_nonneg hr (show 0 ≤ 2-v+l by linarith)]

theorem range_three (w p d : ℝ) (h : 3*p ≤ w) (h' : w ≤ 2+p)
    (hl : 2+d/8 < w) (hu : w < 3-d^2/128) :
    d/8 < p ∧ d^2/384 < 1-p := by constructor <;> linarith

theorem numeric (w u κ η : ℝ) (h : η/2+Real.sqrt κ < w)
    (ht : 0 ≤ κ) (hu : 0 ≤ u) (he : 0 ≤ η) :
    2*η*u+κ < (w+u)^2 := by
  have h₀ := Real.sq_sqrt ht
  have h₁ := Real.sqrt_nonneg κ
  have h₂ : (η/2+Real.sqrt κ+u)^2 < (w+u)^2 := by
    apply sq_lt_sq' <;> linarith
  nlinarith [sq_nonneg (u-η/2),mul_nonneg h₁ hu,mul_nonneg h₁ he]

end E86Chain

#print axioms E86Chain.positive_product
#print axioms E86Chain.low_case
#print axioms E86Chain.upper_case
#print axioms E86Chain.positive_clip
#print axioms E86Chain.cov_product
#print axioms E86Chain.both_increase
#print axioms E86Chain.common_pair
#print axioms E86Chain.disjoint_classes
#print axioms E86Chain.lower_bound
#print axioms E86Chain.overlap
#print axioms E86Chain.split_code
#print axioms E86Chain.near_small
#print axioms E86Chain.force_touch
#print axioms E86Chain.three_run
#print axioms E86Chain.one_gap
#print axioms E86Chain.four_choices
#print axioms E86Chain.constants
#print axioms E86Chain.edge_avg
#print axioms E86Chain.gluing
#print axioms E86Chain.gap_weight
#print axioms E86Chain.range_three
#print axioms E86Chain.numeric
