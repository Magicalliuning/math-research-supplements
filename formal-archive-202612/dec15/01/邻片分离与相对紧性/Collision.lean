import Mathlib

namespace E86Collision

theorem local_square (a b c d u v : ℝ) (h : min (a+d) (b+c) ≤ 1) :
    a+b+c+d ≤ 2+|a-u|+|b-u|+|c-v|+|d-v| := by
  rcases min_le_iff.mp h with h|h
  · linarith [neg_le_abs (a-u), le_abs_self (b-u), le_abs_self (c-v), neg_le_abs (d-v)]
  · linarith [le_abs_self (a-u), neg_le_abs (b-u), neg_le_abs (c-v), le_abs_self (d-v)]

theorem joint_info (x y q : ℝ) (hq : 0 < q) (hx : q ≤ x) (hy : q ≤ y) :
    |Real.log x - Real.log y| ≤
    (Real.log x - Real.log q) + (Real.log y - Real.log q) := by
  have h1 := Real.log_le_log hq hx
  have h2 := Real.log_le_log hq hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem log_gap (x y : ℝ) (hy : 0 < y) (h : y ≤ x) :
    (x-y)/x ≤ Real.log x - Real.log y := by
  have hx := hy.trans_le h
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  rw [sub_div, div_self hx.ne']
  linarith

theorem log_weight (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2/max x y ≤ (x-y)*(Real.log x-Real.log y) := by
  rcases le_total y x with h|h
  · rw [max_eq_left h, sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (log_gap x y hy h) (sub_nonneg.mpr h)
  · rw [max_eq_right h]
    calc
      _ = (y-x)*((y-x)/y) := by rw [← mul_div_assoc]; ring
      _ ≤ (y-x)*(Real.log y-Real.log x) :=
        mul_le_mul_of_nonneg_left (log_gap y x hx h) (sub_nonneg.mpr h)
      _ = _ := by ring

theorem clipped_change (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (h : a ≤ b) :
    1 / max a t - 1 / max b t ≤ (Real.log b - Real.log a)/t := by
  have h1 := lt_of_lt_of_le ht (le_max_right a t)
  have h2 := lt_of_lt_of_le ht (le_max_right b t)
  have hh : max a t ≤ max b t := max_le_max h le_rfl
  calc
    _ = ((max b t - max a t) / max b t) / max a t := by field_simp
    _ ≤ ((max b t - max a t) / max b t) / t :=
      div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr hh) h2.le) ht (le_max_right _ _)
    _ ≤ (Real.log (max b t) - Real.log (max a t)) / t :=
      div_le_div_of_nonneg_right (log_gap _ _ h1 hh) ht.le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht.le
      rcases le_total b t with hbt|hbt
      · rw [max_eq_right hbt, max_eq_right (h.trans hbt)]
        linarith [Real.log_le_log ha h]
      · rw [max_eq_left hbt]
        linarith [Real.log_le_log ha (le_max_left a t)]

theorem clipped_mass (a b t : ℝ) (ha : 0 < a) (ht : 0 < t) (h : a ≤ b) :
    a * (1 / max a t - 1 / max b t) ≤ (b-a) / max b t := by
  have h1 := lt_of_lt_of_le ht (le_max_right a t)
  have h2 := lt_of_lt_of_le ht (le_max_right b t)
  rw [mul_sub, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, sub_div]
  exact sub_le_sub_right (by
    rcases le_total t b with htb|htb
    · rw [max_eq_left htb, div_self (ha.trans_le h).ne']
      exact (div_le_one h1).mpr (le_max_left _ _)
    · rw [max_eq_right htb, max_eq_right (h.trans htb)]
      exact div_le_div_of_nonneg_right h ht.le) _

theorem exponential_increment (x y c b : ℝ) (hc : 0 < c)
    (h : b * Real.exp (-(x/c)) ≤ y-x) :
    b/c ≤ Real.exp (y/c) - Real.exp (x/c) := by
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (x/c)).le
  rw [← mul_assoc, mul_comm (Real.exp (x/c)) b, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((y-x)/c)) (Real.exp_pos (x/c)).le
  rw [← Real.exp_add, show x/c+(y-x)/c = y/c by ring] at h2
  calc
    _ ≤ (Real.exp (x/c)*(y-x))/c := div_le_div_of_nonneg_right h1 hc.le
    _ = Real.exp (x/c)*((y-x)/c+1) - Real.exp (x/c) := by ring
    _ ≤ _ := by linarith

#print axioms local_square
#print axioms joint_info
#print axioms log_gap
#print axioms log_weight
#print axioms clipped_change
#print axioms clipped_mass
#print axioms exponential_increment
end E86Collision
