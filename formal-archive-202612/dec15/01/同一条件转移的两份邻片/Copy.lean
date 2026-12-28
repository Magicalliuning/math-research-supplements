import Mathlib
namespace E86Copy
open Finset

theorem paired_total (a b c d : ℝ) :
    (a+c+a+d)+(a+c+b+c)=3*a+b+3*c+d := by ring

theorem pair_sum (a b : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, (3*a i+a (i+1)+3*b (i+1)+b i)) =
    4 * (∑ i ∈ range m, (a i+b (i+1))) + a m-a 0+b 0-b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

theorem bottom_slot (v u : ℕ → ℝ) (r : ℕ) :
    v r + u r + v (r+1) + u r = v r + v (r+1) + 2*u r := by ring

theorem matching_tags {α : Type*} (x y : ℕ → α) (m : ℕ)
    (h : ∀ i < m, x i = y (i+1) ∧ x i = y i)
    (i : ℕ) (hi : i ≤ m) : y i = y 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t := h i (by omega)
    exact t.1.symm.trans (t.2.trans (ih (by omega)))

theorem cell_cost {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (p : ℝ) (hp : 0 < p) (he : ∑ i ∈ s, q i = p) :
    ∑ i ∈ s, q i / p = 1 := by
  rw [← sum_div, he, div_self hp.ne']

theorem keeps_arm {ι κ : Type*} (a : Finset ι) (s : ι → Finset κ)
    (q : ι → κ → ℝ) (p f : ι → ℝ)
    (hp : ∀ i ∈ a, 0 < p i)
    (he : ∀ i ∈ a, ∑ j ∈ s i, q i j = p i) :
    (∑ i ∈ a, ∑ j ∈ s i, f i * (q i j / p i)) = ∑ i ∈ a, f i := by
  refine sum_congr rfl ?_
  intro i hi
  rw [← mul_sum, cell_cost _ _ _ (hp i hi) (he i hi), mul_one]

theorem bad_price (p : ℝ) (hp : p < 1/100) :
    ((7:ℝ)-10)/8 < -11*p := by linarith

theorem paired_price (p : ℝ) (hp : p < 1/100) (s t : ℝ)
    (ht : 0 ≤ t) (hs : t-11*p ≤ s) : (7-10)/8 < s :=
  lt_of_lt_of_le (bad_price p hp) (by linarith)

theorem diameter_budget (m x y s : ℝ) (hm : 0 < m)
    (hy : y ≤ 8) (hs : 0 ≤ s)
    (h : 8*(s-1/m) ≤ y-m*x) : x ≤ (8+8/m)/m := by
  rw [le_div_iff₀ hm]
  linarith [show (8:ℝ)/m=8*(1/m) by ring]

theorem force_point (d p q : ℝ) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (h : d*p*q ≤ 0) : False :=
  (not_lt_of_ge h) (mul_pos (mul_pos hd hp) hq)

theorem real_square (a b c d : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : a+c ≤ 1 ∨ b+d ≤ 1) :
    a+b+c+d ≤ 2+min 1 (|a-b|+|c-d|) := by
  rw [← sub_le_iff_le_add', le_min_iff]
  rcases h with h | h <;> constructor <;>
    linarith [le_abs_self (a-b),le_abs_self (c-d),
      neg_le_abs (a-b),neg_le_abs (c-d)]

theorem collision_price (a b c d x y : ℝ) :
    |a-b|+|c-d| ≤ (|a-x|+|b-x|)+(|c-y|+|d-y|) := by
  have h (u v w : ℝ) : |u-v| ≤ |u-w|+|v-w| := by
    have k := abs_sub_le u w v
    rwa [abs_sub_comm w v] at k
  exact add_le_add (h a b x) (h c d y)

theorem excess_gap (p d e f : ℝ) (h : 4*p ≤ 2+d+e+f) :
    4*p-2 ≤ d+e+f := by linarith

theorem linear_entropy (H : ℕ → ℝ) (M : ℝ) (a n : ℕ)
    (h : ∀ i, a ≤ i → H i+M ≤ H (i+1)) :
    H a+n*M ≤ H (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith [h (a+n) (by omega)]

end E86Copy

#print axioms E86Copy.paired_total
#print axioms E86Copy.pair_sum
#print axioms E86Copy.bottom_slot
#print axioms E86Copy.matching_tags
#print axioms E86Copy.cell_cost
#print axioms E86Copy.keeps_arm
#print axioms E86Copy.bad_price
#print axioms E86Copy.paired_price
#print axioms E86Copy.diameter_budget
#print axioms E86Copy.force_point
#print axioms E86Copy.real_square
#print axioms E86Copy.collision_price
#print axioms E86Copy.excess_gap
#print axioms E86Copy.linear_entropy
