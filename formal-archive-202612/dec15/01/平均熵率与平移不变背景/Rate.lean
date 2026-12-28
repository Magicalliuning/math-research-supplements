import Mathlib
namespace E86Rate
open Finset

theorem copy_bound (x y z : Bool) : xor x y = true → xor x z = true ∨ xor y z = true := by
  revert x y z
  decide

theorem collision (d u v e : ℝ) (h : d ≤ u+v) (h' : v ≤ u+e) : d ≤ 2*u+e := by
  linarith

theorem near_count (s a b : ℝ) (ha : s/2 ≤ a) (hb : a ≤ b/2) : s ≤ b := by linarith

theorem mixture (q r a b : ℝ) :
    |q-r| ≤ |q-a|+|a-b|+|b-r| := by
  simpa [Real.dist_eq] using
    (dist_triangle q b r).trans (add_le_add_left (dist_triangle q a b) (dist b r))

theorem first_excess (q r u v η : ℝ) (h : 2*η < q+r-1) (h' : u+v ≤ 1) :
    2*η ≤ |q-u|+|r-v| := by linarith [le_abs_self (q-u), le_abs_self (r-v)]

theorem missed_charge (g h a b z : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hz : 0 ≤ z) (hc : z ≤ 1) (ho : g+h ≤ 1 ∨ a+b ≤ 1) :
    z*(a+b-1) ≤ if g+h ≤ 1 then 1 else 0 := by
  split
  · nlinarith [mul_nonneg hz (show 0 ≤ 2-a-b by linarith)]
  · exact mul_nonpos_of_nonneg_of_nonpos hz (by rcases ho with h₁|h₂ <;> linarith)

theorem stationary_pair (x y c : ℝ) (h : c*x=c*y) :
    c*(2*x-1)=c*(x+y-1) := by linarith

theorem initial_upper (w z η : ℝ) (h : w ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (he : 0 < η) : z*w ≤ 2*η + z*(if 2*η < w then 1 else 0) := by
  split
  · nlinarith [mul_nonneg hz (show 0 ≤ 1-w by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left (show w ≤ 2*η by linarith) hz,
      mul_le_mul_of_nonneg_right hz' he.le]

theorem first_stop (m : ℕ) (p : ℕ → ℝ) :
    (∑ i ∈ range m, (∏ j ∈ range i, (1-p j))*p i) =
        1-∏ j ∈ range m, (1-p j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ, ih]
    ring

theorem first_total (m : ℕ) (p : ℕ → ℝ) (hp : ∀ i, p i ≤ 1) :
    (∑ i ∈ range m, (∏ j ∈ range i, (1-p j))*p i) ≤ 1 := by
  rw [first_stop]
  exact sub_le_self _ (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i)))

theorem finite_rate (m d η ε : ℝ) (hm : 0 < m) (he : 0 < η)
    (h : 2*d*m ≤ 1 + m*(2*η+2*m*ε) + m*(m-1)/2*(m*ε/η)) :
    2*d ≤ 1/m+2*η+2*m*ε+(m-1)*m*ε/(2*η) := by
  field_simp at h ⊢
  linarith

theorem entropy_margin (u t p m : ℝ) (ht : 0 < t)
    (hm : p ≤ u) (h : 2*(u-p)<t^2) (hp : 2*p-1=t) (hn : 0 ≤ m) :
    0 < ((2*u-1)*t-2*(u-p))/(m+1/2) := by
  apply div_pos _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) ht.le]

end E86Rate

#print axioms E86Rate.copy_bound
#print axioms E86Rate.collision
#print axioms E86Rate.near_count
#print axioms E86Rate.mixture
#print axioms E86Rate.first_excess
#print axioms E86Rate.missed_charge
#print axioms E86Rate.stationary_pair
#print axioms E86Rate.initial_upper
#print axioms E86Rate.first_stop
#print axioms E86Rate.first_total
#print axioms E86Rate.finite_rate
#print axioms E86Rate.entropy_margin
