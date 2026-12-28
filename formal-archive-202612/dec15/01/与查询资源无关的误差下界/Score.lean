import Mathlib
namespace E86Score
open Finset

theorem face_fee (x x' y y' c : ℝ)
    (hx : x=0 ∨ x=1) (hx' : x'=0 ∨ x'=1)
    (hy : y=0 ∨ y=1) (hy' : y'=0 ∨ y'=1)
    (stop : c=0 ∨ c=1) (no : x*x'*y*y'=0) :
    c*(y+y'-1) ≤ c*((1-x)+(1-x')) := by
  rcases hx with rfl|rfl <;> rcases hx' with rfl|rfl <;>
    rcases hy with rfl|rfl <;> rcases hy' with rfl|rfl <;>
    rcases stop with rfl|rfl <;> norm_num at *

theorem prediction_cap (u v a b : ℝ) (hu : u ≤ a) (hv : v ≤ b)
    (ha : a ≤ 1) (hb : b ≤ 1) : u+v-1 ≤ a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem two_bits (u₀ u₁ v₀ v₁ c e₀ e₁ : ℝ)
    (h : c*(u₀+v₁-1) ≤ e₀+e₁) :
    (c*(u₀+v₀-1)+c*(u₁+v₁-1))/2 ≤
    (-c*(u₀-v₀)+c*(u₁-v₁))/2+e₀+e₁ := by linarith

theorem forced_bit (a b c d : ℝ) :
    ((a+b-(b-a))+(c+d+(d-c)))/2 = a+d := by ring

theorem forced_sum {ι : Type*} [Fintype ι] (s : ι → ℝ) (a b : ℝ) :
    (∑ j, (a+b+s j*(b-a))) =
      Fintype.card ι*(a+b)+(∑ j, s j)*(b-a) := by
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_mul]

theorem ordered_charge {ι : Type*} [Fintype ι]
    (e n r : ι → ℝ) (m b u : ℝ)
    (hn : ∀ i, n i ≤ m) (he : ∀ i, 0 ≤ e i) (hr : ∀ i, r i ≤ u)
    (hsum : (∑ i, e i) = 2*m*b) (hm : (Fintype.card ι:ℝ) = m) :
    (∑ i, (n i*e i+r i)) ≤ 2*m^2*b+m*u := by
  calc
    _ ≤ ∑ i, (m*e i+u) := sum_le_sum fun i _ =>
        add_le_add (mul_le_mul_of_nonneg_right (hn i) (he i)) (hr i)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hsum, sum_const,
                     card_univ, nsmul_eq_mul, hm]; ring

theorem rank_fee (L r : ℝ) :
    (2*L*(r+1)-(r+1)^2+(r+1))-(2*L*r-r^2+r) = 2*(L-r) := by ring

theorem rank_total (L : ℕ) :
    2*(∑ i ∈ range L, ((L:ℝ)-i)) = (L:ℝ)*(L+1) := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have h : 2 * (∑ i ∈ range L, (i:ℝ)) = (L:ℝ)^2-L := by
    induction L with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      linarith
  linarith

theorem combine_layer (m L a b u v z : ℝ) (hm : 0 < m) (hL : 0 < L)
    (h₁ : L*z ≤ m*u+2*m^2*b+m*v)
    (h₂ : m*(2*a-1)-z ≤ (L+1)/2) :
    2*a-1 ≤ (L+1)/(2*m)+u/L+(2*m/L)*b+v/L := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₂ hL.le]

theorem price (m L t b : ℝ) (hL : 0 < L) (ht : 0 < t)
    (hb : 0 ≤ b) (h : t*m ≤ L) : (2*m/L)*b ≤ 2*b/t := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hb]

theorem transfer (t a b r s : ℝ) (ht : 0 < t)
    (h : 2*a-1 ≤ t/2+2*b/t+r+s) :
    a-b/t ≤ 1/2+t/4+(r+s)/2 := by
  have scale : 2*b/t = 2*(b/t) := by field_simp
  rw [scale] at h
  linarith

theorem loss_invariant (a b c e r : ℝ) (he : 0 < e)
    (hx : 1/2+e ≤ a+c) (hp : a-b/(2*e) ≤ 1/2+(2*e)/4+r) :
    e^2-2*e*r ≤ b+2*e*c := by
  have h : 2*e*(a-(1/2+(2*e)/4+r)) ≤ b :=
    (le_div_iff₀' (by positivity : 0 < 2*e)).mp (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hx he.le]

theorem accuracy (b c e r : ℝ) (hc : 0 ≤ c) (he : e ≤ 1/2)
    (h : e^2-2*e*r ≤ b+2*e*c) : e^2-2*e*r ≤ b+c := by nlinarith

theorem residual (a b t : ℝ) (ht : 0 < t) (hb : b=t^2)
    (h : a-b/(2*t) ≤ 1/2+(2*t)/4) : a ≤ 1/2+t := by
  rw [hb, show t^2/(2*t)=t/2 by field_simp] at h
  linarith

end E86Score
#print axioms E86Score.face_fee
#print axioms E86Score.prediction_cap
#print axioms E86Score.two_bits
#print axioms E86Score.forced_bit
#print axioms E86Score.forced_sum
#print axioms E86Score.ordered_charge
#print axioms E86Score.rank_fee
#print axioms E86Score.rank_total
#print axioms E86Score.combine_layer
#print axioms E86Score.price
#print axioms E86Score.transfer
#print axioms E86Score.loss_invariant
#print axioms E86Score.accuracy
#print axioms E86Score.residual
