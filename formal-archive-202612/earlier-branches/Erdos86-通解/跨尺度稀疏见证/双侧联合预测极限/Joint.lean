import Mathlib.Tactic

/- Local inequalities for the two-sided absolute-error theorem. -/
namespace E86Joint
open Finset
noncomputable section

theorem information_budget (N : ℕ) (c H : ℝ) (x h : ℕ → ℝ)
    (h0 : h 0 ≤ H) (hN : 0 ≤ h N)
    (hs : ∀ i ∈ range N, c*x i ≤ h i-h (i+1)) :
    c * (∑ i ∈ range N, x i) ≤ H := by
  rw [mul_sum]
  have hh : (∑ i ∈ range N, (h i-h (i+1))) = h 0-h N := by
    rw [sum_sub_distrib, ← neg_sub, ← sum_sub_distrib, sum_range_sub, neg_sub]
  exact (sum_le_sum hs).trans (hh.le.trans (by linarith))

theorem fair_rank (d t b : ℝ) (hlt : d < t → b = 0) (hgt : t < d → b = 1) :
    (2*b-1)*(d-t) = |d-t| := by
  rcases lt_trichotomy d t with l|e|g
  · rw [hlt l, abs_of_neg (sub_neg.mpr l)]
    ring
  · simp [e]
  · rw [hgt g, abs_of_pos (sub_pos.mpr g)]
    ring

theorem cancel_center {ι : Type*} (s : Finset ι) (d b w : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, (2*b i-1)*(d i-t) = |d i-t|)
    (h0 : ∑ i ∈ s, w i*(2*b i-1) = 0) :
    (∑ i ∈ s, w i*|d i-t|) = ∑ i ∈ s, w i*(2*b i-1)*d i := by
  calc
    _ = ∑ i ∈ s, (w i*(2*b i-1)*d i-w i*(2*b i-1)*t) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← h i hi]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]

theorem edge (x y : ℝ) :
    ((2*x-1)+(2*y-1))/2 = x*y-(1-x)*(1-y) := by ring

theorem envelope (a b c d P : ℝ)
    (ha : a ≤ P/4) (hb : b ≤ P/4) (hc : c ≤ P/4)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d) :
    a-d ≤ min (a+b+c+d) (min (P/4) (P-(a+b+c+d))) := by
  refine le_min ?_ (le_min ?_ ?_) <;> linarith

theorem small_atom (r l u t : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1/2) :
    r*(u-l) ≤ (1-r)*|l-t| + r*|u-t| ∧
    r*(u-l) ≤ r*|l-t| + (1-r)*|u-t| := by
  have h : u-l ≤ |l-t|+|u-t| := by linarith [le_abs_self (u-t), neg_le_abs (l-t)]
  have a := mul_le_mul_of_nonneg_left h hr
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show r ≤ 1-r by linarith) (abs_nonneg (l-t))]
  · linarith [mul_le_mul_of_nonneg_right (show r ≤ 1-r by linarith) (abs_nonneg (u-t))]

theorem middle (w z : ℝ) :
    (w*z/2 + w*(1+z)/2)/2 = w*(1/4+z/2) ∧
    (w*(1+z)/2-w*z/2)/2 = w/4 := by constructor <;> ring

theorem low (w r : ℝ) : (1-r)*0+r*(w*r) = w*r^2 := by ring

theorem high (w r : ℝ) :
    (1-r)*w+r*(w*(1-r)) = w*(1-r^2) ∧ r*(w-w*(1-r)) = w*r^2 := by
  constructor <;> ring

theorem parity_cover (a b c d : Prop) (h : ¬(a ∧ b))
    (hc : c → a) (hd : d → b) : ¬(c ∧ d) := by
  exact fun e => h ⟨hc e.1, hd e.2⟩

end
end E86Joint

#print axioms E86Joint.information_budget
#print axioms E86Joint.fair_rank
#print axioms E86Joint.cancel_center
#print axioms E86Joint.edge
#print axioms E86Joint.envelope
#print axioms E86Joint.small_atom
#print axioms E86Joint.middle
#print axioms E86Joint.low
#print axioms E86Joint.high
#print axioms E86Joint.parity_cover
