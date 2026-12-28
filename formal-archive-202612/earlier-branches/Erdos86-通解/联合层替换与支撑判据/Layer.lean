import Mathlib.Tactic

namespace E86Layer
noncomputable section
open Finset

/-- With a fixed middle colour, exactly one of these two path tests suffices
    to break the four-edge square. -/
theorem middle (a d : Prop) (safe : ¬ (a ∧ d)) (ha : a) : ¬d :=
  fun hd => safe ⟨ha,hd⟩

/-- Neighbourhood inequalities with an explicit allowance for bad transitions. -/
theorem leakage {A : Type*} [Fintype A] (t : A → A → ℝ)
    (left right bad : A → A → ℝ)
    (pos : ∀ a d, 0 ≤ t a d)
    (h : ∀ a d, left a d ≤ right a d + bad a d) :
    (∑ a, ∑ d, t a d * left a d) ≤
      (∑ a, ∑ d, t a d * right a d) + ∑ a, ∑ d, t a d * bad a d := by
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun d _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h a d) (pos a d)

/-- Flow balance cancels the state potential. -/
theorem potential {S : Type*} [Fintype S] (t : S → S → ℝ)
    (u : S → ℝ) (balance : ∀ a, ∑ d, t a d = ∑ d, t d a) :
    ∑ a, ∑ d, t a d * (u a - u d) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm (f := fun a d => t a d * u d)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← sum_mul, balance a]

theorem cycle_bound {S : Type*} [Fintype S] (t : S → S → ℝ)
    (u reward : S → ℝ) (c : ℝ)
    (balance : ∀ a, ∑ d, t a d = ∑ d, t d a)
    (norm : ∑ a, ∑ d, t a d = 1) (pos : ∀ a d, 0 ≤ t a d)
    (bound : ∀ a d, 0 < t a d → reward a ≤ c + u a - u d) :
    (∑ a, ∑ d, t a d * reward a) ≤ c := by
  have h : (∑ a, ∑ d, t a d * reward a) ≤
      ∑ a, ∑ d, (t a d * c + t a d * (u a - u d)) := by
    refine sum_le_sum fun a _ => sum_le_sum fun d _ => ?_
    rcases (pos a d).eq_or_lt with e|e
    · simp [← e]
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [bound a d e]) (pos a d)
  simp only [sum_add_distrib, ← sum_mul, norm, potential t u balance, one_mul, add_zero] at h
  simpa only [← sum_mul] using h

/-- Expected loss from selecting a random side of each bad centre. -/
theorem repair (x y z a b : ℝ) (hx : x ≤ 1) (hy : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : z ≤ a*x/2 + b*y/2) :
    z ≤ (a+b)/2 := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem endpoint (p q r delta : ℝ) (safe : 2*p ≤ q+r)
    (norm : q=1) (loss : r ≤ delta) : p ≤ (1+delta)/2 := by linarith

theorem cost (p q r delta L plus minus : ℝ)
    (avg : p=q+minus-plus) (ineq : 2*q ≤ 1+delta+r) (leak : r ≤ 4*L*plus) :
    2*p-1 ≤ delta + 2*minus + (4*L-2)*plus := by linarith

theorem threshold (h L : ℝ) :
    min (2*h) ((4*L-2)*(1-h)) =
    if 2*L*h ≤ 2*L-1 then 2*h else (4*L-2)*(1-h) := by
  split_ifs with e
  · apply min_eq_left
    linarith
  · apply min_eq_right
    linarith

end
end E86Layer
#print axioms E86Layer.middle
#print axioms E86Layer.leakage
#print axioms E86Layer.potential
#print axioms E86Layer.cycle_bound
#print axioms E86Layer.repair
#print axioms E86Layer.endpoint
#print axioms E86Layer.cost
#print axioms E86Layer.threshold
