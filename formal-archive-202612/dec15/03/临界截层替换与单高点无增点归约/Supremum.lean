import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Supremum

theorem strict (u V : ℝ) (hu : u ≤ 1) (hv : 0 < V) :
    V * ((-3-3+2+u)/4) < 0 := by
  exact mul_neg_of_pos_of_neg hv (by linarith)

theorem degeneracy (e : ℝ) :
    ((2*5*e)/6)*((-3-3+2+1)/4) = -(5*e)/4 := by ring

theorem approach (δ : ℝ) (h : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ -δ < -(5*e)/4 ∧ -(5*e)/4 < 0 := by
  refine ⟨min 1 (δ/2), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_, ?_⟩
  · linarith [min_le_right (1 : ℝ) (δ/2)]
  · linarith [lt_min (show (0:ℝ) < 1 by norm_num) (show 0 < δ/2 by linarith)]
#print axioms strict
#print axioms degeneracy
#print axioms approach
end Supremum
