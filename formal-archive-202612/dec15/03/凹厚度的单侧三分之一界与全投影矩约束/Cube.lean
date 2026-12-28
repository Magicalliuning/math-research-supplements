import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Cube

theorem top (t : ℝ) (ht : -2 ≤ t) (hu : t ≤ 2) :
    ∃ x y : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ x-y = t := by
  exact ⟨t/2,-t/2,by linarith,by linarith,by linarith,by linarith,by ring⟩

theorem true_edge (x y a b : ℝ) (h : x=a ∧ (y-b)^2=4 ∨ y=b ∧ (x-a)^2=4) :
    ((x-y)-(a-b))^2 = 4 ∧ ((x-y)-(a-b))^2 < (2-(-2:ℝ))^2 := by
  have he : ((x-y)-(a-b))^2 = 4 := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> linarith
  exact ⟨he,by linarith⟩
#print axioms top
#print axioms true_edge
end Cube
