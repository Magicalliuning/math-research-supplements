import Mathlib

/-! Discrete two-axis heat comparison after multiplying a rectangle
by the exponential of its side sum, with sides counted from one. -/

namespace RectangleRate

theorem gain (x : ℝ) (hx : 1 ≤ x) :
    1 / (x+1)^2 + 1 / x^2 ≤ 4 * (1 / x - 1 / (x+1)) := by
  have xp : 0 < x := by linarith
  have h : 1 / (x+1)^2 ≤ 1 / x^2 :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  have h' : 1 / x^2 + 1 / x^2 ≤ 4 * (1 / x - 1 / (x+1)) := by
    field_simp
    linarith
  exact (add_le_add h (le_refl _)).trans h'

theorem diagonal (g : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (B : ℝ)
    (b : 0 ≤ B)
    (a : ∀ j : ℕ, u j ≤ B * (1 / ((j:ℝ)+1)^2))
    (left : ∀ j, g (j+1) (j+1) ≤ g j (j+1) + u (j+1))
    (right : ∀ j, g j (j+1) ≤ g j j + u j)
    (n : ℕ) :
    g n n ≤ g 0 0 + 4 * B * (1 - 1 / ((n:ℝ)+1)) := by
  induction n with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left
      (gain ((j:ℝ)+1) (by simp)) b
    have a1 := a (j+1)
    push_cast at a1 ⊢
    linarith only [ih, left j, right j, h, a j, a1]

theorem perimeter (g : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (B : ℝ)
    (b : 0 ≤ B)
    (a : ∀ j : ℕ, u j ≤ B * (1 / ((j:ℝ)+1)^2))
    (left : ∀ j, g (j+1) (j+1) ≤ g j (j+1) + u (j+1))
    (right : ∀ j, g j (j+1) ≤ g j j + u j)
    (t : ℕ) (z : ℝ) (wall : z ≤ g t t) :
    z ≤ g 0 0 + 4 * B := by
  have h := diagonal g u B b a left right t
  have hp : 0 ≤ B * (1 / ((t:ℝ)+1)) := by positivity
  linarith

theorem centered {G A C : ℝ} (g : A ≤ G) (c : 27 * C ≤ A) :
    26 / 27 * A ≤ G - C := by linarith

end RectangleRate
#print axioms RectangleRate.gain
#print axioms RectangleRate.diagonal
#print axioms RectangleRate.perimeter
#print axioms RectangleRate.centered
