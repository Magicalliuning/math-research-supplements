import Mathlib.Tactic

namespace TerminalSlack
open Finset

/-- Sum of the actual spoke counts when the terminal triangle is packed
and all other packed triangles use at most one terminal. -/
theorem unused {V : Type} (W : Finset V) (n a u : V → ℕ)
    (h : ∀ v ∈ W, n v = 2*a v + u v) :
    (∑ v ∈ W, n v) = 2 * (∑ v ∈ W, a v) + ∑ v ∈ W, u v := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl h

/-- C is the size of the outside cover. Z is the number of
unpaid terminal edges. B is the number of inside packing members. -/
theorem comparison (k C N X U d Z B a : ℤ)
    (pack : 2*a+N-U+2*B ≤ 2*k)
    (cover : 2*k+1 ≤ C+N-X+d-Z) :
    X+Z+2*B+1+2*a ≤ C+U+d := by omega

/-- Deficit and necessary inequality with the actual loss outside. -/
theorem eight (r t k N w slack C X U a : ℤ)
    (loss : t = k-1) (upper : 2*k+1 ≤ C + N - X + 1)
    (tight : slack = 2*r - C) (base : 0 ≤ slack)
    (oddCount : w ≤ 3) (parity : (N-w)%2 = 0) (enough : 6 ≤ X)
    (rows : 2*t = 2*a + N - U) :
    8+slack ≤ N-2*(t-r) ∧
    6 ≤ N-w-2*(t-r) ∧ 8+slack ≤ U+2*(r-a) := by omega

/-- If a graph on n vertices has maximum degree D and independence
number A, we use the bounds D ≤ A and n ≤ (D+1)A. -/
theorem growing (n D A : ℕ) (deg : D ≤ A) (greedy : n ≤ (D+1)*A) :
    n ≤ (A+1)*A := le_trans greedy (Nat.mul_le_mul_right _ (by omega))

#print axioms unused
#print axioms comparison
#print axioms eight
#print axioms growing
end TerminalSlack
