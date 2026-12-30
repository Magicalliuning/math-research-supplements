import Mathlib

/- Scalar part of the deficit-two identity. Graphs and determinants via
   the matrix-tree theorem are treated separately in the note. -/
namespace DeficitTwo

def det2 (x y z : ℝ) := x*y-z^2

theorem split (x y z a c d j k f g u v : ℝ) :
    (det2 x y z + u) + (det2 a c d + v)
    + j*g + k*f - x*c - y*a =
    det2 (x-a) (y-c) (z-d) + (j*g + k*f - 2*z*d) + u + v := by
  unfold det2
  ring

theorem residue (j k f g z d : ℝ) (h₁ : |z| ≤ j) (h₂ : |d| ≤ k)
    (h₃ : j ≤ f) (h₄ : k ≤ g) :
    0 ≤ j*g + k*f - 2*z*d := by
  have hj : 0 ≤ j := le_trans (abs_nonneg _) h₁
  have hk : 0 ≤ k := le_trans (abs_nonneg _) h₂
  have h : z*d ≤ j*k := by
    calc
      _ ≤ |z*d| := le_abs_self _
      _ = |z| * |d| := abs_mul _ _
      _ ≤ j*k := mul_le_mul h₁ h₂ (abs_nonneg _) hj
  nlinarith [mul_le_mul_of_nonneg_left h₃ hk, mul_le_mul_of_nonneg_left h₄ hj]

theorem quadratic_branch (x y z a c d t : ℝ) :
    t * det2 x y z + (1-t) * det2 a c d
    - det2 (t*x+(1-t)*a) (t*y+(1-t)*c) (t*z+(1-t)*d)
    = t*(1-t)*det2 (x-a) (y-c) (z-d) := by
  unfold det2
  ring

#print axioms split
#print axioms residue
#print axioms quadratic_branch
end DeficitTwo
