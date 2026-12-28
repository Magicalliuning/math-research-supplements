import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Scope
-- From u = x + A, layer areas proportional to u^k for k = 1, 2.
-- Integral offsets and remaining mass factors are kept explicit.
theorem rect (L : ℝ) :
    L^3/3-L^2/2 = (L^2/2)*(2*L/3-1) ∧
    L^3/6 = (L^2/2)*(L/3) := by constructor <;> ring
theorem triangle (L : ℝ) :
    L^4/4-3*L^3/3 = (L^3/3)*(3*L/4-3) ∧
    L^4/8 = (L^3/3)*(3*L/8) := by constructor <;> ring
theorem regression :
    (2*(3/2)/3-1 : ℝ) = 0 ∧ (3/2/3 : ℝ) = 1/2 ∧
    (2*(7/5)/3-1 : ℝ) = -(1/15) ∧ (-(1/15) : ℝ) < 0 ∧
    (3*4/4-3 : ℝ) = 0 ∧ (3*4/8 : ℝ) = 3/2 := by norm_num
#print axioms rect
#print axioms triangle
#print axioms regression
end Scope
