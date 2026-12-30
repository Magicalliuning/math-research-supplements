import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Boundary

theorem sectionPoint (h : ℝ) (hl : -(1/3) ≤ h) (hr : h ≤ 1/3) :
    let z := (h + 2/3)/2
    0 < z ∧ 0 < 1/2-z/2 ∧ 2*(1/2-z/2)+z = 1 ∧ (1/2-z/2)+z/2 = 1/2 := by
  dsimp
  exact ⟨by linarith,by linarith,by ring,by ring⟩

theorem boundary (x : ℝ) (hl : 0 < x) (hr : x < 1) :
    0 < 1-x ∧ 0 < x ∧ (1-x)*0+x*0 = 0 ∧
    0 < min (2*x) (2*(1-x)) := by
  exact ⟨by linarith,hl,by ring,lt_min (by linarith) (by linarith)⟩

theorem signed (h : ℝ) :
    (1/12)*(h+0+1)+(1/12)*(h+1+0)-(1/6)*(h+0+0) = 1/6 ∧
    (1/6)*((1+h)/4)-(1/6)*((1+0)/4)=h/24 := by
  constructor <;> ring
#print axioms sectionPoint
#print axioms boundary
#print axioms signed
end Boundary
