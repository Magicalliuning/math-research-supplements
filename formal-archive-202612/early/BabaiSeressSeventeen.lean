import BabaiSeressOrbitMultiplier
import Mathlib.GroupTheory.Perm.Fin

/-! # Seventeen-cycles under an involutory comparison -/

namespace BabaiSeressSeventeen

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges

abbrev rotation := finRotate 17

def twinRotation : Perm (Bool × Fin 17) := (Equiv.refl Bool).prodCongr rotation

private def switch (x : Bool × Fin 17) : Bool × Fin 17 :=
  (!x.1, (if x.1 then 13 else 4) * x.2)

private def twinFlip : Perm (Bool × Fin 17) where
  toFun := switch
  invFun := switch
  left_inv := by decide
  right_inv := by decide

private def indexFlip : Fin 17 → Fin 17 := ![0,16,12,8,4,15,11,7,3,14,10,6,2,13,9,5,1]

private def loneFlip : Perm (Fin 17) where
  toFun := indexFlip
  invFun := indexFlip
  left_inv := by decide
  right_inv := by decide

/-- Two cycles can be exchanged, reversing the orientation on exactly one side. -/
theorem paired : ∃ h : Perm (Bool × Fin 17), h^2=1 ∧
    (breaks (twinRotation^4) (h*twinRotation*h⁻¹)).card=0 := by
  refine ⟨twinFlip, Equiv.ext (by decide), ?_⟩
  decide

/-- A single cycle admits an involution with five exceptional points. -/
theorem single : ∃ h : Perm (Fin 17), h^2=1 ∧
    (breaks (rotation^4) (h*rotation*h⁻¹)).card=5 := by
  refine ⟨loneFlip, Equiv.ext (by decide), ?_⟩
  decide

end BabaiSeressSeventeen
