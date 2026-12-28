import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Beal3511Affine

/-- The expansion at either root of the quadratic factor when the fifth
power base is divisible by the residue characteristic. -/
theorem scaled_quintuple {R : Type*} [CommRing R] (r s b z k : R) :
    (r+b*z)*(((r+b*z)-r)*((r+b*z)-s))^5+k*b^5 =
      b^5*((r+b*z)*z^5*(r-s+b*z)^5+k) := by ring

theorem pure_unit_at_eleven : ∀ j : Fin 10,
    ((3 : ZMod 121)*5^(j.val+1))^10 ≠ 1 := by decide

set_option maxRecDepth 8000 in
theorem common_split_residues :
    (3 : ZMod 9769)^888 = 1 ∧ (5 : ZMod 9769)^888 = 1 := by decide

/-- Coordinates in the basis `1,i` of F_43[i], where `i^2=-1`. -/
private def mul43 (a b : Nat × Nat) : Nat × Nat :=
  ((a.1*b.1+43*43-a.2*b.2)%43, (a.1*b.2+a.2*b.1)%43)

private def fibre43 (u v : Nat) : Nat × Nat :=
  let t := (u,v)
  let t2 := mul43 t t
  let q := ((t2.1+11*u+99)%43,(t2.2+11*v)%43)
  let q2 := mul43 q q
  mul43 (mul43 t q) (mul43 q2 q2)

/-- Multiplication by the nonzero scalar `-1/k` permutes the fibres, so
the bound can be checked for the unscaled polynomial. -/
private def rationalValues43 : List Nat :=
  (List.range 43).flatMap fun u =>
    (List.range 43).filterMap fun v =>
      let value := fibre43 u v
      if value.2 = 0 then some value.1 else none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem quadratic_fibre_bound : ∀ residue : Fin 43,
    rationalValues43.count residue.val ≤ 5 := by decide

#print axioms scaled_quintuple
#print axioms pure_unit_at_eleven
#print axioms common_split_residues
#print axioms quadratic_fibre_bound

end Beal3511Affine
