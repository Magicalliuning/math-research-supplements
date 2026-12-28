import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos564MaskExtension

/-- A family of mask conditions, satisfied by the collapsed copy, is also
satisfied by a nonzero mask when the total of their degrees is small. -/
theorem nonzero_common_mask {m : Nat} {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin m) (ZMod 2))
    (hzero : ∀ i, MvPolynomial.eval 0 (f i) = 0)
    (hdeg : ∑ i, (f i).totalDegree < m) :
    ∃ v : Fin m → ZMod 2, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (f i) = 0 := by
  classical
  have hcard := char_dvd_card_solutions_of_fintype_sum_lt 2 (f := f) (by simpa using hdeg)
  by_contra hn
  let S := {v : Fin m → ZMod 2 // ∀ i, MvPolynomial.eval v (f i) = 0}
  let z : S := ⟨0, hzero⟩
  have eqz (s : S) : s = z := by
    apply Subtype.ext
    change s.val = 0
    by_contra h
    exact hn ⟨s.val, h, s.property⟩
  let e : S ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => z,
      left_inv := fun s => (eqz s).symm, right_inv := fun u => by cases u; rfl }
  have one : Fintype.card S = 1 := by simpa using Fintype.card_congr e
  change 2 ∣ Fintype.card S at hcard
  rw [one] at hcard
  omega

#print axioms nonzero_common_mask
end Erdos564MaskExtension
