import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Definitions for Galois Number Field Regulators (`arXiv:2611.41051`)

This file contains only the minimal definitions needed to state the main theorems of
Yoshichika Iizuka and Yutaka Konomi, *Algebraic independence of regulators of number fields
Galois over the rational number field under the weak Schanuel conjecture*
(`arXiv:2611.41051`, 2026-11-30):

* `GaloisRegulators.realSubfield`: the subfield `ℝ ⊆ ℂ` as an `IntermediateField ℚ ℂ`.
* `GaloisRegulators.maximalRealPart K`: the maximal real subfield `K⁺ := K ∩ ℝ` of a subfield `K ⊆ ℂ`.
-/

noncomputable section

namespace GaloisRegulators

/-- The real numbers viewed as an intermediate field of `ℂ / ℚ`. -/
def realSubfield : IntermediateField ℚ ℂ where
  carrier := { z : ℂ | z.im = 0 }
  mul_mem' := by
    intro a b ha hb
    change a.im = 0 at ha
    change b.im = 0 at hb
    change (a * b).im = 0
    simp [Complex.mul_im, ha, hb]
  one_mem' := by change (1 : ℂ).im = 0; simp
  add_mem' := by
    intro a b ha hb
    change a.im = 0 at ha
    change b.im = 0 at hb
    change (a + b).im = 0
    simp [Complex.add_im, ha, hb]
  zero_mem' := by change (0 : ℂ).im = 0; simp
  inv_mem' := by
    intro a ha
    change a.im = 0 at ha
    change (a⁻¹).im = 0
    simp [Complex.inv_im, ha]
  algebraMap_mem' := fun q => by
    change ((q : ℂ)).im = 0
    simp

/-- The maximal real subfield `K⁺ := K ∩ ℝ` of a subfield `K ⊆ ℂ`. -/
def maximalRealPart (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  K ⊓ realSubfield

end GaloisRegulators
