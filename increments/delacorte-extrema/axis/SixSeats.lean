import Eight
import Limit23
import Limit47

namespace DelacorteRadialBound.Eight
open Finset
theorem region (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (h : 550468 < objective q) :
    q 41 ∈ ({1,6,8,48,55,62} : Finset (Fin 64)) := by
  by_contra bad
  have excl : ([1,6,8,48,55,62] : List ℕ).contains (q 41).val = false := by
    have g : ∀ i : Fin 64, i ∉ ({1,6,8,48,55,62} : Finset (Fin 64)) →
        ([1,6,8,48,55,62] : List ℕ).contains i.val = false := by decide +kernel
    exact g _ bad
  rw [← indexed] at excl
  apply h.not_ge
  apply cap
  rcases f with f|f
  · exact (Dual.Limit23.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
  · exact (Dual.Limit47.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.region
#print axioms DelacorteRadialBound.Eight.region
