import Eight
import Side23at1
import Side23at6
import Side23at55
import Side47at1
import Side47at55
import Side47at654Off
import Side47at654On
namespace DelacorteRadialBound.Eight

theorem edge (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=1 ∨ q 41=6 ∨ q 41=55) :
    objective q ≤ 550468 := by
  apply cap
  rcases f with f|f <;> rcases g with g|g|g
  · exact (Dual.Side23at1.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side23at6.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side23at55.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side47at1.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · by_cases h : q 53 = 1
    · exact (Dual.Side47at654On.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
        (placed f) (placed g) (placed h)).trans (by decide)
    have k : ([1] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ h
    rw [← indexed] at k
    exact (Dual.Side47at654Off.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
      (placed f) (placed g) k).trans (by decide)
  · exact (Dual.Side47at55.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.edge
#print axioms DelacorteRadialBound.Eight.edge
