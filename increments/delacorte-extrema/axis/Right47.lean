import Eight
import R47away
import R47at58
import R47at61
import R47except

namespace DelacorteRadialBound.Eight

/-- The top-row site 1 for label 54 must be tested explicitly. At that
site it is enough to branch on seats 58,61 and their complement for 32. -/
theorem right47 (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7)
    (d : q 35=56) (e : q 23=57) (f : q 11=47) (g : q 41=62) : objective q ≤ 550468 := by
  apply cap
  by_cases h : q 53 = 1
  · by_cases k : q 31 = 58
    · exact Pack.R47at58.cap (physical q) (placed a) (placed b) (placed c)
        (placed d) (placed e) (placed f) (placed g) (placed h) (placed k)
    by_cases j : q 31 = 61
    · exact Pack.R47at61.cap (physical q) (placed a) (placed b) (placed c)
        (placed d) (placed e) (placed f) (placed g) (placed h) (placed j)
    have w : ([58,61] : List ℕ).contains (q 31).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → i ≠ 61 →
        ([58,61] : List ℕ).contains i.val = false) (q 31) k j
    rw [← indexed] at w
    exact Pack.R47except.cap (physical q) (placed a) (placed b) (placed c)
      (placed d) (placed e) (placed f) (placed g) (placed h) w
  have w : ([1] : List ℕ).contains (q 53).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ h
  rw [← indexed] at w
  exact (Pack.R47away.cap (physical q) (placed a) (placed b) (placed c)
    (placed d) (placed e) (placed f) (placed g) w).trans (by decide)
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.right47
#print axioms DelacorteRadialBound.Eight.right47
