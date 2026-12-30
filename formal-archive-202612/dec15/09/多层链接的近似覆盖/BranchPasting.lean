import Mathlib.Tactic

namespace Erdos564BranchPasting

/-- Count the removed exceptional neighbors relative to the *current* pool. -/
theorem sparse_pool (a s m : ℝ) (hs : 0 < s) (h : 4*a*m^2 ≤ s^2) :
    2*a*m^2/s ≤ s/2 := by
  rw [div_le_iff₀ hs]
  nlinarith

/-- One charged bit for deletions is included in L. -/
theorem budget (m h L U : ℝ) (hm : 0 ≤ m) (hh : h ≤ m)
    (h₁ : 64*m^2 ≤ U) (h₂ : 8*m*L ≤ U) (hu : 0 < U) :
    m*(m+h+L) < U/3 := by
  nlinarith [mul_le_mul_of_nonneg_left hh hm]

/-- Blocks live in index order. The outsider link at i has been checked
    only on the pivot and the selected representatives, never on deep leaves. -/
theorem paste {V : Type*} {p r : ℕ}
    (F : V → V → V → Bool) (v : Fin p → V) (a : Fin p → Fin r → V)
    (c : Bool) (d : Fin p → Fin p → Bool)
    (inside : ∀ i x y z, x < y → y < z → F (a i x) (a i y) (a i z) = c)
    (toward : ∀ i x y, x < y → F (a i x) (a i y) (v i) = c)
    (link : ∀ j i, j < i → ∀ x y z, y < z →
      F (a j x) (a i y) (a i z) = d j i)
    (pivot : ∀ j i, j < i → ∀ x y, F (a j x) (a i y) (v i) = d j i)
    (pref : ∀ j i l, j ≤ i → i < l → ∀ x y z, (j = i → x < y) →
      F (a j x) (a i y) (a l z) = F (a j x) (a i y) (v i))
    (mono : ∀ j i, j < i → d j i = c)
    (j i l : Fin p) (x y z : Fin r) (hji : j ≤ i) (hil : i ≤ l)
    (hxy : j = i → x < y) (hyz : i = l → y < z) :
    F (a j x) (a i y) (a l z) = c := by
  rcases hil.eq_or_lt with e | h
  · subst l
    rcases hji.eq_or_lt with e' | h'
    · subst j
      exact inside i x y z (hxy rfl) (hyz rfl)
    · exact (link j i h' x y z (hyz rfl)).trans (mono j i h')
  · rw [pref j i l hji h x y z hxy]
    rcases hji.eq_or_lt with e' | h'
    · subst j
      exact toward i x y (hxy rfl)
    · exact (pivot j i h' x y).trans (mono j i h')

#print axioms sparse_pool
#print axioms budget
#print axioms paste
end Erdos564BranchPasting
