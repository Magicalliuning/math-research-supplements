import R1Geometry
import R1Labels

/-! Simultaneous symmetries of the Delacorte score on all square boards of side at least three. -/

namespace Delacorte

/-- Every pair that fixes the score of every layout preserves the two
tables separately. The reverse implication uses no lower bound on n. -/
theorem paired_symmetry (n : ℕ) (hn : 3 ≤ n)
    (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) :
    Paired g h ↔ PreservesGCD g ∧ PreservesDistance h := by
  constructor
  · intro hu
    obtain ⟨r, law⟩ := cross_law hn g h hu
    have hh := recover_distance hn h r law
    exact ⟨recover_gcd hn g h hu hh, hh⟩
  · rintro ⟨hg, hh⟩
    exact sufficient g h hg hh

end Delacorte
