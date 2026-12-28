import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace BealDescentLocalImage

/-- A strict Kummer kernel of the same dimension as the class-group
contribution accounts for every extra global dimension. -/
theorem local_image_eq {k U H V : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup H] [Module k H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k H]
    (units : U →ₗ[k] H) (loc : H →ₗ[k] V)
    (rank : Module.finrank k H = Module.finrank k U + Module.finrank k loc.ker)
    (inj : Function.Injective (loc.comp units)) :
    (loc.comp units).range = loc.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, rfl⟩
    exact ⟨units u, rfl⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    have dim := loc.finrank_range_add_finrank_ker
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Write j/27 = 64 b^3/(s^2+b^3). On either surviving 864-disc
its residue mod 27 forces valuation exactly one in the square root. -/
theorem square_coordinate {s b J : ZMod 27} (unitB : b.val % 3 ≠ 0)
    (frey : J * (s^2+b^3) = 64*b^3) (disc : J = -8 ∨ J = 1) :
    s.val % 3 = 0 ∧ s.val % 9 ≠ 0 := by
  rcases disc with rfl | rfl <;> revert s b <;> decide

/-- A primitive solution on either disc has a 3-adic-unit cube root:
if both s and b are units mod 3 or exactly one is, reduce the equation. -/
theorem cube_root_unit : ∀ s b J : ZMod 3, (s ≠ 0 ∨ b ≠ 0) →
    J * (s^2+b^3) = 64*b^3 → J = 1 → b ≠ 0 := by decide

#print axioms local_image_eq
#print axioms square_coordinate
#print axioms cube_root_unit

end BealDescentLocalImage
