import Mathlib.Data.ZMod.Basic

namespace Erdos564SwitchTest
abbrev Bit := ZMod 2
variable {C E : Type*}

/-- `value i g` evaluates a chosen linear check for candidate i. A monochrome
candidate has its prescribed value. Surjectivity lets us violate them all. -/
theorem avoid_by_surjective_tests (value : C → (E → Bit) → Bit) (constant : C → Bit)
    (bad : C → (E → Bit) → Prop) (valid : ∀ i g, bad i g → value i g = constant i)
    (onto : Function.Surjective (fun g i => value i g)) :
    ∃ g, ∀ i, ¬bad i g := by
  obtain ⟨g, hg⟩ := onto (fun i => constant i + 1)
  refine ⟨g, fun i hi => ?_⟩
  have h := (valid i g hi).symm.trans (congrFun hg i)
  have one : (0 : Bit) = 1 := add_left_cancel (show constant i + 0 = constant i + 1 from (add_zero _).trans h)
  exact zero_ne_one one

/-- A cover of all point-pair tables rules out every joint system of
surjective single tests, even if the tests themselves are nonlinear. -/
theorem cover_obstructs_tests (value : C → (E → Bit) → Bit) (constant : C → Bit)
    (bad : C → (E → Bit) → Prop) (valid : ∀ i g, bad i g → value i g = constant i)
    (cover : ∀ g, ∃ i, bad i g) : ¬Function.Surjective (fun g i => value i g) := by
  intro onto
  obtain ⟨g, hg⟩ := avoid_by_surjective_tests value constant bad valid onto
  obtain ⟨i, hi⟩ := cover g
  exact hg i hi
end Erdos564SwitchTest
