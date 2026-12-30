import FirstPrefix
open PrefixSquare

-- A positive-carry pair of complementary blocks. No assertion on x.
example : 497^2 + 8869 + 1 = 3^9*(12+1) ∧ 981+12+1 = 2*497 ∧
    ds 9 981 = 3 ∧ ds 9 13 = 3 ∧ ds 9 (2*497) = 6 := by decide
example : ∀ i<9, 8869 / 3^i % 3 ≤ 1 := by
  intro i hi
  interval_cases i <;> decide
example : ∀ i<9, 981 / 3^i % 3 ≤ 1 := by
  intro i hi
  interval_cases i <;> decide

-- With zero carry u=20, both input tests pass in width six.
example : 20^2+328+1 = 3^6*(0+1) ∧ 39+0+1=2*20 ∧ ds 6 39 = 3 := by decide
example : ∀ i<6, 328/3^i%3≤1 ∧ 39/3^i%3≤1 := by
  intro i hi
  interval_cases i <;> decide

-- Prefix truncation matters. The sum can be just one up to the cut.
example : ds 2 (2*5)=1 ∧ ds 3 (2*5)=2 ∧ Dense 2 (5^2) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  interval_cases i <;> decide
-- Removing the nonzero-digit assumption would give a false inequality.
example : ¬Bound 14 (ds 14 (2*1)) (ds 28 (2*1)) := by unfold Bound; decide
-- The empty prefix is allowed.
example : Bound 0 0 0 := by unfold Bound; decide
