import Shift

open DenseSquare

-- This parameter pair passes the old scalar test and fails the new one.
example : (70:ℕ) * 71 ≥ 4900 ∧ 17 * (70+1)^2 + 234 < 18 * 4900 := by decide
-- A full square with some zero trits. The density hypothesis fails.
example : wt 8 (80^2) < 8 := by decide
-- At y=80, removing the low part in the upper estimate requires a carry.
example : (80^2 - (3^6*2^2 + 3^5*(2*2*2))) / 3^6 = 2 := by decide
-- The first forbidden trit in a genuine 16-digit square-difference window.
example : 2*6541^2+1 = 2*4611^2+3^16 ∧
    4611^2 / 3^6 % 3 = 2 ∧ wt 16 (6541^2) < 16 := by decide
-- A leading shift with every lower input bit zero.
example : wt 4 (Nat.ofDigits 3 ([0,0,0,1].map (· + 1))) = 4 := by decide
-- Empty input and a nontrivial square with no zero trits.
example : wt 0 0 = 0 ∧ wt 6 (20^2) = 6 := by decide
