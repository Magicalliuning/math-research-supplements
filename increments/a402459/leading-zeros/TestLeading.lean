import PolynomialBound
open PrefixSquare

-- The denominator 4 does not have the half-translation used for larger powers.
example : (3:ℕ)^6 % 16 = 9 ∧ (3:ℕ)^24 % 64 = 33 := by decide
example : degree 0=3 ∧ degree 1=24 ∧ degree 2=768 := by decide
-- A real shift whose input does not need to be a square.
example : Nat.ofDigits 3 (([0,0,1,1,0,0] ++ [1,0,0,0,1,1]).map (·+1)) = 709^2 := by decide
example : missing [1,0,0,0,1,1]=39 ∧ ds 6 39=3 := by decide
example : 6 ≤ limit 1 3 := by
  apply leading (y:=709) (b:=2) [0,0,1,1,0,0] [1,0,0,0] <;> decide
-- Positive carry. T=19683 and A=981.
example : (19683-497)^2 + 1 + 8869 + 19683*981 = 19683^2 ∧
    497^2 / 19683 = 12 ∧ ds 9 981 = 3 := by decide
-- A boundary check for the integer power comparison.
example : (243:ℕ)^3 = 3^15 ∧ 244^3 > 3^15 := by decide
-- Allowing zeros in the shifted word would lose the density property.
example : ¬ Dense 4 (5^2) := by
  intro hd
  have := hd 3 (by decide)
  revert this
  decide
