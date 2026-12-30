import WordResult

open ChordABC

-- Two distinct arithmetic windows of the same length. Digit legality is
-- unnecessary in the general theorem. Their determinant is 9 times a unit.
example : Window 24 337461 505069 ∧ Window 24 334767 503273 := by
  constructor <;> constructor <;> decide
example : (337461:ℤ)*503273-334767*505069=754575930 ∧
    (754575930:ℤ)%9=0 ∧ (754575930:ℤ)%27≠0 := by decide
example : 2016010 * 282431552490 = 754575930^2 ∧
    282431552490+1=2016010+3^24 ∧ 81∣282431552490 ∧ 81∣(2016010-1) := by decide
-- A reflected window with equal shifted roots puts the square power
-- in the first factor instead. Here A=18 and B=98.
example : Window 4 3 7 ∧ Window 4 (-3) 7 := by
  constructor <;> constructor <;> decide
example : (7:ℤ)*7-3*(-3)-(3^4-1)/2=18 ∧ (7:ℤ)*7-3*(-3)+(3^4-1)/2=98 ∧
    (18:ℕ)*98=42^2 ∧ 3^2∣(98+1:ℕ) := by decide
-- Identical roots always have zero determinant. Signs matter if the shifted
-- root is allowed to be negative.
example : (3:ℤ)*(-7)-(-3)*7=0 ∧ ¬ (0<(-7:ℤ)) := by decide
-- The bare four-term radical majorant gives no height saving for the square case.
example : max (2*6541^2) (3^16) ≤ 6*4611*6541 :=
  raw_height (by decide) (by decide) (by decide)
