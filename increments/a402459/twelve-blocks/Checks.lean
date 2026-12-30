import TwelveCert

/-!
# Sanity checks and concrete witnesses for `twelve-blocks`
-/

namespace TwelveBlocks

open DenseSquare SharpFour MultiBlocks

/-- Check exact integer certificate constants beat `21 / 19 ≈ 1.105263` and `11 / 10 = 1.1`. -/
example : 19 * 49983 > 21 * 45208 := by decide
example : 10 * 49983 > 11 * 45208 := by decide
example : 19 * 99966 > 42 * 45208 := by decide

/-- Check `symT12` exact maximum `11302` is tight on the worst-case triple. -/
example : ∀ i j l : Fin 12, i ≤ j → j ≤ l → symT12 i j l ≤ 11302 := by decide

/-- Check `dense_twelve_pure` on a concrete dense ternary square: `y = 2`, `y^2 = 4 = (11)_3`, `L = 2`. -/
example : 11 * 2 ≤ 10 * (wt ((2 + 1) / 2) 2) ^ 2 + 8895 :=
  dense_twelve_pure (L := 2) (y := 2) (by decide) (by decide)

/-- Check `dense_twelve_binary_pure` on `y = 1`, `y^2 = 1 = (1)_3`, `L = 1`. -/
example : 11 * 1 ≤ 5 * (wt ((1 + 1) / 2) 1) ^ 2 + 5004 :=
  dense_twelve_binary_pure (L := 1) (y := 1) (by decide) (by decide) (by decide)

end TwelveBlocks
