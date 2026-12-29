import Cert40

/-!
# Sanity checks and concrete witnesses for `local-blocks` (`r = 40`)
-/

namespace LocalBlocks

open DenseSquare SharpFour MultiBlocks

/-- Check exact integer certificate constants beat `8/7`, `23/20`, and `15/13` (and binary doubles). -/
example : 7 * 1499796 > 8 * 1297760 := by decide
example : 20 * 1499796 > 23 * 1297760 := by decide
example : 13 * 1499796 > 15 * 1297760 := by decide
example : 13 * 2999592 > 30 * 1297760 := by decide

/-- Check `dense_local40_pure_15_13` on a concrete dense ternary square: `y = 2`, `y^2 = 4 = (11)_3`, `L = 2`. -/
example : 15 * 2 ≤ 13 * (wt ((2 + 1) / 2) 2) ^ 2 + 46325 :=
  dense_local40_pure_15_13 (L := 2) (y := 2) (by decide) (by decide)

/-- Check `dense_local40_binary_pure_30_13` on `y = 1`, `y^2 = 1 = (1)_3`, `L = 1`. -/
example : 30 * 1 ≤ 13 * (wt ((1 + 1) / 2) 1) ^ 2 + 51347 :=
  dense_local40_binary_pure_30_13 (L := 1) (y := 1) (by decide) (by decide) (by decide)

end LocalBlocks
