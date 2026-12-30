import Connect
namespace Lens
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- First existing sampled box, corner (67,72). The eight integer
coefficients are line 3 of cases.txt in the previous release. -/
def crossCheck : Bool :=
  let e := edge 36 12 13 (-1250) (-1250) 333 false 67 72
  decide (e.p = 215760 ∧ e.q = 296320 ∧ e.r = 143988 ∧
          e.g = 2859406 ∧ e.h = -2858705 ∧ e.i = 432396 ∧
          e.j = 633683 ∧ e.k = 456)

theorem priorCorner : crossCheck = true := by decide +kernel

/-- Check the same row's two rationally rounded rewards against the
original outward rewards. -/
theorem priorReward :
    reward 36 32 (-1250) ((plan 0).test false false) 13 72 24 ≤ 2055347 ∧
    reward 36 32 (-1250) ((plan 0).test false false) 13 72 25 ≤ 2122381 := by
  decide +kernel

end Lens
