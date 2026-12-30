import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace YangMillsPivotColors

def step (b : Bool) : ZMod 12 := if b then 1 else -1
def mark (x : ZMod 12) (i : Fin 4) : ℕ := if x=3*(i.val : ZMod 12) then 1 else 0

/- On the periodic even lattice the distance-to-zero along an axis changes
by a sign. These are all four possible signs on the bottom and left sides. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem face_sparse : ∀ (x : ZMod 12) (i j : Fin 4) (s t : Bool), i ≠ j →
    mark x i + mark (x+step t) i + mark x j + mark (x+step s) j ≤ 1 := by decide

set_option maxRecDepth 10000 in
theorem run_hits : ∀ (x : ZMod 12) (i : Fin 4) (s : Bool),
    ∃ k : Fin 12, mark (x+(k.val : ZMod 12)*step s) i = 1 := by decide

theorem three_runs (a b c : ℕ) :
    (a+b+c)/12 ≤ a/12+b/12+c/12+2 := by omega

end YangMillsPivotColors
