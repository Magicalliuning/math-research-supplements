import Profile13
import ShortRect

/-! Explicit planar exits that cost a positive amount at every
horizontal centroid consistent with the volume certificate. -/
namespace V13.Screen.Profile
open V13.ShortFan

def D : ℤ := 160000000000000000

def dx (i j : Idx) := (pts i).1-(pts j).1
def dy (i j : Idx) := (pts i).2-(pts j).2
def offset (i j : Idx) := (pts i).1*dx i j+(pts i).2*dy i j
def q (i j : Idx) (p : IP) := offset i j - p.1*dx i j - p.2*dy i j

def trap (s : Bool) (i : Idx) : Bool :=
  if s then decide (7 ≤ i.val ∧ i.val ≤ 11) else decide (2 ≤ i.val ∧ i.val ≤ 6)

def rect (s : Bool) : Rect :=
  if s then ⟨B,Q,0,Q⟩ else ⟨B,Q,-Q,0⟩

def pass (s : Bool) (i j : Idx) :=
  (rect s).check (fun x y =>
    decide (0 ≤ (offset i j-D)+(-dx i j)*x+(-dy i j)*y))

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem traps : ∀ s i j, trap s i = true → trap s j = false → pass s i j = true :=
  by decide +kernel

theorem atFront : ∀ j : Idx, j ≠ 0 → ∃ k, ∀ t,
    4*D ≤ 3*q 0 j (pts t)+q 0 j (pts k) := by decide +kernel

theorem size : ∀ i, (pts i).1 ≤ Q ∧ -Q ≤ (pts i).2 ∧ (pts i).2 ≤ Q := by decide +kernel

noncomputable section

def lossAt (i j : Idx) (x y : ℝ) :=
  ((pts i).1-x)*dx i j+((pts i).2-y)*dy i j

theorem exitCost {s : Bool} {i j : Idx} {x y : ℝ}
    (inside : trap s i = true) (outside : trap s j = false)
    (mem : (rect s).has x y) : (D:ℝ) ≤ lossAt i j x y := by
  have a := integerTest mem (a:=offset i j-D) (b:=-dx i j) (c:=-dy i j)
    (traps s i j inside outside)
  unfold offset at a
  unfold lossAt
  unfold dx dy at *
  push_cast at *
  linarith only [a]

theorem valueI (i j t : Idx) :
    (q i j (pts t):ℝ) = lossAt i j (pts t).1 (pts t).2 := by
  unfold q offset lossAt dx dy
  push_cast
  ring

theorem front (j : Idx) (n : j ≠ 0) : ∃ k, ∀ t,
    4*(D:ℝ) ≤ 3*lossAt 0 j (pts t).1 (pts t).2 + lossAt 0 j (pts k).1 (pts k).2 := by
  obtain ⟨k,h⟩ := atFront j n
  refine ⟨k,fun t => ?_⟩
  rw [← valueI,← valueI]
  exact_mod_cast h t

end
end V13.Screen.Profile
#print axioms V13.Screen.Profile.exitCost
#print axioms V13.Screen.Profile.front
