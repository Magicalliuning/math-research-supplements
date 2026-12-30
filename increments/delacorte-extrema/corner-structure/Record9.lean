import Moments
import Frame9

/- The board is the public witness of the contest recorded in A261177.R1.
   The integer comparisons determine all optimal placements of the
   remaining labels when its composites are fixed. -/
namespace Record9
open Completion DelacorteSparse DelacorteRadialBound PrimeExchange
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private def forward : Array (Fin 81) := #[22,38,47,43,23,52,33,28,46,19,20,75,56,65,36,35,59,26,21,64,44,25,42,54,37,15,4,62,57,73,29,76,70,34,10,0,67,55,2,17,30,1,39,77,6,66,50,7,51,5,14,27,32,63,69,18,68,24,31,8,48,60,74,3,61,9,41,45,12,71,58,80,49,13,78,16,11,79,40,72,53]
private def backward : Array (Fin 81) := #[35,41,38,63,26,49,44,47,59,65,34,76,68,73,50,25,75,39,55,9,10,18,0,4,57,21,17,51,7,30,40,58,52,6,33,15,14,24,1,42,78,66,22,3,20,67,8,2,60,72,46,48,5,80,23,37,12,28,70,16,61,64,27,53,19,13,45,36,56,54,32,69,79,29,62,11,31,43,74,77,71]
private def direct (i : Fin 81) := forward[i.val]?.getD 0
private def reverse (i : Fin 81) := backward[i.val]?.getD 0
def record : Board 9 :=
  let f : Equiv.Perm (Fin 81) :=
    ⟨direct,reverse,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
  f.trans (finProdFinEquiv (m:=9) (n:=9)).symm
theorem value : siteScore record = 298864 := by
  rw [unordered,show GridR1.score record = 298864 from by decide +kernel];rfl

def allowed (i j : Rest 9) : Prop :=
  i = j ∨ ((i.val.val+1 = 1 ∨ 40 < i.val.val+1) ∧
      (j.val.val+1 = 1 ∨ 40 < j.val.val+1))

private def firstData : Array ℤ := #[2596,43027,61000,0,71074,0,64618,0,0,0,66508,0,70115,0,0,0,47993,0,54144,0,0,0,38278,0,0,0,0,0,32579,0,34091,0,0,0,0,0,45817,0,0,0,2596,0,2596,0,0,0,2596,0,0,0,0,0,2596,0,0,0,0,0,2596,0,2596,0,0,0,0,0,2596,0,0,0,2596,0,2596,0,0,0,0,0,2596,0,0]
private def secondData : Array ℤ := #[(-2596),(-2455),(-280),0,(-234),0,242,0,0,0,10312,0,9373,0,0,0,(-889),0,504,0,0,0,(-1846),0,0,0,0,0,(-379),0,409,0,0,0,0,0,13799,0,0,0,(-2596),0,(-2596),0,0,0,(-2596),0,0,0,0,0,(-2596),0,0,0,0,0,(-2596),0,(-2596),0,0,0,0,0,(-2596),0,0,0,(-2596),0,(-2596),0,0,0,0,0,(-2596),0,0]
private def P (i : Rest 9) := firstData[i.val.val]?.getD 0
private def Q (i : Rest 9) := secondData[i.val.val]?.getD 0
private def rows : Array Row := #[⟨0,0,0,0⟩,⟨39,156,158,1982⟩,⟨52,206,214,2728⟩,⟨0,0,0,0⟩,⟨60,252,236,3168⟩,⟨0,0,0,0⟩,⟨60,246,228,2922⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨60,260,270,3310⟩,⟨0,0,0,0⟩,⟨60,216,264,2976⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨48,144,192,1744⟩,⟨0,0,0,0⟩,⟨54,252,234,2898⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨44,176,132,1496⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨28,56,168,1120⟩,⟨0,0,0,0⟩,⟨30,180,180,2160⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨36,36,144,612⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def row (i : Rest 9) : Row := rows[i.val.val]?.getD ⟨0,0,0,0⟩
def w (i j : Rest 9) := evaluate (row i) (record j.val)

private theorem mass_check : ∀ i : Rest 9, coefficients record i = row i := by
  decide +kernel

theorem w_check : edge record = w := by
  funext i j
  rw [edge_eq,mass_check];rfl

private theorem data_check : ExactPrices (edge record) allowed 46 P Q := by
  rw [w_check]
  unfold ExactPrices allowed
  decide +kernel

theorem classify (z : Board 9) (h : restrict z = restrict record) :
    siteScore z ≤ 298864 ∧
    (siteScore z = 298864 ↔ ∀ i : Rest 9, ∃ j : Rest 9, allowed i j ∧ z i.val = record j.val) := by
  simpa only [value] using Completion.maximum data_check z h

def i29 : Rest 9 := ⟨28,by decide⟩
private def potential29 : Array ℤ := #[(-35),(-35),8,0,33,0,45,0,0,0,275,0,228,0,0,0,0,0,55,0,0,0,1,0,0,0,0,0,0,0,55,0,0,0,0,0,360,0,0,0,(-35),0,(-35),0,0,0,(-35),0,0,0,0,0,(-35),0,0,0,0,0,(-35),0,(-35),0,0,0,0,0,(-35),0,0,0,(-35),0,(-35),0,0,0,0,0,(-35),0,0]
def ret29 (i : Rest 9) := potential29[i.val.val]?.getD 0

theorem charge29 (f : Equiv.Perm (Rest 9)) :
    w i29 i29 - w i29 (f i29) + ret29 (f i29) ≤ ∑ j, (w j j - w j (f j)) :=
  Completion.return_cost w ret29 f i29 (by decide +kernel) (by decide +kernel)

def i31 : Rest 9 := ⟨30,by decide⟩
private def potential31 : Array ℤ := #[(-39),(-39),8,0,29,0,41,0,0,0,220,0,236,0,0,0,8,0,22,0,0,0,(-3),0,0,0,0,0,8,0,0,0,0,0,0,0,357,0,0,0,(-39),0,(-39),0,0,0,(-39),0,0,0,0,0,(-39),0,0,0,0,0,(-39),0,(-39),0,0,0,0,0,(-39),0,0,0,(-39),0,(-39),0,0,0,0,0,(-39),0,0]
def ret31 (i : Rest 9) := potential31[i.val.val]?.getD 0

theorem charge31 (f : Equiv.Perm (Rest 9)) :
    w i31 i31 - w i31 (f i31) + ret31 (f i31) ≤ ∑ j, (w j j - w j (f j)) :=
  Completion.return_cost w ret31 f i31 (by decide +kernel) (by decide +kernel)

end Record9
#check Record9.classify
#print axioms Record9.value
#print axioms Record9.w_check
#print axioms Record9.classify
