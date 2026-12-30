import Moments
import Frame9
import TenTie

/- The board is the public witness of the contest recorded in A261177.R1.
   The integer comparisons determine all optimal placements of the
   remaining labels when its composites are fixed. -/
namespace Record10
open Completion DelacorteSparse DelacorteRadialBound PrimeExchange
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
abbrev record : Board 10 := TenTie.contest
theorem value : siteScore record = 593378 := TenTie.two_orbits.1

def allowed (i j : Rest 10) : Prop :=
  i = j ∨ ((i.val.val+1 = 1 ∨ 50 < i.val.val+1) ∧
      (j.val.val+1 = 1 ∨ 50 < j.val.val+1)) ∨ (i.val.val+1=17 ∧ j.val.val+1=41) ∨ (i.val.val+1=41 ∧ j.val.val+1=17)

private def firstData : Array ℤ := #[7337,71909,97091,0,114960,0,118714,0,0,0,116514,0,91008,0,0,0,73020,0,84623,0,0,0,90992,0,0,0,0,0,57519,0,69152,0,0,0,0,0,46905,0,0,0,52636,0,57820,0,0,0,64054,0,0,0,0,0,7337,0,0,0,0,0,7337,0,7337,0,0,0,0,0,7337,0,0,0,7337,0,7337,0,0,0,0,0,7337,0,0,0,7337,0,0,0,0,0,7337,0,0,0,0,0,0,0,7337,0,0,0]
private def secondData : Array ℤ := #[(-7337),(-7325),(-1411),0,(-1392),0,6710,0,0,0,6726,0,6960,0,0,0,(-636),0,7105,0,0,0,7392,0,0,0,0,0,8001,0,7288,0,0,0,0,0,(-105),0,0,0,7684,0,16436,0,0,0,17274,0,0,0,0,0,(-7337),0,0,0,0,0,(-7337),0,(-7337),0,0,0,0,0,(-7337),0,0,0,(-7337),0,(-7337),0,0,0,0,0,(-7337),0,0,0,(-7337),0,0,0,0,0,(-7337),0,0,0,0,0,0,0,(-7337),0,0,0]
private def P (i : Rest 10) := firstData[i.val.val]?.getD 0
private def Q (i : Rest 10) := secondData[i.val.val]?.getD 0
private def rows : Array Row := #[⟨0,0,0,0⟩,⟨49,222,220,3108⟩,⟨64,290,286,4132⟩,⟨0,0,0,0⟩,⟨76,344,344,4944⟩,⟨0,0,0,0⟩,⟨78,348,336,4824⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨80,370,340,4890⟩,⟨0,0,0,0⟩,⟨72,348,336,4524⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨64,256,272,3120⟩,⟨0,0,0,0⟩,⟨72,288,324,3708⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨66,352,286,4246⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨56,224,308,3108⟩,⟨0,0,0,0⟩,⟨60,300,330,3990⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨36,108,252,2088⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨40,80,120,520⟩,⟨0,0,0,0⟩,⟨42,126,84,546⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨46,322,138,2668⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]
private def row (i : Rest 10) : Row := rows[i.val.val]?.getD ⟨0,0,0,0⟩
def w (i j : Rest 10) := evaluate (row i) (record j.val)

private theorem mass_check : ∀ i : Rest 10, coefficients record i = row i := by
  decide +kernel

theorem w_check : edge record = w := by
  funext i j
  rw [edge_eq,mass_check];rfl

private theorem data_check : ExactPrices (edge record) allowed 52 P Q := by
  rw [w_check]
  unfold ExactPrices allowed
  decide +kernel

theorem classify (z : Board 10) (h : restrict z = restrict record) :
    siteScore z ≤ 593378 ∧
    (siteScore z = 593378 ↔ ∀ i : Rest 10, ∃ j : Rest 10, allowed i j ∧ z i.val = record j.val) := by
  simpa only [value] using Completion.maximum data_check z h

end Record10
#check Record10.classify
#print axioms Record10.value
#print axioms Record10.w_check
#print axioms Record10.classify
