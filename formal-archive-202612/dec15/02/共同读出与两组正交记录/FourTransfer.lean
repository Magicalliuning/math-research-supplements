import Mathlib
namespace FourTransfer

def sg (i : Bool) : ℤ := if i then -1 else 1

theorem label (g p h q i j k l : Bool) :
    sg ((p && h) ^^ (q && g)) *
    sg (((p ^^ j) && (h ^^ k)) ^^ ((q ^^ l) && (g ^^ i))) =
    sg ((j && k) ^^ (i && l)) * sg ((p && k) ^^ (g && l)) *
       sg ((q && i) ^^ (h && j)) := by
  cases g <;> cases p <;> cases h <;> cases q <;>
    cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem readout (t A B C F G H J D : ℝ) :
    let m := (2-t-t^2)/4
    A+B+F-t*(C+G+H+J)-m*(A+B+2*C)+D =
      (m+t/2)*(A+B-2*C)+(t^2/2)*(A+B)+F-t*(G+H+J)+D := by
  dsimp
  ring

#print axioms label
#print axioms readout
end FourTransfer
