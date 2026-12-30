import Carry

namespace HalfRepeat

-- This arithmetic example has a genuine half return. Its input already
-- fails at trit 3, so it is not a solution.
def sampleX : ℕ := 109799722634610815686319302602875056070134203635675211379352177544837067384021332716488134755767503097949242686
def sampleY : ℕ := 159731847080976755070353138589333318227318203432873219338407924177756012180467228801016381651661773648292749800

set_option exponentiation.threshold 512 in
example : SFAWindow 462 sampleX sampleY := by
  unfold SFAWindow sampleX sampleY
  decide
example : Returns 231 sampleX sampleY := by
  unfold Returns sampleX sampleY
  left
  decide
example : (sampleY-sampleX)*23+7=7*3^231 ∧ sampleX^2/27%3=2 ∧
    sampleX^2%27=9 := by unfold sampleX sampleY; decide
-- A repeated short block is allowed in the arithmetic example.
example : chunk (sampleX^2) 0 2=chunk (sampleX^2) 12 2 := by
  unfold chunk sampleX
  decide
-- The word 1100 in display order has the cyclic block 110 at offset 1.
example : circle 4 36 1 3=12 ∧ circle 4 36 3 3=1 := by unfold circle chunk;decide
-- Coincident starts cannot be used as an obstruction.
example : circle 4 36 0 4 = circle 4 36 4 4 := by unfold circle chunk;decide

end HalfRepeat
