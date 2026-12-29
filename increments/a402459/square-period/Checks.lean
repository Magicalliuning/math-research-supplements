import Limit

namespace HalfRepeat

-- Complementary with genuine overlap. Both digits 0 and 1 occur.
example : Mirror 91 0 1 4 := by
  intro i hi
  interval_cases i <;> decide

-- A numerical sum alone does not test complements when trits 2 are allowed.
example : Anti 20 0 2 2 ∧ ¬Mirror 20 0 2 2 := by
  constructor
  · unfold Anti chunk;decide
  · intro hh
    have := hh 0 (by decide)
    exact (by decide : ¬(20/3^(0+0)%3 + 20/3^(2+0)%3=1)) this

-- This arithmetic window has a return strictly between n and 2n.
-- Its lower half already fails at trit 6. No primality test is needed.
set_option exponentiation.threshold 2048 in
def lateX : ℕ := (239*3^696-339)/340
set_option exponentiation.threshold 2048 in
def lateY : ℕ := (339*3^696-239)/340

set_option exponentiation.threshold 2048 in
theorem late_window :
    2*lateY^2+1=2*lateX^2+(3^696)^2 ∧
    2*lateX^2<(3^696)^2 ∧ (3^696)^2≤3*lateX^2 ∧
    340*lateX+339=239*3^696 ∧ 340*lateY+239=339*3^696 ∧
    340^2∣(3^1360-1)*339^2 ∧
    (lateX^2)%729=36 ∧ (lateX^2)/729%3=2 := by
  unfold lateX lateY
  decide

end HalfRepeat
