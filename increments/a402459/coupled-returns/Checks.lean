import Applications

namespace HalfRepeat
open TernaryGap

-- A real window passes one short test and the first five input digits.
-- The trit at index six fails. The chart is signed in the x coordinate.
theorem example_window : SFAWindow 16 4611 6541 ∧ Near 6541 1 4 1 ∧
    4611^2%243=36 ∧ 4611^2/729%3=2 ∧
    340*6541+239=339*3^8 ∧ 340*4611+339=239*3^8 ∧
    4*(-239:ℤ)-340*1= -1296 := by
  unfold SFAWindow Near Side
  decide

-- A zero determinant for small arithmetic data outside the size window.
example : (4:ℤ)*7=3*3^2+1 ∧ Near 7 1 4 1 ∧
    2*((3:ℤ)^2-1^2)=4^2 ∧ 3*((1:ℤ)*3^2+3)^2<4^2*(3^2)^2 := by
  unfold Near Side
  decide

end HalfRepeat
