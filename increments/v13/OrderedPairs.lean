import Axes

namespace V13.Cases

theorem byPairs (P : I → I → Prop)
    (h01 : P 0 1)
    (h02 : P 0 2)
    (h03 : P 0 3)
    (h04 : P 0 4)
    (h05 : P 0 5)
    (h06 : P 0 6)
    (h07 : P 0 7)
    (h12 : P 1 2)
    (h13 : P 1 3)
    (h14 : P 1 4)
    (h15 : P 1 5)
    (h16 : P 1 6)
    (h17 : P 1 7)
    (h23 : P 2 3)
    (h24 : P 2 4)
    (h25 : P 2 5)
    (h26 : P 2 6)
    (h27 : P 2 7)
    (h34 : P 3 4)
    (h35 : P 3 5)
    (h36 : P 3 6)
    (h37 : P 3 7)
    (h45 : P 4 5)
    (h46 : P 4 6)
    (h47 : P 4 7)
    (h56 : P 5 6)
    (h57 : P 5 7)
    (h67 : P 6 7)
    : ∀ i j, i < j → P i j := by
  intro i j lt
  fin_cases i <;> fin_cases j
  · exact ((by decide : ¬(0:I) < 0) lt).elim
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact ((by decide : ¬(1:I) < 0) lt).elim
  · exact ((by decide : ¬(1:I) < 1) lt).elim
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact ((by decide : ¬(2:I) < 0) lt).elim
  · exact ((by decide : ¬(2:I) < 1) lt).elim
  · exact ((by decide : ¬(2:I) < 2) lt).elim
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact ((by decide : ¬(3:I) < 0) lt).elim
  · exact ((by decide : ¬(3:I) < 1) lt).elim
  · exact ((by decide : ¬(3:I) < 2) lt).elim
  · exact ((by decide : ¬(3:I) < 3) lt).elim
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact ((by decide : ¬(4:I) < 0) lt).elim
  · exact ((by decide : ¬(4:I) < 1) lt).elim
  · exact ((by decide : ¬(4:I) < 2) lt).elim
  · exact ((by decide : ¬(4:I) < 3) lt).elim
  · exact ((by decide : ¬(4:I) < 4) lt).elim
  · exact h45
  · exact h46
  · exact h47
  · exact ((by decide : ¬(5:I) < 0) lt).elim
  · exact ((by decide : ¬(5:I) < 1) lt).elim
  · exact ((by decide : ¬(5:I) < 2) lt).elim
  · exact ((by decide : ¬(5:I) < 3) lt).elim
  · exact ((by decide : ¬(5:I) < 4) lt).elim
  · exact ((by decide : ¬(5:I) < 5) lt).elim
  · exact h56
  · exact h57
  · exact ((by decide : ¬(6:I) < 0) lt).elim
  · exact ((by decide : ¬(6:I) < 1) lt).elim
  · exact ((by decide : ¬(6:I) < 2) lt).elim
  · exact ((by decide : ¬(6:I) < 3) lt).elim
  · exact ((by decide : ¬(6:I) < 4) lt).elim
  · exact ((by decide : ¬(6:I) < 5) lt).elim
  · exact ((by decide : ¬(6:I) < 6) lt).elim
  · exact h67
  · exact ((by decide : ¬(7:I) < 0) lt).elim
  · exact ((by decide : ¬(7:I) < 1) lt).elim
  · exact ((by decide : ¬(7:I) < 2) lt).elim
  · exact ((by decide : ¬(7:I) < 3) lt).elim
  · exact ((by decide : ¬(7:I) < 4) lt).elim
  · exact ((by decide : ¬(7:I) < 5) lt).elim
  · exact ((by decide : ¬(7:I) < 6) lt).elim
  · exact ((by decide : ¬(7:I) < 7) lt).elim

end V13.Cases
