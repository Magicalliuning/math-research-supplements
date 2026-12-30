import BernsteinCoreExt
import PrefixesSixK1Entries
import PrefixesSixK1Corners0
import PrefixesSixK1Corners1
import PrefixesSixK1Sq00
import PrefixesSixK1Sq01
import PrefixesSixK1Sq02
import PrefixesSixK1Sq03
import PrefixesSixK1Sq04
import PrefixesSixK1Sq05
import PrefixesSixK1Sq06
import PrefixesSixK1Sq07
import PrefixesSixK1Sq08
import PrefixesSixK1Sq09
import PrefixesSixK1Sq10
import PrefixesSixK1Sq11
import PrefixesSixK1Sq12
import PrefixesSixK1Sq13
import PrefixesSixK1Sq14
import PrefixesSixK1Sq15
import PrefixesSixK1Sq16
import PrefixesSixK1Sq17
import PrefixesSixK1Sq18
import PrefixesSixK1Sq19
import PrefixesSixK1Sq20
import PrefixesSixK1Sq21
import PrefixesSixK1Sq22
import PrefixesSixK1Sq23
import PrefixesSixK1Sq24
import PrefixesSixK1Sq25
import PrefixesSixK1Sq26
import PrefixesSixK1Sq27
import PrefixesSixK1Sq28
import PrefixesSixK1Sq29
import PrefixesSixK1Sq30
import PrefixesSixK1Sq31
import PrefixesSixK1Sq32
import PrefixesSixK1Sq33
import PrefixesSixK1Sq34
import PrefixesSixK1Sq35
import PrefixesSixK1Sq36
import PrefixesSixK1Sq37
import PrefixesSixK1Sq38
import PrefixesSixK1Sq39
import PrefixesSixK1Sq40
import PrefixesSixK1Sq41
import PrefixesSixK1Sq42
import PrefixesSixK1Sq43
import PrefixesSixK1Sq44
import PrefixesSixK1Sq45
import PrefixesSixK1Sq46
import PrefixesSixK1Sq47
import PrefixesSixK1Sq48
import PrefixesSixK1Sq49
import PrefixesSixK1Sq50
import PrefixesSixK1Sq51
import PrefixesSixK1Sq52
import PrefixesSixK1Sq53
import PrefixesSixK1Sq54
import PrefixesSixK1Sq55
import PrefixesSixK1Sq56
import PrefixesSixK1Sq57
import PrefixesSixK1Sq58
import PrefixesSixK1Sq59
import PrefixesSixK1Sq60
import PrefixesSixK1Sq61

namespace Qutrit.PrefixesSixK1All
open Qutrit.BernsteinCore
open Qutrit.PrefixesSixK1

def neededCell (i j : Nat) : Bool :=
  Nat.ble j i && Nat.ble (180 * 64 * 64) (820 * ((i + 1) * (i + 1) + (j + 1) * (j + 1))) &&
  Nat.ble (333 * (i * i + j * j)) (667 * 64 * 64)

def cells : List (Nat × Nat × Nat) :=
  [(20, 16, 4), (20, 20, 4), (24, 8, 4), (24, 12, 4), (24, 16, 4), (24, 20, 4), (24, 24, 8), (28, 0, 4), (28, 4, 4), (28, 8, 4), (28, 12, 4), (28, 16, 4), (28, 20, 4), (32, 0, 4), (32, 4, 4), (32, 8, 4), (32, 12, 4), (32, 16, 4), (32, 20, 4), (32, 24, 8), (32, 32, 16), (36, 0, 4), (36, 4, 4), (36, 8, 4), (36, 12, 4), (36, 16, 4), (36, 20, 4), (40, 0, 4), (40, 4, 4), (40, 8, 4), (40, 12, 4), (40, 16, 4), (40, 20, 4), (40, 24, 8), (44, 0, 4), (44, 4, 4), (44, 8, 4), (44, 12, 4), (44, 16, 4), (44, 20, 4), (48, 0, 4), (48, 4, 4), (48, 8, 4), (48, 12, 4), (48, 16, 8), (48, 24, 8), (48, 32, 8), (48, 40, 8), (48, 48, 16), (52, 0, 4), (52, 4, 4), (52, 8, 4), (52, 12, 4), (56, 0, 4), (56, 4, 4), (56, 8, 8), (56, 16, 8), (56, 24, 8), (56, 32, 8), (56, 40, 8), (60, 0, 4), (60, 4, 4)]

def coveredByCells (i j : Nat) : Bool :=
  cells.any fun (a, c, h) => Nat.ble a i && Nat.blt i (a + h) && Nat.ble c j && Nat.blt j (c + h)

def allNeededCovered : Bool :=
  (listRange 64).all fun i => (listRange 64).all fun j =>
    if neededCell i j then coveredByCells i j else true

theorem grid_covered : allNeededCovered = true := Eq.refl _

theorem all_squares_ok :
    ∀ cell ∈ cells, ∃ r00 r01 r10 r11,
      isValidCornerSix 2350 r00 = true ∧ isValidCornerSix 2350 r01 = true ∧
      isValidCornerSix 2350 r10 = true ∧ isValidCornerSix 2350 r11 = true ∧
      SquareOK cell.1 cell.2.1 cell.2.2 r00 r01 r10 r11 := by
  intro cell hmem
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨r_20_16, r_20_20, r_24_16, r_24_20, hr_20_16, hr_20_20, hr_24_16, hr_24_20, Sq00.sq_ok⟩
  · exact ⟨r_20_20, r_20_24, r_24_20, r_24_24, hr_20_20, hr_20_24, hr_24_20, hr_24_24, Sq01.sq_ok⟩
  · exact ⟨r_24_8, r_24_12, r_28_8, r_28_12, hr_24_8, hr_24_12, hr_28_8, hr_28_12, Sq02.sq_ok⟩
  · exact ⟨r_24_12, r_24_16, r_28_12, r_28_16, hr_24_12, hr_24_16, hr_28_12, hr_28_16, Sq03.sq_ok⟩
  · exact ⟨r_24_16, r_24_20, r_28_16, r_28_20, hr_24_16, hr_24_20, hr_28_16, hr_28_20, Sq04.sq_ok⟩
  · exact ⟨r_24_20, r_24_24, r_28_20, r_28_24, hr_24_20, hr_24_24, hr_28_20, hr_28_24, Sq05.sq_ok⟩
  · exact ⟨r_24_24, r_24_32, r_32_24, r_32_32, hr_24_24, hr_24_32, hr_32_24, hr_32_32, Sq06.sq_ok⟩
  · exact ⟨r_28_0, r_28_4, r_32_0, r_32_4, hr_28_0, hr_28_4, hr_32_0, hr_32_4, Sq07.sq_ok⟩
  · exact ⟨r_28_4, r_28_8, r_32_4, r_32_8, hr_28_4, hr_28_8, hr_32_4, hr_32_8, Sq08.sq_ok⟩
  · exact ⟨r_28_8, r_28_12, r_32_8, r_32_12, hr_28_8, hr_28_12, hr_32_8, hr_32_12, Sq09.sq_ok⟩
  · exact ⟨r_28_12, r_28_16, r_32_12, r_32_16, hr_28_12, hr_28_16, hr_32_12, hr_32_16, Sq10.sq_ok⟩
  · exact ⟨r_28_16, r_28_20, r_32_16, r_32_20, hr_28_16, hr_28_20, hr_32_16, hr_32_20, Sq11.sq_ok⟩
  · exact ⟨r_28_20, r_28_24, r_32_20, r_32_24, hr_28_20, hr_28_24, hr_32_20, hr_32_24, Sq12.sq_ok⟩
  · exact ⟨r_32_0, r_32_4, r_36_0, r_36_4, hr_32_0, hr_32_4, hr_36_0, hr_36_4, Sq13.sq_ok⟩
  · exact ⟨r_32_4, r_32_8, r_36_4, r_36_8, hr_32_4, hr_32_8, hr_36_4, hr_36_8, Sq14.sq_ok⟩
  · exact ⟨r_32_8, r_32_12, r_36_8, r_36_12, hr_32_8, hr_32_12, hr_36_8, hr_36_12, Sq15.sq_ok⟩
  · exact ⟨r_32_12, r_32_16, r_36_12, r_36_16, hr_32_12, hr_32_16, hr_36_12, hr_36_16, Sq16.sq_ok⟩
  · exact ⟨r_32_16, r_32_20, r_36_16, r_36_20, hr_32_16, hr_32_20, hr_36_16, hr_36_20, Sq17.sq_ok⟩
  · exact ⟨r_32_20, r_32_24, r_36_20, r_36_24, hr_32_20, hr_32_24, hr_36_20, hr_36_24, Sq18.sq_ok⟩
  · exact ⟨r_32_24, r_32_32, r_40_24, r_40_32, hr_32_24, hr_32_32, hr_40_24, hr_40_32, Sq19.sq_ok⟩
  · exact ⟨r_32_32, r_32_48, r_48_32, r_48_48, hr_32_32, hr_32_48, hr_48_32, hr_48_48, Sq20.sq_ok⟩
  · exact ⟨r_36_0, r_36_4, r_40_0, r_40_4, hr_36_0, hr_36_4, hr_40_0, hr_40_4, Sq21.sq_ok⟩
  · exact ⟨r_36_4, r_36_8, r_40_4, r_40_8, hr_36_4, hr_36_8, hr_40_4, hr_40_8, Sq22.sq_ok⟩
  · exact ⟨r_36_8, r_36_12, r_40_8, r_40_12, hr_36_8, hr_36_12, hr_40_8, hr_40_12, Sq23.sq_ok⟩
  · exact ⟨r_36_12, r_36_16, r_40_12, r_40_16, hr_36_12, hr_36_16, hr_40_12, hr_40_16, Sq24.sq_ok⟩
  · exact ⟨r_36_16, r_36_20, r_40_16, r_40_20, hr_36_16, hr_36_20, hr_40_16, hr_40_20, Sq25.sq_ok⟩
  · exact ⟨r_36_20, r_36_24, r_40_20, r_40_24, hr_36_20, hr_36_24, hr_40_20, hr_40_24, Sq26.sq_ok⟩
  · exact ⟨r_40_0, r_40_4, r_44_0, r_44_4, hr_40_0, hr_40_4, hr_44_0, hr_44_4, Sq27.sq_ok⟩
  · exact ⟨r_40_4, r_40_8, r_44_4, r_44_8, hr_40_4, hr_40_8, hr_44_4, hr_44_8, Sq28.sq_ok⟩
  · exact ⟨r_40_8, r_40_12, r_44_8, r_44_12, hr_40_8, hr_40_12, hr_44_8, hr_44_12, Sq29.sq_ok⟩
  · exact ⟨r_40_12, r_40_16, r_44_12, r_44_16, hr_40_12, hr_40_16, hr_44_12, hr_44_16, Sq30.sq_ok⟩
  · exact ⟨r_40_16, r_40_20, r_44_16, r_44_20, hr_40_16, hr_40_20, hr_44_16, hr_44_20, Sq31.sq_ok⟩
  · exact ⟨r_40_20, r_40_24, r_44_20, r_44_24, hr_40_20, hr_40_24, hr_44_20, hr_44_24, Sq32.sq_ok⟩
  · exact ⟨r_40_24, r_40_32, r_48_24, r_48_32, hr_40_24, hr_40_32, hr_48_24, hr_48_32, Sq33.sq_ok⟩
  · exact ⟨r_44_0, r_44_4, r_48_0, r_48_4, hr_44_0, hr_44_4, hr_48_0, hr_48_4, Sq34.sq_ok⟩
  · exact ⟨r_44_4, r_44_8, r_48_4, r_48_8, hr_44_4, hr_44_8, hr_48_4, hr_48_8, Sq35.sq_ok⟩
  · exact ⟨r_44_8, r_44_12, r_48_8, r_48_12, hr_44_8, hr_44_12, hr_48_8, hr_48_12, Sq36.sq_ok⟩
  · exact ⟨r_44_12, r_44_16, r_48_12, r_48_16, hr_44_12, hr_44_16, hr_48_12, hr_48_16, Sq37.sq_ok⟩
  · exact ⟨r_44_16, r_44_20, r_48_16, r_48_20, hr_44_16, hr_44_20, hr_48_16, hr_48_20, Sq38.sq_ok⟩
  · exact ⟨r_44_20, r_44_24, r_48_20, r_48_24, hr_44_20, hr_44_24, hr_48_20, hr_48_24, Sq39.sq_ok⟩
  · exact ⟨r_48_0, r_48_4, r_52_0, r_52_4, hr_48_0, hr_48_4, hr_52_0, hr_52_4, Sq40.sq_ok⟩
  · exact ⟨r_48_4, r_48_8, r_52_4, r_52_8, hr_48_4, hr_48_8, hr_52_4, hr_52_8, Sq41.sq_ok⟩
  · exact ⟨r_48_8, r_48_12, r_52_8, r_52_12, hr_48_8, hr_48_12, hr_52_8, hr_52_12, Sq42.sq_ok⟩
  · exact ⟨r_48_12, r_48_16, r_52_12, r_52_16, hr_48_12, hr_48_16, hr_52_12, hr_52_16, Sq43.sq_ok⟩
  · exact ⟨r_48_16, r_48_24, r_56_16, r_56_24, hr_48_16, hr_48_24, hr_56_16, hr_56_24, Sq44.sq_ok⟩
  · exact ⟨r_48_24, r_48_32, r_56_24, r_56_32, hr_48_24, hr_48_32, hr_56_24, hr_56_32, Sq45.sq_ok⟩
  · exact ⟨r_48_32, r_48_40, r_56_32, r_56_40, hr_48_32, hr_48_40, hr_56_32, hr_56_40, Sq46.sq_ok⟩
  · exact ⟨r_48_40, r_48_48, r_56_40, r_56_48, hr_48_40, hr_48_48, hr_56_40, hr_56_48, Sq47.sq_ok⟩
  · exact ⟨r_48_48, r_48_64, r_64_48, r_64_64, hr_48_48, hr_48_64, hr_64_48, hr_64_64, Sq48.sq_ok⟩
  · exact ⟨r_52_0, r_52_4, r_56_0, r_56_4, hr_52_0, hr_52_4, hr_56_0, hr_56_4, Sq49.sq_ok⟩
  · exact ⟨r_52_4, r_52_8, r_56_4, r_56_8, hr_52_4, hr_52_8, hr_56_4, hr_56_8, Sq50.sq_ok⟩
  · exact ⟨r_52_8, r_52_12, r_56_8, r_56_12, hr_52_8, hr_52_12, hr_56_8, hr_56_12, Sq51.sq_ok⟩
  · exact ⟨r_52_12, r_52_16, r_56_12, r_56_16, hr_52_12, hr_52_16, hr_56_12, hr_56_16, Sq52.sq_ok⟩
  · exact ⟨r_56_0, r_56_4, r_60_0, r_60_4, hr_56_0, hr_56_4, hr_60_0, hr_60_4, Sq53.sq_ok⟩
  · exact ⟨r_56_4, r_56_8, r_60_4, r_60_8, hr_56_4, hr_56_8, hr_60_4, hr_60_8, Sq54.sq_ok⟩
  · exact ⟨r_56_8, r_56_16, r_64_8, r_64_16, hr_56_8, hr_56_16, hr_64_8, hr_64_16, Sq55.sq_ok⟩
  · exact ⟨r_56_16, r_56_24, r_64_16, r_64_24, hr_56_16, hr_56_24, hr_64_16, hr_64_24, Sq56.sq_ok⟩
  · exact ⟨r_56_24, r_56_32, r_64_24, r_64_32, hr_56_24, hr_56_32, hr_64_24, hr_64_32, Sq57.sq_ok⟩
  · exact ⟨r_56_32, r_56_40, r_64_32, r_64_40, hr_56_32, hr_56_40, hr_64_32, hr_64_40, Sq58.sq_ok⟩
  · exact ⟨r_56_40, r_56_48, r_64_40, r_64_48, hr_56_40, hr_56_48, hr_64_40, hr_64_48, Sq59.sq_ok⟩
  · exact ⟨r_60_0, r_60_4, r_64_0, r_64_4, hr_60_0, hr_60_4, hr_64_0, hr_64_4, Sq60.sq_ok⟩
  · exact ⟨r_60_4, r_60_8, r_64_4, r_64_8, hr_60_4, hr_60_8, hr_64_4, hr_64_8, Sq61.sq_ok⟩

#print axioms grid_covered
#print axioms all_squares_ok
end Qutrit.PrefixesSixK1All
