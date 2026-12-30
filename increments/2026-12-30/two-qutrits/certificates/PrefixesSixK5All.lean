import BernsteinCoreExt
import PrefixesSixK5Entries
import PrefixesSixK5Corners0
import PrefixesSixK5Corners1
import PrefixesSixK5Sq00
import PrefixesSixK5Sq01
import PrefixesSixK5Sq02
import PrefixesSixK5Sq03
import PrefixesSixK5Sq04
import PrefixesSixK5Sq05
import PrefixesSixK5Sq06
import PrefixesSixK5Sq07
import PrefixesSixK5Sq08
import PrefixesSixK5Sq09
import PrefixesSixK5Sq10
import PrefixesSixK5Sq11
import PrefixesSixK5Sq12
import PrefixesSixK5Sq13
import PrefixesSixK5Sq14
import PrefixesSixK5Sq15
import PrefixesSixK5Sq16
import PrefixesSixK5Sq17
import PrefixesSixK5Sq18
import PrefixesSixK5Sq19
import PrefixesSixK5Sq20
import PrefixesSixK5Sq21
import PrefixesSixK5Sq22
import PrefixesSixK5Sq23
import PrefixesSixK5Sq24
import PrefixesSixK5Sq25
import PrefixesSixK5Sq26
import PrefixesSixK5Sq27
import PrefixesSixK5Sq28
import PrefixesSixK5Sq29
import PrefixesSixK5Sq30
import PrefixesSixK5Sq31
import PrefixesSixK5Sq32
import PrefixesSixK5Sq33
import PrefixesSixK5Sq34
import PrefixesSixK5Sq35
import PrefixesSixK5Sq36
import PrefixesSixK5Sq37
import PrefixesSixK5Sq38
import PrefixesSixK5Sq39
import PrefixesSixK5Sq40
import PrefixesSixK5Sq41

namespace Qutrit.PrefixesSixK5All
open Qutrit.BernsteinCore
open Qutrit.PrefixesSixK5

def neededCell (i j : Nat) : Bool :=
  Nat.ble j i && Nat.ble (180 * 64 * 64) (820 * ((i + 1) * (i + 1) + (j + 1) * (j + 1))) &&
  Nat.ble (333 * (i * i + j * j)) (667 * 64 * 64)

def cells : List (Nat × Nat × Nat) :=
  [(20, 16, 4), (20, 20, 4), (24, 8, 4), (24, 12, 4), (24, 16, 4), (24, 20, 4), (24, 24, 8), (28, 0, 4), (28, 4, 8), (28, 12, 4), (28, 16, 4), (28, 20, 4), (32, 0, 4), (32, 4, 8), (32, 12, 4), (32, 16, 8), (32, 24, 8), (32, 32, 8), (36, 0, 4), (36, 12, 4), (40, 0, 4), (40, 4, 4), (40, 8, 8), (40, 16, 8), (40, 24, 8), (40, 32, 8), (40, 40, 8), (44, 0, 4), (44, 4, 4), (48, 0, 8), (48, 8, 8), (48, 16, 8), (48, 24, 8), (48, 32, 8), (48, 40, 8), (48, 48, 16), (56, 0, 8), (56, 8, 8), (56, 16, 8), (56, 24, 8), (56, 32, 8), (56, 40, 8)]

def coveredByCells (i j : Nat) : Bool :=
  cells.any fun (a, c, h) => Nat.ble a i && Nat.blt i (a + h) && Nat.ble c j && Nat.blt j (c + h)

def allNeededCovered : Bool :=
  (listRange 64).all fun i => (listRange 64).all fun j =>
    if neededCell i j then coveredByCells i j else true

theorem grid_covered : allNeededCovered = true := Eq.refl _

theorem all_squares_ok :
    ∀ cell ∈ cells, ∃ r00 r01 r10 r11,
      isValidCornerSix 2894 r00 = true ∧ isValidCornerSix 2894 r01 = true ∧
      isValidCornerSix 2894 r10 = true ∧ isValidCornerSix 2894 r11 = true ∧
      SquareOK cell.1 cell.2.1 cell.2.2 r00 r01 r10 r11 := by
  intro cell hmem
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨r_20_16, r_20_20, r_24_16, r_24_20, hr_20_16, hr_20_20, hr_24_16, hr_24_20, Sq00.sq_ok⟩
  · exact ⟨r_20_20, r_20_24, r_24_20, r_24_24, hr_20_20, hr_20_24, hr_24_20, hr_24_24, Sq01.sq_ok⟩
  · exact ⟨r_24_8, r_24_12, r_28_8, r_28_12, hr_24_8, hr_24_12, hr_28_8, hr_28_12, Sq02.sq_ok⟩
  · exact ⟨r_24_12, r_24_16, r_28_12, r_28_16, hr_24_12, hr_24_16, hr_28_12, hr_28_16, Sq03.sq_ok⟩
  · exact ⟨r_24_16, r_24_20, r_28_16, r_28_20, hr_24_16, hr_24_20, hr_28_16, hr_28_20, Sq04.sq_ok⟩
  · exact ⟨r_24_20, r_24_24, r_28_20, r_28_24, hr_24_20, hr_24_24, hr_28_20, hr_28_24, Sq05.sq_ok⟩
  · exact ⟨r_24_24, r_24_32, r_32_24, r_32_32, hr_24_24, hr_24_32, hr_32_24, hr_32_32, Sq06.sq_ok⟩
  · exact ⟨r_28_0, r_28_4, r_32_0, r_32_4, hr_28_0, hr_28_4, hr_32_0, hr_32_4, Sq07.sq_ok⟩
  · exact ⟨r_28_4, r_28_12, r_36_4, r_36_12, hr_28_4, hr_28_12, hr_36_4, hr_36_12, Sq08.sq_ok⟩
  · exact ⟨r_28_12, r_28_16, r_32_12, r_32_16, hr_28_12, hr_28_16, hr_32_12, hr_32_16, Sq09.sq_ok⟩
  · exact ⟨r_28_16, r_28_20, r_32_16, r_32_20, hr_28_16, hr_28_20, hr_32_16, hr_32_20, Sq10.sq_ok⟩
  · exact ⟨r_28_20, r_28_24, r_32_20, r_32_24, hr_28_20, hr_28_24, hr_32_20, hr_32_24, Sq11.sq_ok⟩
  · exact ⟨r_32_0, r_32_4, r_36_0, r_36_4, hr_32_0, hr_32_4, hr_36_0, hr_36_4, Sq12.sq_ok⟩
  · exact ⟨r_32_4, r_32_12, r_40_4, r_40_12, hr_32_4, hr_32_12, hr_40_4, hr_40_12, Sq13.sq_ok⟩
  · exact ⟨r_32_12, r_32_16, r_36_12, r_36_16, hr_32_12, hr_32_16, hr_36_12, hr_36_16, Sq14.sq_ok⟩
  · exact ⟨r_32_16, r_32_24, r_40_16, r_40_24, hr_32_16, hr_32_24, hr_40_16, hr_40_24, Sq15.sq_ok⟩
  · exact ⟨r_32_24, r_32_32, r_40_24, r_40_32, hr_32_24, hr_32_32, hr_40_24, hr_40_32, Sq16.sq_ok⟩
  · exact ⟨r_32_32, r_32_40, r_40_32, r_40_40, hr_32_32, hr_32_40, hr_40_32, hr_40_40, Sq17.sq_ok⟩
  · exact ⟨r_36_0, r_36_4, r_40_0, r_40_4, hr_36_0, hr_36_4, hr_40_0, hr_40_4, Sq18.sq_ok⟩
  · exact ⟨r_36_12, r_36_16, r_40_12, r_40_16, hr_36_12, hr_36_16, hr_40_12, hr_40_16, Sq19.sq_ok⟩
  · exact ⟨r_40_0, r_40_4, r_44_0, r_44_4, hr_40_0, hr_40_4, hr_44_0, hr_44_4, Sq20.sq_ok⟩
  · exact ⟨r_40_4, r_40_8, r_44_4, r_44_8, hr_40_4, hr_40_8, hr_44_4, hr_44_8, Sq21.sq_ok⟩
  · exact ⟨r_40_8, r_40_16, r_48_8, r_48_16, hr_40_8, hr_40_16, hr_48_8, hr_48_16, Sq22.sq_ok⟩
  · exact ⟨r_40_16, r_40_24, r_48_16, r_48_24, hr_40_16, hr_40_24, hr_48_16, hr_48_24, Sq23.sq_ok⟩
  · exact ⟨r_40_24, r_40_32, r_48_24, r_48_32, hr_40_24, hr_40_32, hr_48_24, hr_48_32, Sq24.sq_ok⟩
  · exact ⟨r_40_32, r_40_40, r_48_32, r_48_40, hr_40_32, hr_40_40, hr_48_32, hr_48_40, Sq25.sq_ok⟩
  · exact ⟨r_40_40, r_40_48, r_48_40, r_48_48, hr_40_40, hr_40_48, hr_48_40, hr_48_48, Sq26.sq_ok⟩
  · exact ⟨r_44_0, r_44_4, r_48_0, r_48_4, hr_44_0, hr_44_4, hr_48_0, hr_48_4, Sq27.sq_ok⟩
  · exact ⟨r_44_4, r_44_8, r_48_4, r_48_8, hr_44_4, hr_44_8, hr_48_4, hr_48_8, Sq28.sq_ok⟩
  · exact ⟨r_48_0, r_48_8, r_56_0, r_56_8, hr_48_0, hr_48_8, hr_56_0, hr_56_8, Sq29.sq_ok⟩
  · exact ⟨r_48_8, r_48_16, r_56_8, r_56_16, hr_48_8, hr_48_16, hr_56_8, hr_56_16, Sq30.sq_ok⟩
  · exact ⟨r_48_16, r_48_24, r_56_16, r_56_24, hr_48_16, hr_48_24, hr_56_16, hr_56_24, Sq31.sq_ok⟩
  · exact ⟨r_48_24, r_48_32, r_56_24, r_56_32, hr_48_24, hr_48_32, hr_56_24, hr_56_32, Sq32.sq_ok⟩
  · exact ⟨r_48_32, r_48_40, r_56_32, r_56_40, hr_48_32, hr_48_40, hr_56_32, hr_56_40, Sq33.sq_ok⟩
  · exact ⟨r_48_40, r_48_48, r_56_40, r_56_48, hr_48_40, hr_48_48, hr_56_40, hr_56_48, Sq34.sq_ok⟩
  · exact ⟨r_48_48, r_48_64, r_64_48, r_64_64, hr_48_48, hr_48_64, hr_64_48, hr_64_64, Sq35.sq_ok⟩
  · exact ⟨r_56_0, r_56_8, r_64_0, r_64_8, hr_56_0, hr_56_8, hr_64_0, hr_64_8, Sq36.sq_ok⟩
  · exact ⟨r_56_8, r_56_16, r_64_8, r_64_16, hr_56_8, hr_56_16, hr_64_8, hr_64_16, Sq37.sq_ok⟩
  · exact ⟨r_56_16, r_56_24, r_64_16, r_64_24, hr_56_16, hr_56_24, hr_64_16, hr_64_24, Sq38.sq_ok⟩
  · exact ⟨r_56_24, r_56_32, r_64_24, r_64_32, hr_56_24, hr_56_32, hr_64_24, hr_64_32, Sq39.sq_ok⟩
  · exact ⟨r_56_32, r_56_40, r_64_32, r_64_40, hr_56_32, hr_56_40, hr_64_32, hr_64_40, Sq40.sq_ok⟩
  · exact ⟨r_56_40, r_56_48, r_64_40, r_64_48, hr_56_40, hr_56_48, hr_64_40, hr_64_48, Sq41.sq_ok⟩

#print axioms grid_covered
#print axioms all_squares_ok
end Qutrit.PrefixesSixK5All
