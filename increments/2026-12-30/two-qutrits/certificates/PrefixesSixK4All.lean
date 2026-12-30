import BernsteinCoreExt
import PrefixesSixK4Entries
import PrefixesSixK4Corners0
import PrefixesSixK4Corners1
import PrefixesSixK4Sq00
import PrefixesSixK4Sq01
import PrefixesSixK4Sq02
import PrefixesSixK4Sq03
import PrefixesSixK4Sq04
import PrefixesSixK4Sq05
import PrefixesSixK4Sq06
import PrefixesSixK4Sq07
import PrefixesSixK4Sq08
import PrefixesSixK4Sq09
import PrefixesSixK4Sq10
import PrefixesSixK4Sq11
import PrefixesSixK4Sq12
import PrefixesSixK4Sq13
import PrefixesSixK4Sq14
import PrefixesSixK4Sq15
import PrefixesSixK4Sq16
import PrefixesSixK4Sq17
import PrefixesSixK4Sq18
import PrefixesSixK4Sq19
import PrefixesSixK4Sq20
import PrefixesSixK4Sq21
import PrefixesSixK4Sq22
import PrefixesSixK4Sq23
import PrefixesSixK4Sq24
import PrefixesSixK4Sq25
import PrefixesSixK4Sq26
import PrefixesSixK4Sq27
import PrefixesSixK4Sq28
import PrefixesSixK4Sq29
import PrefixesSixK4Sq30
import PrefixesSixK4Sq31
import PrefixesSixK4Sq32
import PrefixesSixK4Sq33
import PrefixesSixK4Sq34
import PrefixesSixK4Sq35

namespace Qutrit.PrefixesSixK4All
open Qutrit.BernsteinCore
open Qutrit.PrefixesSixK4

def neededCell (i j : Nat) : Bool :=
  Nat.ble j i && Nat.ble (180 * 64 * 64) (820 * ((i + 1) * (i + 1) + (j + 1) * (j + 1))) &&
  Nat.ble (333 * (i * i + j * j)) (667 * 64 * 64)

def cells : List (Nat × Nat × Nat) :=
  [(20, 16, 4), (20, 20, 4), (24, 8, 4), (24, 12, 4), (24, 16, 4), (24, 20, 4), (24, 24, 8), (28, 0, 4), (28, 4, 4), (28, 8, 4), (28, 12, 4), (28, 16, 4), (28, 20, 4), (32, 0, 8), (32, 8, 8), (32, 16, 8), (32, 24, 8), (32, 32, 8), (40, 0, 8), (40, 8, 8), (40, 16, 8), (40, 24, 8), (40, 32, 8), (40, 40, 8), (48, 0, 8), (48, 8, 8), (48, 16, 16), (48, 32, 8), (48, 40, 8), (48, 48, 8), (56, 0, 8), (56, 8, 8), (56, 32, 8), (56, 40, 8), (56, 48, 8), (56, 56, 8)]

def coveredByCells (i j : Nat) : Bool :=
  cells.any fun (a, c, h) => Nat.ble a i && Nat.blt i (a + h) && Nat.ble c j && Nat.blt j (c + h)

def allNeededCovered : Bool :=
  (listRange 64).all fun i => (listRange 64).all fun j =>
    if neededCell i j then coveredByCells i j else true

theorem grid_covered : allNeededCovered = true := Eq.refl _

theorem all_squares_ok :
    ∀ cell ∈ cells, ∃ r00 r01 r10 r11,
      isValidCornerSix 3646 r00 = true ∧ isValidCornerSix 3646 r01 = true ∧
      isValidCornerSix 3646 r10 = true ∧ isValidCornerSix 3646 r11 = true ∧
      SquareOK cell.1 cell.2.1 cell.2.2 r00 r01 r10 r11 := by
  intro cell hmem
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨r_32_0, r_32_8, r_40_0, r_40_8, hr_32_0, hr_32_8, hr_40_0, hr_40_8, Sq13.sq_ok⟩
  · exact ⟨r_32_8, r_32_16, r_40_8, r_40_16, hr_32_8, hr_32_16, hr_40_8, hr_40_16, Sq14.sq_ok⟩
  · exact ⟨r_32_16, r_32_24, r_40_16, r_40_24, hr_32_16, hr_32_24, hr_40_16, hr_40_24, Sq15.sq_ok⟩
  · exact ⟨r_32_24, r_32_32, r_40_24, r_40_32, hr_32_24, hr_32_32, hr_40_24, hr_40_32, Sq16.sq_ok⟩
  · exact ⟨r_32_32, r_32_40, r_40_32, r_40_40, hr_32_32, hr_32_40, hr_40_32, hr_40_40, Sq17.sq_ok⟩
  · exact ⟨r_40_0, r_40_8, r_48_0, r_48_8, hr_40_0, hr_40_8, hr_48_0, hr_48_8, Sq18.sq_ok⟩
  · exact ⟨r_40_8, r_40_16, r_48_8, r_48_16, hr_40_8, hr_40_16, hr_48_8, hr_48_16, Sq19.sq_ok⟩
  · exact ⟨r_40_16, r_40_24, r_48_16, r_48_24, hr_40_16, hr_40_24, hr_48_16, hr_48_24, Sq20.sq_ok⟩
  · exact ⟨r_40_24, r_40_32, r_48_24, r_48_32, hr_40_24, hr_40_32, hr_48_24, hr_48_32, Sq21.sq_ok⟩
  · exact ⟨r_40_32, r_40_40, r_48_32, r_48_40, hr_40_32, hr_40_40, hr_48_32, hr_48_40, Sq22.sq_ok⟩
  · exact ⟨r_40_40, r_40_48, r_48_40, r_48_48, hr_40_40, hr_40_48, hr_48_40, hr_48_48, Sq23.sq_ok⟩
  · exact ⟨r_48_0, r_48_8, r_56_0, r_56_8, hr_48_0, hr_48_8, hr_56_0, hr_56_8, Sq24.sq_ok⟩
  · exact ⟨r_48_8, r_48_16, r_56_8, r_56_16, hr_48_8, hr_48_16, hr_56_8, hr_56_16, Sq25.sq_ok⟩
  · exact ⟨r_48_16, r_48_32, r_64_16, r_64_32, hr_48_16, hr_48_32, hr_64_16, hr_64_32, Sq26.sq_ok⟩
  · exact ⟨r_48_32, r_48_40, r_56_32, r_56_40, hr_48_32, hr_48_40, hr_56_32, hr_56_40, Sq27.sq_ok⟩
  · exact ⟨r_48_40, r_48_48, r_56_40, r_56_48, hr_48_40, hr_48_48, hr_56_40, hr_56_48, Sq28.sq_ok⟩
  · exact ⟨r_48_48, r_48_56, r_56_48, r_56_56, hr_48_48, hr_48_56, hr_56_48, hr_56_56, Sq29.sq_ok⟩
  · exact ⟨r_56_0, r_56_8, r_64_0, r_64_8, hr_56_0, hr_56_8, hr_64_0, hr_64_8, Sq30.sq_ok⟩
  · exact ⟨r_56_8, r_56_16, r_64_8, r_64_16, hr_56_8, hr_56_16, hr_64_8, hr_64_16, Sq31.sq_ok⟩
  · exact ⟨r_56_32, r_56_40, r_64_32, r_64_40, hr_56_32, hr_56_40, hr_64_32, hr_64_40, Sq32.sq_ok⟩
  · exact ⟨r_56_40, r_56_48, r_64_40, r_64_48, hr_56_40, hr_56_48, hr_64_40, hr_64_48, Sq33.sq_ok⟩
  · exact ⟨r_56_48, r_56_56, r_64_48, r_64_56, hr_56_48, hr_56_56, hr_64_48, hr_64_56, Sq34.sq_ok⟩
  · exact ⟨r_56_56, r_56_64, r_64_56, r_64_64, hr_56_56, hr_56_64, hr_64_56, hr_64_64, Sq35.sq_ok⟩

#print axioms grid_covered
#print axioms all_squares_ok
end Qutrit.PrefixesSixK4All
