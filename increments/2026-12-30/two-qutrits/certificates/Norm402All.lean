import BernsteinCore
import Norm402Entries
import Norm402Corners0
import Norm402Corners1
import Norm402Corners2
import Norm402Corners3
import Norm402Corners4
import Norm402Corners5
import Norm402Corners6
import Norm402Corners7
import Norm402Sq00
import Norm402Sq01
import Norm402Sq02
import Norm402Sq03
import Norm402Sq04
import Norm402Sq05
import Norm402Sq06
import Norm402Sq07
import Norm402Sq08
import Norm402Sq09
import Norm402Sq10
import Norm402Sq11
import Norm402Sq12
import Norm402Sq13
import Norm402Sq14
import Norm402Sq15
import Norm402Sq16
import Norm402Sq17
import Norm402Sq18
import Norm402Sq19
import Norm402Sq20
import Norm402Sq21
import Norm402Sq22
import Norm402Sq23
import Norm402Sq24
import Norm402Sq25
import Norm402Sq26
import Norm402Sq27
import Norm402Sq28
import Norm402Sq29
import Norm402Sq30
import Norm402Sq31
import Norm402Sq32
import Norm402Sq33
import Norm402Sq34
import Norm402Sq35
import Norm402Sq36
import Norm402Sq37
import Norm402Sq38
import Norm402Sq39
import Norm402Sq40
import Norm402Sq41
import Norm402Sq42
import Norm402Sq43
import Norm402Sq44
import Norm402Sq45
import Norm402Sq46
import Norm402Sq47
import Norm402Sq48
import Norm402Sq49
import Norm402Sq50
import Norm402Sq51
import Norm402Sq52
import Norm402Sq53
import Norm402Sq54
import Norm402Sq55
import Norm402Sq56
import Norm402Sq57
import Norm402Sq58
import Norm402Sq59
import Norm402Sq60
import Norm402Sq61
import Norm402Sq62

set_option maxRecDepth 32768

namespace Qutrit.Norm402
open Qutrit.BernsteinCore

def cells : List (Nat × Nat × Nat) := [(32, 28, 4), (32, 32, 4), (36, 20, 4), (36, 24, 4), (36, 28, 4), (36, 32, 4), (36, 36, 4), (40, 18, 2), (40, 20, 4), (40, 24, 4), (40, 28, 4), (40, 32, 4), (40, 36, 4), (42, 14, 2), (42, 16, 2), (42, 18, 2), (43, 12, 1), (43, 13, 1), (44, 4, 2), (44, 6, 2), (44, 8, 2), (44, 10, 2), (44, 12, 2), (44, 14, 2), (44, 16, 4), (44, 20, 4), (44, 24, 4), (44, 28, 4), (45, 0, 1), (45, 1, 1), (45, 2, 1), (45, 3, 1), (46, 0, 2), (46, 2, 2), (46, 4, 2), (46, 6, 2), (46, 8, 2), (46, 10, 2), (46, 12, 4), (48, 0, 2), (48, 2, 2), (48, 4, 2), (48, 6, 2), (48, 8, 2), (48, 10, 2), (48, 16, 4), (48, 20, 4), (48, 24, 4), (50, 0, 2), (50, 2, 2), (50, 4, 2), (50, 6, 2), (50, 8, 2), (50, 10, 2), (50, 12, 2), (50, 14, 2), (52, 0, 2), (52, 2, 2), (52, 4, 2), (52, 6, 2), (52, 8, 2), (52, 10, 2), (52, 12, 4)]

def coversGrid (lo hi : Nat) (cs : List (Nat × Nat × Nat)) : Bool :=
  checkForRange 64 fun i =>
    checkForRange 64 fun j =>
      if Nat.ble j i &&
         Nat.ble (Nat.mul lo 4096) (Nat.mul 100 (Nat.add (Nat.mul (Nat.add i 1) (Nat.add i 1)) (Nat.mul (Nat.add j 1) (Nat.add j 1)))) &&
         Nat.ble (Nat.mul 100 (Nat.add (Nat.mul i i) (Nat.mul j j))) (Nat.mul hi 4096) then
        cs.any fun (a, c, h) =>
          Nat.ble a i && Nat.blt i (Nat.add a h) && Nat.ble c j && Nat.blt j (Nat.add c h)
      else true

theorem covers_grid : coversGrid 51 71 cells = true := Eq.refl _

theorem all_squares_ok : ∀ cell, cell ∈ cells →
    ∃ r00 r01 r10 r11,
      isValidCorner r00 = true ∧ isValidCorner r01 = true ∧
      isValidCorner r10 = true ∧ isValidCorner r11 = true ∧
      SquareOK cell.1 cell.2.1 cell.2.2 r00 r01 r10 r11 := by
  intro cell hmem
  unfold cells at hmem
  cases hmem with
  | head =>
    exact ⟨r_32_28, r_32_32, r_36_28, r_36_32, hr_32_28, hr_32_32, hr_36_28, hr_36_32, Sq00.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_32_32, r_32_36, r_36_32, r_36_36, hr_32_32, hr_32_36, hr_36_32, hr_36_36, Sq01.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_36_20, r_36_24, r_40_20, r_40_24, hr_36_20, hr_36_24, hr_40_20, hr_40_24, Sq02.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_36_24, r_36_28, r_40_24, r_40_28, hr_36_24, hr_36_28, hr_40_24, hr_40_28, Sq03.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_36_28, r_36_32, r_40_28, r_40_32, hr_36_28, hr_36_32, hr_40_28, hr_40_32, Sq04.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_36_32, r_36_36, r_40_32, r_40_36, hr_36_32, hr_36_36, hr_40_32, hr_40_36, Sq05.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_36_36, r_36_40, r_40_36, r_40_40, hr_36_36, hr_36_40, hr_40_36, hr_40_40, Sq06.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_18, r_40_20, r_42_18, r_42_20, hr_40_18, hr_40_20, hr_42_18, hr_42_20, Sq07.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_20, r_40_24, r_44_20, r_44_24, hr_40_20, hr_40_24, hr_44_20, hr_44_24, Sq08.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_24, r_40_28, r_44_24, r_44_28, hr_40_24, hr_40_28, hr_44_24, hr_44_28, Sq09.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_28, r_40_32, r_44_28, r_44_32, hr_40_28, hr_40_32, hr_44_28, hr_44_32, Sq10.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_32, r_40_36, r_44_32, r_44_36, hr_40_32, hr_40_36, hr_44_32, hr_44_36, Sq11.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_36, r_40_40, r_44_36, r_44_40, hr_40_36, hr_40_40, hr_44_36, hr_44_40, Sq12.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_42_14, r_42_16, r_44_14, r_44_16, hr_42_14, hr_42_16, hr_44_14, hr_44_16, Sq13.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_42_16, r_42_18, r_44_16, r_44_18, hr_42_16, hr_42_18, hr_44_16, hr_44_18, Sq14.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_42_18, r_42_20, r_44_18, r_44_20, hr_42_18, hr_42_20, hr_44_18, hr_44_20, Sq15.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_43_12, r_43_13, r_44_12, r_44_13, hr_43_12, hr_43_13, hr_44_12, hr_44_13, Sq16.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_43_13, r_43_14, r_44_13, r_44_14, hr_43_13, hr_43_14, hr_44_13, hr_44_14, Sq17.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_4, r_44_6, r_46_4, r_46_6, hr_44_4, hr_44_6, hr_46_4, hr_46_6, Sq18.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_6, r_44_8, r_46_6, r_46_8, hr_44_6, hr_44_8, hr_46_6, hr_46_8, Sq19.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_8, r_44_10, r_46_8, r_46_10, hr_44_8, hr_44_10, hr_46_8, hr_46_10, Sq20.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_10, r_44_12, r_46_10, r_46_12, hr_44_10, hr_44_12, hr_46_10, hr_46_12, Sq21.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_12, r_44_14, r_46_12, r_46_14, hr_44_12, hr_44_14, hr_46_12, hr_46_14, Sq22.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_14, r_44_16, r_46_14, r_46_16, hr_44_14, hr_44_16, hr_46_14, hr_46_16, Sq23.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_16, r_44_20, r_48_16, r_48_20, hr_44_16, hr_44_20, hr_48_16, hr_48_20, Sq24.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_20, r_44_24, r_48_20, r_48_24, hr_44_20, hr_44_24, hr_48_20, hr_48_24, Sq25.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_24, r_44_28, r_48_24, r_48_28, hr_44_24, hr_44_28, hr_48_24, hr_48_28, Sq26.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_28, r_44_32, r_48_28, r_48_32, hr_44_28, hr_44_32, hr_48_28, hr_48_32, Sq27.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_45_0, r_45_1, r_46_0, r_46_1, hr_45_0, hr_45_1, hr_46_0, hr_46_1, Sq28.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_45_1, r_45_2, r_46_1, r_46_2, hr_45_1, hr_45_2, hr_46_1, hr_46_2, Sq29.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_45_2, r_45_3, r_46_2, r_46_3, hr_45_2, hr_45_3, hr_46_2, hr_46_3, Sq30.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_45_3, r_45_4, r_46_3, r_46_4, hr_45_3, hr_45_4, hr_46_3, hr_46_4, Sq31.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_0, r_46_2, r_48_0, r_48_2, hr_46_0, hr_46_2, hr_48_0, hr_48_2, Sq32.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_2, r_46_4, r_48_2, r_48_4, hr_46_2, hr_46_4, hr_48_2, hr_48_4, Sq33.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_4, r_46_6, r_48_4, r_48_6, hr_46_4, hr_46_6, hr_48_4, hr_48_6, Sq34.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_6, r_46_8, r_48_6, r_48_8, hr_46_6, hr_46_8, hr_48_6, hr_48_8, Sq35.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_8, r_46_10, r_48_8, r_48_10, hr_46_8, hr_46_10, hr_48_8, hr_48_10, Sq36.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_10, r_46_12, r_48_10, r_48_12, hr_46_10, hr_46_12, hr_48_10, hr_48_12, Sq37.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_12, r_46_16, r_50_12, r_50_16, hr_46_12, hr_46_16, hr_50_12, hr_50_16, Sq38.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_0, r_48_2, r_50_0, r_50_2, hr_48_0, hr_48_2, hr_50_0, hr_50_2, Sq39.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_2, r_48_4, r_50_2, r_50_4, hr_48_2, hr_48_4, hr_50_2, hr_50_4, Sq40.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_4, r_48_6, r_50_4, r_50_6, hr_48_4, hr_48_6, hr_50_4, hr_50_6, Sq41.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_6, r_48_8, r_50_6, r_50_8, hr_48_6, hr_48_8, hr_50_6, hr_50_8, Sq42.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_8, r_48_10, r_50_8, r_50_10, hr_48_8, hr_48_10, hr_50_8, hr_50_10, Sq43.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_10, r_48_12, r_50_10, r_50_12, hr_48_10, hr_48_12, hr_50_10, hr_50_12, Sq44.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_16, r_48_20, r_52_16, r_52_20, hr_48_16, hr_48_20, hr_52_16, hr_52_20, Sq45.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_20, r_48_24, r_52_20, r_52_24, hr_48_20, hr_48_24, hr_52_20, hr_52_24, Sq46.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_24, r_48_28, r_52_24, r_52_28, hr_48_24, hr_48_28, hr_52_24, hr_52_28, Sq47.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_0, r_50_2, r_52_0, r_52_2, hr_50_0, hr_50_2, hr_52_0, hr_52_2, Sq48.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_2, r_50_4, r_52_2, r_52_4, hr_50_2, hr_50_4, hr_52_2, hr_52_4, Sq49.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_4, r_50_6, r_52_4, r_52_6, hr_50_4, hr_50_6, hr_52_4, hr_52_6, Sq50.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_6, r_50_8, r_52_6, r_52_8, hr_50_6, hr_50_8, hr_52_6, hr_52_8, Sq51.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_8, r_50_10, r_52_8, r_52_10, hr_50_8, hr_50_10, hr_52_8, hr_52_10, Sq52.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_10, r_50_12, r_52_10, r_52_12, hr_50_10, hr_50_12, hr_52_10, hr_52_12, Sq53.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_12, r_50_14, r_52_12, r_52_14, hr_50_12, hr_50_14, hr_52_12, hr_52_14, Sq54.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_14, r_50_16, r_52_14, r_52_16, hr_50_14, hr_50_16, hr_52_14, hr_52_16, Sq55.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_0, r_52_2, r_54_0, r_54_2, hr_52_0, hr_52_2, hr_54_0, hr_54_2, Sq56.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_2, r_52_4, r_54_2, r_54_4, hr_52_2, hr_52_4, hr_54_2, hr_54_4, Sq57.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_4, r_52_6, r_54_4, r_54_6, hr_52_4, hr_52_6, hr_54_4, hr_54_6, Sq58.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_6, r_52_8, r_54_6, r_54_8, hr_52_6, hr_52_8, hr_54_6, hr_54_8, Sq59.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_8, r_52_10, r_54_8, r_54_10, hr_52_8, hr_52_10, hr_54_8, hr_54_10, Sq60.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_10, r_52_12, r_54_10, r_54_12, hr_52_10, hr_52_12, hr_54_10, hr_54_12, Sq61.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_12, r_52_16, r_56_12, r_56_16, hr_52_12, hr_52_16, hr_56_12, hr_56_16, Sq62.sq_ok⟩
  | tail _ hmem => exact False.elim (List.not_mem_nil hmem)

#print axioms covers_grid
#print axioms all_squares_ok
end Qutrit.Norm402
