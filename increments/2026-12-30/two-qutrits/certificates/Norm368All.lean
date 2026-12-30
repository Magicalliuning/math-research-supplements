import BernsteinCore
import Norm368Entries
import Norm368Corners0
import Norm368Corners1
import Norm368Corners2
import Norm368Corners3
import Norm368Corners4
import Norm368Corners5
import Norm368Corners6
import Norm368Corners7
import Norm368Corners8
import Norm368Corners9
import Norm368Corners10
import Norm368Corners11
import Norm368Corners12
import Norm368Corners13
import Norm368Sq000
import Norm368Sq001
import Norm368Sq002
import Norm368Sq003
import Norm368Sq004
import Norm368Sq005
import Norm368Sq006
import Norm368Sq007
import Norm368Sq008
import Norm368Sq009
import Norm368Sq010
import Norm368Sq011
import Norm368Sq012
import Norm368Sq013
import Norm368Sq014
import Norm368Sq015
import Norm368Sq016
import Norm368Sq017
import Norm368Sq018
import Norm368Sq019
import Norm368Sq020
import Norm368Sq021
import Norm368Sq022
import Norm368Sq023
import Norm368Sq024
import Norm368Sq025
import Norm368Sq026
import Norm368Sq027
import Norm368Sq028
import Norm368Sq029
import Norm368Sq030
import Norm368Sq031
import Norm368Sq032
import Norm368Sq033
import Norm368Sq034
import Norm368Sq035
import Norm368Sq036
import Norm368Sq037
import Norm368Sq038
import Norm368Sq039
import Norm368Sq040
import Norm368Sq041
import Norm368Sq042
import Norm368Sq043
import Norm368Sq044
import Norm368Sq045
import Norm368Sq046
import Norm368Sq047
import Norm368Sq048
import Norm368Sq049
import Norm368Sq050
import Norm368Sq051
import Norm368Sq052
import Norm368Sq053
import Norm368Sq054
import Norm368Sq055
import Norm368Sq056
import Norm368Sq057
import Norm368Sq058
import Norm368Sq059
import Norm368Sq060
import Norm368Sq061
import Norm368Sq062
import Norm368Sq063
import Norm368Sq064
import Norm368Sq065
import Norm368Sq066
import Norm368Sq067
import Norm368Sq068
import Norm368Sq069
import Norm368Sq070
import Norm368Sq071
import Norm368Sq072
import Norm368Sq073
import Norm368Sq074
import Norm368Sq075
import Norm368Sq076
import Norm368Sq077
import Norm368Sq078
import Norm368Sq079
import Norm368Sq080
import Norm368Sq081
import Norm368Sq082
import Norm368Sq083
import Norm368Sq084
import Norm368Sq085
import Norm368Sq086
import Norm368Sq087
import Norm368Sq088
import Norm368Sq089
import Norm368Sq090
import Norm368Sq091
import Norm368Sq092
import Norm368Sq093
import Norm368Sq094
import Norm368Sq095
import Norm368Sq096
import Norm368Sq097
import Norm368Sq098
import Norm368Sq099
import Norm368Sq100
import Norm368Sq101
import Norm368Sq102
import Norm368Sq103
import Norm368Sq104
import Norm368Sq105
import Norm368Sq106
import Norm368Sq107
import Norm368Sq108
import Norm368Sq109
import Norm368Sq110
import Norm368Sq111
import Norm368Sq112
import Norm368Sq113
import Norm368Sq114

set_option maxRecDepth 32768

namespace Qutrit.Norm368
open Qutrit.BernsteinCore

def cells : List (Nat × Nat × Nat) := [(38, 36, 2), (38, 38, 2), (40, 34, 2), (40, 36, 4), (40, 40, 4), (41, 33, 1), (42, 32, 2), (42, 34, 2), (43, 31, 1), (44, 28, 4), (44, 32, 4), (44, 36, 4), (44, 40, 4), (44, 44, 4), (46, 26, 2), (47, 24, 1), (47, 25, 1), (48, 20, 4), (48, 24, 4), (48, 28, 4), (48, 32, 4), (48, 36, 4), (48, 40, 4), (48, 44, 4), (48, 48, 4), (50, 16, 2), (50, 18, 2), (51, 14, 1), (51, 15, 1), (52, 4, 2), (52, 6, 2), (52, 8, 2), (52, 10, 2), (52, 12, 2), (52, 14, 2), (52, 16, 2), (52, 18, 2), (52, 20, 4), (52, 24, 4), (52, 28, 4), (52, 32, 4), (52, 36, 4), (52, 40, 4), (52, 44, 4), (52, 48, 4), (52, 52, 4), (53, 0, 1), (53, 1, 1), (53, 2, 1), (53, 3, 1), (54, 0, 2), (54, 2, 1), (54, 3, 1), (54, 4, 2), (54, 6, 2), (54, 8, 2), (54, 10, 2), (54, 12, 2), (54, 14, 2), (54, 16, 2), (54, 18, 2), (55, 2, 1), (55, 3, 1), (56, 0, 2), (56, 2, 2), (56, 4, 2), (56, 6, 2), (56, 8, 2), (56, 10, 2), (56, 12, 2), (56, 14, 2), (56, 16, 2), (56, 18, 2), (56, 20, 4), (56, 24, 4), (56, 28, 4), (56, 32, 4), (56, 36, 4), (56, 40, 8), (56, 48, 8), (56, 56, 4), (58, 0, 2), (58, 2, 2), (58, 4, 2), (58, 6, 2), (58, 8, 2), (58, 10, 2), (58, 12, 2), (58, 14, 2), (58, 16, 4), (60, 0, 2), (60, 2, 2), (60, 4, 2), (60, 6, 2), (60, 8, 2), (60, 10, 2), (60, 12, 2), (60, 14, 2), (60, 20, 4), (60, 24, 4), (60, 28, 4), (60, 32, 4), (60, 36, 4), (60, 56, 4), (60, 60, 4), (62, 0, 2), (62, 2, 2), (62, 4, 2), (62, 6, 2), (62, 8, 2), (62, 10, 2), (62, 12, 2), (62, 14, 2), (62, 16, 2), (62, 18, 2)]

def coversGrid (lo hi : Nat) (cs : List (Nat × Nat × Nat)) : Bool :=
  checkForRange 64 fun i =>
    checkForRange 64 fun j =>
      if Nat.ble j i &&
         Nat.ble (Nat.mul lo 4096) (Nat.mul 100 (Nat.add (Nat.mul (Nat.add i 1) (Nat.add i 1)) (Nat.mul (Nat.add j 1) (Nat.add j 1)))) &&
         Nat.ble (Nat.mul 100 (Nat.add (Nat.mul i i) (Nat.mul j j))) (Nat.mul hi 4096) then
        cs.any fun (a, c, h) =>
          Nat.ble a i && Nat.blt i (Nat.add a h) && Nat.ble c j && Nat.blt j (Nat.add c h)
      else true

theorem covers_grid : coversGrid 71 200 cells = true := Eq.refl _

theorem all_squares_ok : ∀ cell, cell ∈ cells →
    ∃ r00 r01 r10 r11,
      isValidCorner r00 = true ∧ isValidCorner r01 = true ∧
      isValidCorner r10 = true ∧ isValidCorner r11 = true ∧
      SquareOK cell.1 cell.2.1 cell.2.2 r00 r01 r10 r11 := by
  intro cell hmem
  unfold cells at hmem
  cases hmem with
  | head =>
    exact ⟨r_38_36, r_38_38, r_40_36, r_40_38, hr_38_36, hr_38_38, hr_40_36, hr_40_38, Sq000.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_38_38, r_38_40, r_40_38, r_40_40, hr_38_38, hr_38_40, hr_40_38, hr_40_40, Sq001.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_34, r_40_36, r_42_34, r_42_36, hr_40_34, hr_40_36, hr_42_34, hr_42_36, Sq002.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_36, r_40_40, r_44_36, r_44_40, hr_40_36, hr_40_40, hr_44_36, hr_44_40, Sq003.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_40_40, r_40_44, r_44_40, r_44_44, hr_40_40, hr_40_44, hr_44_40, hr_44_44, Sq004.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_41_33, r_41_34, r_42_33, r_42_34, hr_41_33, hr_41_34, hr_42_33, hr_42_34, Sq005.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_42_32, r_42_34, r_44_32, r_44_34, hr_42_32, hr_42_34, hr_44_32, hr_44_34, Sq006.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_42_34, r_42_36, r_44_34, r_44_36, hr_42_34, hr_42_36, hr_44_34, hr_44_36, Sq007.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_43_31, r_43_32, r_44_31, r_44_32, hr_43_31, hr_43_32, hr_44_31, hr_44_32, Sq008.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_28, r_44_32, r_48_28, r_48_32, hr_44_28, hr_44_32, hr_48_28, hr_48_32, Sq009.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_32, r_44_36, r_48_32, r_48_36, hr_44_32, hr_44_36, hr_48_32, hr_48_36, Sq010.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_36, r_44_40, r_48_36, r_48_40, hr_44_36, hr_44_40, hr_48_36, hr_48_40, Sq011.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_40, r_44_44, r_48_40, r_48_44, hr_44_40, hr_44_44, hr_48_40, hr_48_44, Sq012.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_44_44, r_44_48, r_48_44, r_48_48, hr_44_44, hr_44_48, hr_48_44, hr_48_48, Sq013.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_46_26, r_46_28, r_48_26, r_48_28, hr_46_26, hr_46_28, hr_48_26, hr_48_28, Sq014.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_47_24, r_47_25, r_48_24, r_48_25, hr_47_24, hr_47_25, hr_48_24, hr_48_25, Sq015.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_47_25, r_47_26, r_48_25, r_48_26, hr_47_25, hr_47_26, hr_48_25, hr_48_26, Sq016.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_20, r_48_24, r_52_20, r_52_24, hr_48_20, hr_48_24, hr_52_20, hr_52_24, Sq017.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_24, r_48_28, r_52_24, r_52_28, hr_48_24, hr_48_28, hr_52_24, hr_52_28, Sq018.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_28, r_48_32, r_52_28, r_52_32, hr_48_28, hr_48_32, hr_52_28, hr_52_32, Sq019.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_32, r_48_36, r_52_32, r_52_36, hr_48_32, hr_48_36, hr_52_32, hr_52_36, Sq020.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_36, r_48_40, r_52_36, r_52_40, hr_48_36, hr_48_40, hr_52_36, hr_52_40, Sq021.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_40, r_48_44, r_52_40, r_52_44, hr_48_40, hr_48_44, hr_52_40, hr_52_44, Sq022.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_44, r_48_48, r_52_44, r_52_48, hr_48_44, hr_48_48, hr_52_44, hr_52_48, Sq023.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_48_48, r_48_52, r_52_48, r_52_52, hr_48_48, hr_48_52, hr_52_48, hr_52_52, Sq024.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_16, r_50_18, r_52_16, r_52_18, hr_50_16, hr_50_18, hr_52_16, hr_52_18, Sq025.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_50_18, r_50_20, r_52_18, r_52_20, hr_50_18, hr_50_20, hr_52_18, hr_52_20, Sq026.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_51_14, r_51_15, r_52_14, r_52_15, hr_51_14, hr_51_15, hr_52_14, hr_52_15, Sq027.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_51_15, r_51_16, r_52_15, r_52_16, hr_51_15, hr_51_16, hr_52_15, hr_52_16, Sq028.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_4, r_52_6, r_54_4, r_54_6, hr_52_4, hr_52_6, hr_54_4, hr_54_6, Sq029.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_6, r_52_8, r_54_6, r_54_8, hr_52_6, hr_52_8, hr_54_6, hr_54_8, Sq030.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_8, r_52_10, r_54_8, r_54_10, hr_52_8, hr_52_10, hr_54_8, hr_54_10, Sq031.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_10, r_52_12, r_54_10, r_54_12, hr_52_10, hr_52_12, hr_54_10, hr_54_12, Sq032.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_12, r_52_14, r_54_12, r_54_14, hr_52_12, hr_52_14, hr_54_12, hr_54_14, Sq033.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_14, r_52_16, r_54_14, r_54_16, hr_52_14, hr_52_16, hr_54_14, hr_54_16, Sq034.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_16, r_52_18, r_54_16, r_54_18, hr_52_16, hr_52_18, hr_54_16, hr_54_18, Sq035.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_18, r_52_20, r_54_18, r_54_20, hr_52_18, hr_52_20, hr_54_18, hr_54_20, Sq036.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_20, r_52_24, r_56_20, r_56_24, hr_52_20, hr_52_24, hr_56_20, hr_56_24, Sq037.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_24, r_52_28, r_56_24, r_56_28, hr_52_24, hr_52_28, hr_56_24, hr_56_28, Sq038.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_28, r_52_32, r_56_28, r_56_32, hr_52_28, hr_52_32, hr_56_28, hr_56_32, Sq039.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_32, r_52_36, r_56_32, r_56_36, hr_52_32, hr_52_36, hr_56_32, hr_56_36, Sq040.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_36, r_52_40, r_56_36, r_56_40, hr_52_36, hr_52_40, hr_56_36, hr_56_40, Sq041.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_40, r_52_44, r_56_40, r_56_44, hr_52_40, hr_52_44, hr_56_40, hr_56_44, Sq042.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_44, r_52_48, r_56_44, r_56_48, hr_52_44, hr_52_48, hr_56_44, hr_56_48, Sq043.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_48, r_52_52, r_56_48, r_56_52, hr_52_48, hr_52_52, hr_56_48, hr_56_52, Sq044.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_52_52, r_52_56, r_56_52, r_56_56, hr_52_52, hr_52_56, hr_56_52, hr_56_56, Sq045.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_53_0, r_53_1, r_54_0, r_54_1, hr_53_0, hr_53_1, hr_54_0, hr_54_1, Sq046.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_53_1, r_53_2, r_54_1, r_54_2, hr_53_1, hr_53_2, hr_54_1, hr_54_2, Sq047.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_53_2, r_53_3, r_54_2, r_54_3, hr_53_2, hr_53_3, hr_54_2, hr_54_3, Sq048.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_53_3, r_53_4, r_54_3, r_54_4, hr_53_3, hr_53_4, hr_54_3, hr_54_4, Sq049.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_0, r_54_2, r_56_0, r_56_2, hr_54_0, hr_54_2, hr_56_0, hr_56_2, Sq050.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_2, r_54_3, r_55_2, r_55_3, hr_54_2, hr_54_3, hr_55_2, hr_55_3, Sq051.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_3, r_54_4, r_55_3, r_55_4, hr_54_3, hr_54_4, hr_55_3, hr_55_4, Sq052.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_4, r_54_6, r_56_4, r_56_6, hr_54_4, hr_54_6, hr_56_4, hr_56_6, Sq053.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_6, r_54_8, r_56_6, r_56_8, hr_54_6, hr_54_8, hr_56_6, hr_56_8, Sq054.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_8, r_54_10, r_56_8, r_56_10, hr_54_8, hr_54_10, hr_56_8, hr_56_10, Sq055.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_10, r_54_12, r_56_10, r_56_12, hr_54_10, hr_54_12, hr_56_10, hr_56_12, Sq056.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_12, r_54_14, r_56_12, r_56_14, hr_54_12, hr_54_14, hr_56_12, hr_56_14, Sq057.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_14, r_54_16, r_56_14, r_56_16, hr_54_14, hr_54_16, hr_56_14, hr_56_16, Sq058.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_16, r_54_18, r_56_16, r_56_18, hr_54_16, hr_54_18, hr_56_16, hr_56_18, Sq059.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_54_18, r_54_20, r_56_18, r_56_20, hr_54_18, hr_54_20, hr_56_18, hr_56_20, Sq060.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_55_2, r_55_3, r_56_2, r_56_3, hr_55_2, hr_55_3, hr_56_2, hr_56_3, Sq061.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_55_3, r_55_4, r_56_3, r_56_4, hr_55_3, hr_55_4, hr_56_3, hr_56_4, Sq062.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_0, r_56_2, r_58_0, r_58_2, hr_56_0, hr_56_2, hr_58_0, hr_58_2, Sq063.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_2, r_56_4, r_58_2, r_58_4, hr_56_2, hr_56_4, hr_58_2, hr_58_4, Sq064.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_4, r_56_6, r_58_4, r_58_6, hr_56_4, hr_56_6, hr_58_4, hr_58_6, Sq065.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_6, r_56_8, r_58_6, r_58_8, hr_56_6, hr_56_8, hr_58_6, hr_58_8, Sq066.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_8, r_56_10, r_58_8, r_58_10, hr_56_8, hr_56_10, hr_58_8, hr_58_10, Sq067.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_10, r_56_12, r_58_10, r_58_12, hr_56_10, hr_56_12, hr_58_10, hr_58_12, Sq068.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_12, r_56_14, r_58_12, r_58_14, hr_56_12, hr_56_14, hr_58_12, hr_58_14, Sq069.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_14, r_56_16, r_58_14, r_58_16, hr_56_14, hr_56_16, hr_58_14, hr_58_16, Sq070.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_16, r_56_18, r_58_16, r_58_18, hr_56_16, hr_56_18, hr_58_16, hr_58_18, Sq071.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_18, r_56_20, r_58_18, r_58_20, hr_56_18, hr_56_20, hr_58_18, hr_58_20, Sq072.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_20, r_56_24, r_60_20, r_60_24, hr_56_20, hr_56_24, hr_60_20, hr_60_24, Sq073.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_24, r_56_28, r_60_24, r_60_28, hr_56_24, hr_56_28, hr_60_24, hr_60_28, Sq074.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_28, r_56_32, r_60_28, r_60_32, hr_56_28, hr_56_32, hr_60_28, hr_60_32, Sq075.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_32, r_56_36, r_60_32, r_60_36, hr_56_32, hr_56_36, hr_60_32, hr_60_36, Sq076.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_36, r_56_40, r_60_36, r_60_40, hr_56_36, hr_56_40, hr_60_36, hr_60_40, Sq077.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_40, r_56_48, r_64_40, r_64_48, hr_56_40, hr_56_48, hr_64_40, hr_64_48, Sq078.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_48, r_56_56, r_64_48, r_64_56, hr_56_48, hr_56_56, hr_64_48, hr_64_56, Sq079.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_56_56, r_56_60, r_60_56, r_60_60, hr_56_56, hr_56_60, hr_60_56, hr_60_60, Sq080.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_0, r_58_2, r_60_0, r_60_2, hr_58_0, hr_58_2, hr_60_0, hr_60_2, Sq081.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_2, r_58_4, r_60_2, r_60_4, hr_58_2, hr_58_4, hr_60_2, hr_60_4, Sq082.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_4, r_58_6, r_60_4, r_60_6, hr_58_4, hr_58_6, hr_60_4, hr_60_6, Sq083.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_6, r_58_8, r_60_6, r_60_8, hr_58_6, hr_58_8, hr_60_6, hr_60_8, Sq084.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_8, r_58_10, r_60_8, r_60_10, hr_58_8, hr_58_10, hr_60_8, hr_60_10, Sq085.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_10, r_58_12, r_60_10, r_60_12, hr_58_10, hr_58_12, hr_60_10, hr_60_12, Sq086.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_12, r_58_14, r_60_12, r_60_14, hr_58_12, hr_58_14, hr_60_12, hr_60_14, Sq087.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_14, r_58_16, r_60_14, r_60_16, hr_58_14, hr_58_16, hr_60_14, hr_60_16, Sq088.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_58_16, r_58_20, r_62_16, r_62_20, hr_58_16, hr_58_20, hr_62_16, hr_62_20, Sq089.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_0, r_60_2, r_62_0, r_62_2, hr_60_0, hr_60_2, hr_62_0, hr_62_2, Sq090.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_2, r_60_4, r_62_2, r_62_4, hr_60_2, hr_60_4, hr_62_2, hr_62_4, Sq091.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_4, r_60_6, r_62_4, r_62_6, hr_60_4, hr_60_6, hr_62_4, hr_62_6, Sq092.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_6, r_60_8, r_62_6, r_62_8, hr_60_6, hr_60_8, hr_62_6, hr_62_8, Sq093.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_8, r_60_10, r_62_8, r_62_10, hr_60_8, hr_60_10, hr_62_8, hr_62_10, Sq094.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_10, r_60_12, r_62_10, r_62_12, hr_60_10, hr_60_12, hr_62_10, hr_62_12, Sq095.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_12, r_60_14, r_62_12, r_62_14, hr_60_12, hr_60_14, hr_62_12, hr_62_14, Sq096.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_14, r_60_16, r_62_14, r_62_16, hr_60_14, hr_60_16, hr_62_14, hr_62_16, Sq097.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_20, r_60_24, r_64_20, r_64_24, hr_60_20, hr_60_24, hr_64_20, hr_64_24, Sq098.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_24, r_60_28, r_64_24, r_64_28, hr_60_24, hr_60_28, hr_64_24, hr_64_28, Sq099.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_28, r_60_32, r_64_28, r_64_32, hr_60_28, hr_60_32, hr_64_28, hr_64_32, Sq100.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_32, r_60_36, r_64_32, r_64_36, hr_60_32, hr_60_36, hr_64_32, hr_64_36, Sq101.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_36, r_60_40, r_64_36, r_64_40, hr_60_36, hr_60_40, hr_64_36, hr_64_40, Sq102.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_56, r_60_60, r_64_56, r_64_60, hr_60_56, hr_60_60, hr_64_56, hr_64_60, Sq103.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_60_60, r_60_64, r_64_60, r_64_64, hr_60_60, hr_60_64, hr_64_60, hr_64_64, Sq104.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_0, r_62_2, r_64_0, r_64_2, hr_62_0, hr_62_2, hr_64_0, hr_64_2, Sq105.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_2, r_62_4, r_64_2, r_64_4, hr_62_2, hr_62_4, hr_64_2, hr_64_4, Sq106.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_4, r_62_6, r_64_4, r_64_6, hr_62_4, hr_62_6, hr_64_4, hr_64_6, Sq107.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_6, r_62_8, r_64_6, r_64_8, hr_62_6, hr_62_8, hr_64_6, hr_64_8, Sq108.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_8, r_62_10, r_64_8, r_64_10, hr_62_8, hr_62_10, hr_64_8, hr_64_10, Sq109.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_10, r_62_12, r_64_10, r_64_12, hr_62_10, hr_62_12, hr_64_10, hr_64_12, Sq110.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_12, r_62_14, r_64_12, r_64_14, hr_62_12, hr_62_14, hr_64_12, hr_64_14, Sq111.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_14, r_62_16, r_64_14, r_64_16, hr_62_14, hr_62_16, hr_64_14, hr_64_16, Sq112.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_16, r_62_18, r_64_16, r_64_18, hr_62_16, hr_62_18, hr_64_16, hr_64_18, Sq113.sq_ok⟩
  | tail _ hmem =>
  cases hmem with
  | head =>
    exact ⟨r_62_18, r_62_20, r_64_18, r_64_20, hr_62_18, hr_62_20, hr_64_18, hr_64_20, Sq114.sq_ok⟩
  | tail _ hmem => exact False.elim (List.not_mem_nil hmem)

#print axioms covers_grid
#print axioms all_squares_ok
end Qutrit.Norm368
