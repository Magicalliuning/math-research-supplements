import Ledger
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Joint9
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2480, 3648, 1208, 6576, 1248, 3648, 4864, 4992, 1088, 7528, 1248, 8328, 4736, 3856, 1128, 11528, 3104, 4272, 5120, 7688, 928, 13896, 1008, 7120, 5248, 3648, 6168, 15400, 1248, 4272, 5896, 14696, 0, 11896, 0, 6304, 8648, 2408, 0, 15656, 1128, 7392, 2864, 6848, 0, 11896, 3544, 10888, 3184, 2048, 0, 25896, 0, 2192, 8488, 7120, 3648, 13632, 0, 6032, 2944, 14696, 0, 24896, 0, 2624, 9128, 6848, 3648, 15664, 0, 19752, 5120]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4324, 5096, 7636, 10432, 11444, 12560, 14792, 21404, 31576]
private def rad : Array ℤ := #[0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100, 128]
private def reps : Array Vec := #[
  (0, 0),
  (0, 2),
  (2, 2),
  (0, 4),
  (2, 4),
  (4, 4),
  (0, 6),
  (2, 6),
  (4, 6),
  (0, 8),
  (2, 8),
  (6, 6),
  (4, 8),
  (6, 8),
  (8, 8)]
private def tags : Array Orbit := #[14, 13, 12, 10, 9, 10, 12, 13, 14, 13, 11, 8, 7, 6, 7, 8, 11, 13, 12, 8, 5, 4, 3, 4, 5, 8, 12, 10, 7, 4, 2, 1, 2, 4, 7, 10, 9, 6, 3, 1, 0, 1, 3, 6, 9, 10, 7, 4, 2, 1, 2, 4, 7, 10, 12, 8, 5, 4, 3, 4, 5, 8, 12, 13, 11, 8, 7, 6, 7, 8, 11, 13, 14, 13, 12, 10, 9, 10, 12, 13, 14]
private def data : Array (Block 9) := #[
  ⟨28, 27, 55, none, #[7688, 6888, 6088, 4488, 3880, 2344, 1896, 1544, 712, 136, 24, 16, 0, 992, 3296], #[10888, 9928, 8968, 7048, 6280, 4264, 3656, 3144, 1832, 776, 504, 336, 0, 192, 1376], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 320, 544, 1440, 2592, 3056, 3624, 4760, 8632, 14968], #[2048, 1664, 1280, 512, 320, 32, 0, 64, 480, 1152, 1456, 1864, 2680, 5752, 10968], #[], 144, 28⟩,
  ⟨30, 29, 59, none, #[13896, 12808, 11720, 9544, 8648, 6248, 5512, 4872, 3176, 1736, 1336, 1040, 448, 0, 288], #[25896, 24424, 22952, 20008, 18728, 15176, 14056, 13032, 10184, 7592, 6808, 6128, 4768, 2400, 0], #[], 32, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 256, 464, 1312, 2416, 2864, 3416, 4520, 8312, 14536], #[2192, 1792, 1392, 592, 384, 48, 0, 48, 416, 1040, 1328, 1720, 2504, 5496, 10600], #[], 168, 30⟩,
  ⟨32, 31, 63, none, #[7120, 6352, 5584, 4048, 3472, 2032, 1616, 1296, 560, 80, 0, 24, 72, 1224, 3752], #[7120, 6352, 5584, 4048, 3472, 2032, 1616, 1296, 560, 80, 0, 24, 72, 1224, 3752], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5248, 4592, 3936, 2624, 2160, 1056, 752, 544, 144, 0, 32, 168, 440, 2152, 5464], #[0, 464, 640, 864, 8616, 960, 1104, 1072, 1040, 1184, 1152, 1016, 1104, 936, 856], #[], 1184, 20⟩,
  ⟨34, 33, 67, none, #[3648, 3104, 2560, 1472, 1120, 352, 160, 64, 0, 192, 336, 584, 1080, 3352, 7448], #[6032, 5328, 4624, 3216, 2704, 1456, 1104, 848, 304, 16, 0, 88, 264, 1736, 4712], #[], 128, 16⟩,
  ⟨35, 34, 69, none, #[6168, 5456, 4744, 3320, 2800, 1528, 1168, 904, 336, 24, 0, 80, 240, 1672, 4592], #[14696, 13576, 12456, 10216, 9288, 6792, 6024, 5352, 3560, 2024, 1592, 1264, 608, 0, 64], #[], 176, 24⟩,
  ⟨36, 35, 71, none, #[15400, 14256, 13112, 10824, 9872, 7304, 6512, 5816, 3952, 2344, 1888, 1536, 832, 104, 0], #[0, 336, 576, 576, 816, 960, 720, 960, 9704, 768, 1008, 1208, 1152, 1256, 1304], #[], 1304, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 64, 224, 928, 1888, 2288, 2792, 3800, 7352, 13240], #[2624, 2176, 1728, 832, 576, 96, 0, 0, 224, 704, 944, 1288, 1976, 4728, 9496], #[], 64, 36⟩,
  ⟨38, 37, 75, none, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 48, 144, 344, 744, 2776, 6536], #[6848, 6096, 5344, 3840, 3280, 1888, 1488, 1184, 496, 64, 0, 40, 120, 1352, 3992], #[], 112, 18⟩,
  ⟨39, 38, 77, none, #[5896, 5200, 4504, 3112, 2608, 1384, 1040, 792, 272, 8, 0, 96, 288, 1800, 4832], #[0, 14512, 768, 1128, 1136, 1232, 7096, 1424, 1328, 3248, 1520, 1424, 1424, 1328, 1232], #[], 1520, 24⟩,
  ⟨40, 39, 79, none, #[14696, 13576, 12456, 10216, 9288, 6792, 6024, 5352, 3560, 2024, 1592, 1264, 608, 0, 64], #[19752, 18472, 17192, 14632, 13544, 10568, 9640, 8808, 6536, 4520, 3928, 3440, 2464, 1056, 0], #[], 64, 16⟩,
  ⟨21, 20, 41, some 62, #[4736, 4112, 3488, 2240, 1808, 800, 528, 352, 48, 0, 64, 232, 568, 2440, 5976], #[11896, 10888, 9880, 7864, 7048, 4888, 4232, 3672, 2216, 1016, 696, 480, 48, 0, 848], #[8488, 7648, 6808, 5128, 4480, 2824, 2336, 1944, 992, 296, 144, 96, 0, 792, 2816], 48, 12⟩,
  ⟨22, 21, 43, some 65, #[3856, 3296, 2736, 1616, 1248, 432, 224, 112, 0, 144, 272, 504, 968, 3160, 7144], #[6304, 5584, 4864, 3424, 2896, 1600, 1232, 960, 368, 32, 0, 72, 216, 1608, 4472], #[13632, 12128, 10912, 8608, 8, 5408, 4576, 4016, 2496, 1056, 736, 624, 40, 0, 704], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 160, 344, 1120, 2152, 2576, 3104, 4160, 7832, 13888], #[2408, 1984, 1560, 712, 480, 72, 0, 24, 320, 872, 1136, 1504, 2240, 5112, 10048], #[2944, 2464, 1984, 1024, 736, 160, 32, 0, 128, 512, 720, 1032, 1656, 4248, 8792], 96, 22⟩,
  ⟨24, 23, 47, some 71, #[11528, 10536, 9544, 7560, 6760, 4648, 4008, 3464, 2056, 904, 600, 400, 0, 32, 992], #[15656, 14504, 13352, 11048, 10088, 7496, 6696, 5992, 4104, 2472, 2008, 1648, 928, 160, 0], #[24896, 23160, 21520, 18720, 17272, 13792, 12984, 11792, 416, 6976, 6024, 5216, 4056, 1944, 0], 576, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 48, 0, 80, 416, 608, 904, 1496, 4008, 8440], #[7392, 6608, 5824, 4256, 3664, 2176, 1744, 1408, 624, 96, 0, 8, 24, 1096, 3512], #[9128, 8256, 7384, 5640, 4960, 3208, 2688, 2264, 1216, 424, 240, 160, 0, 632, 2432], 48, 20⟩,
  ⟨26, 25, 51, some 77, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 48, 144, 344, 744, 2776, 6536], #[6848, 6096, 5344, 3840, 3280, 1888, 1488, 1184, 496, 64, 0, 40, 120, 1352, 3992], #[15664, 48, 12688, 10120, 9200, 6656, 40, 5056, 3408, 0, 1312, 1096, 472, 40, 312], 88, 12⟩,
  ⟨27, 26, 53, some 80, #[5120, 4472, 3824, 2528, 2072, 992, 696, 496, 120, 0, 40, 184, 472, 2224, 5592], #[11896, 10888, 9880, 7864, 7048, 4888, 4232, 3672, 2216, 1016, 696, 480, 48, 0, 848], #[5120, 4472, 3824, 2528, 2072, 992, 696, 496, 120, 0, 40, 184, 472, 2224, 5592], 40, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10, 11], []⟩,
  ⟨[9, 10, 11], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], []⟩,
  ⟨[4, 5], [6, 7], []⟩,
  ⟨[8, 9], [9, 10, 11], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[9], [13], [12]⟩,
  ⟨[8], [9, 10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[11, 12, 13], [13, 14], [8, 14]⟩,
  ⟨[7], [10, 11, 12], [12]⟩,
  ⟨[8, 9], [9, 10, 11], [1, 6, 9, 13]⟩,
  ⟨[9], [13], [9]⟩]
private def allocation : Array (Array J) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[13],
  #[14],
  #[15],
  #[16],
  #[17],
  #[18],
  #[19],
  #[0],
  #[1],
  #[2],
  #[3],
  #[4],
  #[5],
  #[6],
  #[7],
  #[8],
  #[9],
  #[10],
  #[11],
  #[12],
  #[],
  #[13],
  #[],
  #[14],
  #[],
  #[15],
  #[],
  #[16],
  #[],
  #[17],
  #[],
  #[18],
  #[],
  #[19],
  #[],
  #[0],
  #[],
  #[1],
  #[],
  #[2],
  #[],
  #[3],
  #[13],
  #[4],
  #[],
  #[5, 14],
  #[],
  #[6],
  #[15],
  #[7],
  #[],
  #[8, 16],
  #[],
  #[9],
  #[17],
  #[10],
  #[],
  #[11, 18],
  #[],
  #[12],
  #[19]]
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell 9) := tags[9*c.1.val+c.2.val]!
private def row (i : Label 9) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label 9) := allocation[i.val]!.toList.toFinset

private theorem table : ∀ d : Fin (9*9+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label 9, (partialWeight coeff (i.val+1) 82 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 9) : weight 9 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos 9 c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius 9 c = cost (tag c) := by decide +kernel
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify 15 reps (P j) (L j)
private theorem local0 : test 0 = true := by decide +kernel
private theorem local1 : test 1 = true := by decide +kernel
private theorem local2 : test 2 = true := by decide +kernel
private theorem local3 : test 3 = true := by decide +kernel
private theorem local4 : test 4 = true := by decide +kernel
private theorem local5 : test 5 = true := by decide +kernel
private theorem local6 : test 6 = true := by decide +kernel
private theorem local7 : test 7 = true := by decide +kernel
private theorem local8 : test 8 = true := by decide +kernel
private theorem local9 : test 9 = true := by decide +kernel
private theorem local10 : test 10 = true := by decide +kernel
private theorem local11 : test 11 = true := by decide +kernel
private theorem local12 : test 12 = true := by decide +kernel
private theorem local13 : test 13 = true := by decide +kernel
private theorem local14 : test 14 = true := by decide +kernel
private theorem local15 : test 15 = true := by decide +kernel
private theorem local16 : test 16 = true := by decide +kernel
private theorem local17 : test 17 = true := by decide +kernel
private theorem local18 : test 18 = true := by decide +kernel
private theorem local19 : test 19 = true := by decide +kernel
private theorem checked (j : J) : test j = true := by
  fin_cases j
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7
  · exact local8
  · exact local9
  · exact local10
  · exact local11
  · exact local12
  · exact local13
  · exact local14
  · exact local15
  · exact local16
  · exact local17
  · exact local18
  · exact local19

private def ok (i : Label 9) (s : Orbit) := decide (
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label 9) (s : Orbit),
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap : OMA.S_oeis_a261177.a 9 ≤ 299214 := by
  apply local_to_global 299214 P L tag reps (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Joint9
#check DelacorteRadialBound.Joint9.cap
#print axioms DelacorteRadialBound.Joint9.cap
