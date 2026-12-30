import PerBoard
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Off72
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2464, 3648, 1208, 6552, 1248, 3648, 4792, 4920, 1088, 7552, 1248, 8352, 4688, 3856, 1128, 11552, 3104, 4272, 5056, 7712, 928, 13920, 1008, 7096, 5192, 3648, 6144, 15424, 1248, 4272, 5872, 14720, 0, 11920, 0, 6280, 8672, 2392, 0, 15680, 1128, 7392, 2864, 6824, 0, 11920, 3544, 10912, 3184, 2032, 0, 25920, 0, 2176, 8512, 7096, 3648, 13600, 0, 6008, 2944, 14720, 0, 22976, 0, 2624, 9152, 6824, 3648, 15592, 0, 19776, 5056]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4340, 5096, 7636, 10504, 11468, 12616, 14768, 21380, 31552]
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
  ⟨28, 27, 55, none, #[7712, 6912, 6112, 4512, 3904, 2368, 1936, 1568, 736, 232, 72, 96, 0, 992, 3296], #[10912, 9952, 8992, 7072, 6304, 4288, 3696, 3168, 1856, 872, 552, 416, 0, 192, 1376], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 336, 544, 1440, 2664, 3080, 3680, 4736, 8608, 14944], #[2032, 1648, 1264, 496, 304, 16, 0, 48, 464, 1208, 1464, 1904, 2640, 5712, 10928], #[], 128, 28⟩,
  ⟨30, 29, 59, none, #[13920, 12832, 11744, 9568, 8672, 6272, 5552, 4896, 3200, 1832, 1384, 1120, 448, 0, 288], #[25920, 24448, 22976, 20032, 18752, 15200, 14096, 13056, 10208, 7688, 6856, 6208, 4768, 2400, 0], #[], 32, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 272, 464, 1312, 2488, 2888, 3472, 4496, 8288, 14512], #[2176, 1776, 1376, 576, 368, 32, 0, 32, 400, 1096, 1336, 1760, 2464, 5456, 10560], #[], 152, 30⟩,
  ⟨32, 31, 63, none, #[7096, 6328, 5560, 4024, 3448, 2008, 1608, 1272, 536, 128, 0, 56, 24, 1176, 3704], #[7096, 6328, 5560, 4024, 3448, 2008, 1608, 1272, 536, 128, 0, 56, 24, 1176, 3704], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5192, 4536, 3880, 2568, 2104, 1000, 712, 488, 88, 16, 0, 168, 360, 2072, 5384], #[0, 400, 640, 792, 8592, 960, 1032, 1048, 1040, 1112, 1128, 960, 1048, 880, 800], #[], 1128, 20⟩,
  ⟨34, 33, 67, none, #[3648, 3104, 2560, 1472, 1120, 352, 176, 64, 0, 264, 360, 640, 1056, 3328, 7424], #[6008, 5304, 4600, 3192, 2680, 1432, 1096, 824, 280, 64, 0, 120, 216, 1688, 4664], #[], 128, 16⟩,
  ⟨35, 34, 69, none, #[6144, 5432, 4720, 3296, 2776, 1504, 1160, 880, 312, 72, 0, 112, 192, 1624, 4544], #[14720, 13600, 12480, 10240, 9312, 6816, 6064, 5376, 3584, 2120, 1640, 1344, 608, 0, 64], #[], 208, 24⟩,
  ⟨36, 35, 71, none, #[15424, 14280, 13136, 10848, 9896, 7328, 6552, 5840, 3976, 2440, 1936, 1616, 832, 104, 0], #[0, 336, 576, 576, 816, 960, 720, 960, 7944, 768, 1008, 1208, 1152, 1256, 1304], #[], 1304, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 80, 224, 928, 1960, 2312, 2848, 3776, 7328, 13216], #[2624, 2176, 1728, 832, 576, 96, 16, 0, 224, 776, 968, 1344, 1952, 4704, 9472], #[], 96, 36⟩,
  ⟨38, 37, 75, none, #[4272, 3680, 3088, 1904, 1504, 592, 368, 208, 0, 120, 168, 400, 720, 2752, 6512], #[6824, 6072, 5320, 3816, 3256, 1864, 1480, 1160, 472, 112, 0, 72, 72, 1304, 3944], #[], 144, 18⟩,
  ⟨39, 38, 77, none, #[5872, 5176, 4480, 3088, 2584, 1360, 1032, 768, 248, 56, 0, 128, 240, 1752, 4784], #[0, 14488, 768, 1056, 1112, 1176, 7080, 1400, 1304, 1440, 1496, 1368, 1400, 1272, 1176], #[], 1496, 24⟩,
  ⟨40, 39, 79, none, #[14720, 13600, 12480, 10240, 9312, 6816, 6064, 5376, 3584, 2120, 1640, 1344, 608, 0, 64], #[19776, 18496, 17216, 14656, 13568, 10592, 9680, 8832, 6560, 4616, 3976, 3520, 2464, 1056, 0], #[], 64, 16⟩,
  ⟨21, 20, 41, some 62, #[4688, 4064, 3440, 2192, 1760, 752, 496, 304, 0, 24, 40, 240, 496, 2368, 5904], #[11920, 10912, 9904, 7888, 7072, 4912, 4272, 3696, 2240, 1112, 744, 560, 48, 0, 848], #[8512, 7672, 6832, 5152, 4504, 2848, 2376, 1968, 1016, 392, 192, 176, 0, 792, 2816], 72, 12⟩,
  ⟨22, 21, 43, some 65, #[3856, 3296, 2736, 1616, 1248, 432, 240, 112, 0, 216, 296, 560, 944, 3136, 7120], #[6280, 5560, 4840, 3400, 2872, 1576, 1224, 936, 344, 80, 0, 104, 168, 1560, 4424], #[13600, 12160, 10880, 8648, 0, 5376, 4632, 4008, 2464, 1168, 752, 704, 40, 0, 704], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 176, 344, 1120, 2224, 2600, 3160, 4136, 7808, 13864], #[2392, 1968, 1544, 696, 464, 56, 0, 8, 304, 928, 1144, 1544, 2200, 5072, 10008], #[2944, 2464, 1984, 1024, 736, 160, 48, 0, 128, 584, 744, 1088, 1632, 4224, 8768], 80, 22⟩,
  ⟨24, 23, 47, some 71, #[11552, 10560, 9568, 7584, 6784, 4672, 4048, 3488, 2080, 1000, 648, 480, 0, 32, 992], #[15680, 14528, 13376, 11072, 10112, 7520, 6736, 6016, 4128, 2568, 2056, 1728, 928, 160, 0], #[22976, 21240, 19600, 16800, 15352, 11872, 11080, 9872, 256, 5128, 4128, 3352, 2112, 0, 998056], 416, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 64, 0, 80, 488, 632, 960, 1472, 3984, 8416], #[7392, 6608, 5824, 4256, 3664, 2176, 1760, 1408, 624, 168, 24, 64, 0, 1072, 3488], #[9152, 8280, 7408, 5664, 4984, 3232, 2728, 2288, 1240, 520, 288, 240, 0, 632, 2432], 88, 20⟩,
  ⟨26, 25, 51, some 77, #[4272, 3680, 3088, 1904, 1504, 592, 368, 208, 0, 120, 168, 400, 720, 2752, 6512], #[6824, 6072, 5320, 3816, 3256, 1864, 1480, 1160, 472, 112, 0, 72, 72, 1304, 3944], #[15592, 0, 12616, 10120, 9152, 6640, 0, 5008, 3360, 1808, 1288, 1136, 400, 0, 272], 48, 12⟩,
  ⟨27, 26, 53, some 80, #[5056, 4408, 3760, 2464, 2008, 928, 648, 432, 56, 8, 0, 176, 384, 2136, 5504], #[11920, 10912, 9904, 7888, 7072, 4912, 4272, 3696, 2240, 1112, 744, 560, 48, 0, 848], #[5056, 4408, 3760, 2464, 2008, 928, 648, 432, 56, 8, 0, 176, 384, 2136, 5504], 8, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10, 11], []⟩,
  ⟨[9, 10, 11, 12], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], []⟩,
  ⟨[4, 5, 6], [6, 7], []⟩,
  ⟨[8, 9], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[8, 9, 10], [12, 13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[12, 13], [13, 14], [8, 13]⟩,
  ⟨[6, 7, 8], [10, 11, 12], [12]⟩,
  ⟨[8], [10], [1, 6, 13]⟩,
  ⟨[10], [13], [10]⟩]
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

private def allowed (i : Label 9) (s : Orbit) : Bool :=
  decide (i.val ≠ 71 ∨ s.val < 14)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 71) < 128) :
    siteScore q ≤ 298768 := by
  have okc : ∀ c : Cell 9, radius 9 c < 128 → (tag c).val < 14 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 71
    · have e : i = 71 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298768 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Off72
#check DelacorteRadialBound.Off72.cap
#print axioms DelacorteRadialBound.Off72.cap
