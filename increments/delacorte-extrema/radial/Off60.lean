import PerBoard
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Off60
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2480, 3608, 1208, 6512, 1248, 3608, 4792, 4920, 1088, 7464, 1248, 8264, 4664, 3816, 1128, 11624, 3104, 4232, 5048, 7624, 928, 14024, 1008, 7056, 5176, 3608, 6104, 15568, 1248, 4232, 5832, 14824, 0, 12024, 0, 6240, 8584, 2408, 0, 15824, 1128, 7328, 2864, 6784, 0, 12024, 3504, 10824, 3184, 2048, 0, 23624, 0, 2192, 8424, 7056, 3608, 13704, 0, 5968, 2944, 14824, 0, 25104, 0, 2624, 9064, 6784, 3608, 15776, 0, 19920, 5048]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4324, 5096, 7676, 10504, 11508, 12656, 14856, 21276, 31408]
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
  ⟨28, 27, 55, none, #[7624, 6824, 6024, 4424, 3816, 2280, 1832, 1480, 688, 144, 24, 48, 0, 800, 3064], #[10824, 9864, 8904, 6984, 6216, 4200, 3592, 3080, 1808, 784, 504, 368, 0, 0, 1144], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 320, 544, 1480, 2664, 3120, 3720, 4824, 8504, 14800], #[2048, 1664, 1280, 512, 320, 32, 0, 64, 520, 1224, 1520, 1960, 2744, 5624, 10800], #[], 144, 28⟩,
  ⟨30, 29, 59, none, #[14024, 12936, 11848, 9672, 8776, 6376, 5640, 5000, 3344, 1936, 1528, 1264, 640, 0, 248], #[23624, 22152, 20680, 17736, 16456, 12904, 11784, 10760, 7952, 5392, 4600, 3952, 2560, 0, 997560], #[], 0, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 256, 464, 1352, 2488, 2928, 3512, 4584, 8184, 14368], #[2192, 1792, 1392, 592, 384, 48, 0, 48, 456, 1112, 1392, 1816, 2568, 5368, 10432], #[], 168, 30⟩,
  ⟨32, 31, 63, none, #[7056, 6288, 5520, 3984, 3408, 1968, 1552, 1232, 536, 88, 0, 56, 72, 1032, 3520], #[7056, 6288, 5520, 3984, 3408, 1968, 1552, 1232, 536, 88, 0, 56, 72, 1032, 3520], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5176, 4520, 3864, 2552, 2088, 984, 680, 472, 112, 0, 24, 192, 432, 1952, 5224], #[0, 432, 640, 832, 8696, 960, 1072, 1048, 1040, 1152, 1128, 960, 1048, 880, 800], #[], 1152, 20⟩,
  ⟨34, 33, 67, none, #[3608, 3064, 2520, 1432, 1080, 312, 120, 24, 0, 224, 360, 640, 1104, 3184, 7240], #[5968, 5264, 4560, 3152, 2640, 1392, 1040, 784, 280, 24, 0, 120, 264, 1544, 4480], #[], 88, 16⟩,
  ⟨35, 34, 69, none, #[6104, 5392, 4680, 3256, 2736, 1464, 1104, 840, 312, 32, 0, 112, 240, 1480, 4360], #[14824, 13704, 12584, 10344, 9416, 6920, 6152, 5480, 3728, 2224, 1784, 1488, 800, 0, 24], #[], 208, 24⟩,
  ⟨36, 35, 71, none, #[15568, 14424, 13280, 10992, 10040, 7472, 6680, 5984, 4160, 2584, 2120, 1800, 1064, 144, 0], #[0, 336, 576, 576, 816, 960, 720, 960, 9848, 768, 1008, 1248, 1152, 3080, 1344], #[], 1344, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 64, 224, 968, 1960, 2352, 2888, 3864, 7224, 13072], #[2624, 2176, 1728, 832, 576, 96, 0, 0, 264, 776, 1008, 1384, 2040, 4600, 9328], #[], 64, 36⟩,
  ⟨38, 37, 75, none, #[4232, 3640, 3048, 1864, 1464, 552, 312, 168, 0, 80, 168, 400, 768, 2608, 6328], #[6784, 6032, 5280, 3776, 3216, 1824, 1424, 1120, 472, 72, 0, 72, 120, 1160, 3760], #[], 144, 18⟩,
  ⟨39, 38, 77, none, #[5832, 5136, 4440, 3048, 2544, 1320, 976, 728, 248, 16, 0, 128, 288, 1608, 4600], #[0, 14592, 768, 1096, 1112, 1176, 7168, 1400, 1304, 3400, 1496, 1368, 1400, 1272, 1488], #[], 1496, 24⟩,
  ⟨40, 39, 79, none, #[14824, 13704, 12584, 10344, 9416, 6920, 6152, 5480, 3728, 2224, 1784, 1488, 800, 0, 24], #[19920, 18640, 17360, 14800, 13712, 10736, 9808, 8976, 6744, 4760, 4160, 3704, 2696, 1096, 0], #[], 24, 16⟩,
  ⟨21, 20, 41, some 62, #[4664, 4040, 3416, 2168, 1736, 728, 456, 280, 16, 0, 56, 256, 560, 2240, 5736], #[12024, 11016, 10008, 7992, 7176, 5016, 4360, 3800, 2384, 1216, 888, 704, 240, 0, 808], #[8424, 7584, 6744, 5064, 4416, 2760, 2272, 1880, 968, 304, 144, 128, 0, 600, 2584], 48, 12⟩,
  ⟨22, 21, 43, some 65, #[3816, 3256, 2696, 1576, 1208, 392, 184, 72, 0, 176, 296, 560, 992, 2992, 6936], #[6240, 5520, 4800, 3360, 2832, 1536, 1168, 896, 344, 40, 0, 104, 216, 1416, 4240], #[13704, 12232, 10984, 8712, 0, 5480, 4680, 4112, 2608, 1232, 896, 848, 232, 0, 664], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 160, 344, 1160, 2224, 2640, 3200, 4224, 7704, 13720], #[2408, 1984, 1560, 712, 480, 72, 0, 24, 360, 944, 1200, 1600, 2304, 4984, 9880], #[2944, 2464, 1984, 1024, 736, 160, 32, 0, 168, 584, 784, 1128, 1720, 4120, 8624], 96, 22⟩,
  ⟨24, 23, 47, some 71, #[11624, 10632, 9640, 7656, 6856, 4744, 4104, 3560, 2192, 1072, 760, 592, 160, 0, 920], #[15824, 14672, 13520, 11216, 10256, 7664, 6864, 6160, 4312, 2712, 2240, 1912, 1160, 200, 0], #[25104, 23368, 21728, 18928, 17480, 14000, 13192, 12000, 520, 7256, 6296, 5480, 4328, 200, 0], 776, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 48, 0, 120, 488, 672, 1000, 1560, 3880, 8272], #[7328, 6544, 5760, 4192, 3600, 2112, 1680, 1344, 600, 104, 0, 40, 24, 904, 3280], #[9064, 8192, 7320, 5576, 4896, 3144, 2624, 2200, 1192, 432, 240, 192, 0, 440, 2200], 48, 20⟩,
  ⟨26, 25, 51, some 77, #[4232, 3640, 3048, 1864, 1464, 552, 312, 168, 0, 80, 168, 400, 768, 2608, 6328], #[6784, 6032, 5280, 3776, 3216, 1824, 1424, 1120, 472, 72, 0, 72, 120, 1160, 3760], #[15776, 80, 12800, 10264, 9336, 6824, 80, 5192, 3584, 32, 1512, 1360, 672, 80, 0], 128, 12⟩,
  ⟨27, 26, 53, some 80, #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 88, 0, 32, 208, 464, 2024, 5352], #[12024, 11016, 10008, 7992, 7176, 5016, 4360, 3800, 2384, 1216, 888, 704, 240, 0, 808], #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 88, 0, 32, 208, 464, 2024, 5352], 32, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10], []⟩,
  ⟨[9, 10, 11], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], []⟩,
  ⟨[4, 5], [6, 7], []⟩,
  ⟨[8, 9], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[8, 9], [13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[10, 11, 12, 13], [13, 14], [8, 13, 14]⟩,
  ⟨[7], [10, 11, 12], [12]⟩,
  ⟨[8, 9], [9, 10, 11, 12], [1, 6, 9, 13, 14]⟩,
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

private def allowed (i : Label 9) (s : Orbit) : Bool :=
  decide (i.val ≠ 59 ∨ s.val < 14)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 59) < 128) :
    siteScore q ≤ 298622 := by
  have okc : ∀ c : Cell 9, radius 9 c < 128 → (tag c).val < 14 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 59
    · have e : i = 59 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298622 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Off60
#check DelacorteRadialBound.Off60.cap
#print axioms DelacorteRadialBound.Off60.cap
