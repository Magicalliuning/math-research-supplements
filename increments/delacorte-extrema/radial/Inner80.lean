import PerBoard
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Inner80
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin 15
private abbrev J := Fin 20
private def coeff : Array ℕ := #[0, 81, 40, 54, 40, 64, 26, 66, 40, 54, 32, 70, 24, 72, 30, 40, 40, 64, 24, 72, 32, 36, 30, 66, 24, 60, 36, 54, 24, 56, 16, 60, 32, 40, 32, 48, 24, 72, 36, 48, 32]
private def wt : Array ℤ := #[81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217, 239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281, 137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333, 81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321, 207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361, 81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[0, 640, 888, 1504, 1088, 2944, 1128, 2944, 2480, 3648, 1208, 6528, 1248, 3648, 4792, 4920, 1088, 7552, 1248, 8352, 4688, 3856, 1128, 11712, 3104, 4272, 5048, 7712, 928, 14112, 1008, 7072, 5176, 3648, 6120, 15776, 1248, 4272, 5848, 15008, 0, 12112, 0, 6256, 8672, 2408, 0, 16032, 1128, 7392, 2864, 6800, 0, 12112, 3544, 10912, 3184, 2048, 0, 26272, 0, 2192, 8512, 7072, 3648, 13792, 0, 5984, 2944, 15008, 0, 25432, 0, 2624, 9152, 6800, 3648, 15904, 0, 17312, 5048]
private def cols : Array ℤ := #[0, 324, 648, 1296, 1812, 3648, 4324, 5096, 7636, 10504, 11492, 12616, 14768, 21188, 31200]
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
  ⟨28, 27, 55, none, #[7712, 6912, 6112, 4512, 3904, 2368, 1920, 1568, 736, 232, 96, 96, 0, 800, 2944], #[10912, 9952, 8992, 7072, 6304, 4288, 3680, 3168, 1856, 872, 576, 416, 0, 0, 1024], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[928, 704, 480, 32, 0, 192, 320, 544, 1440, 2664, 3104, 3680, 4736, 8416, 14592], #[2048, 1664, 1280, 512, 320, 32, 0, 64, 480, 1224, 1504, 1920, 2656, 5536, 10592], #[], 144, 28⟩,
  ⟨30, 29, 59, none, #[14112, 13024, 11936, 9760, 8864, 6464, 5728, 5088, 3392, 2024, 1600, 1312, 640, 0, 128], #[26272, 24800, 23328, 20384, 19104, 15552, 14432, 13408, 10560, 8040, 7232, 6560, 5120, 2560, 0], #[], 32, 8⟩,
  ⟨31, 30, 61, none, #[1008, 768, 528, 48, 0, 144, 256, 464, 1312, 2488, 2912, 3472, 4496, 8096, 14160], #[2192, 1792, 1392, 592, 384, 48, 0, 48, 416, 1112, 1376, 1776, 2480, 5280, 10224], #[], 168, 30⟩,
  ⟨32, 31, 63, none, #[7072, 6304, 5536, 4000, 3424, 1984, 1568, 1248, 512, 104, 0, 32, 0, 960, 3328], #[7072, 6304, 5536, 4000, 3424, 1984, 1568, 1248, 512, 104, 0, 32, 0, 960, 3328], #[], 0, 16⟩,
  ⟨33, 32, 65, none, #[5176, 4520, 3864, 2552, 2088, 984, 680, 472, 72, 0, 8, 152, 344, 1864, 5016], #[0, 400, 640, 792, 8784, 960, 1032, 5208, 1040, 1112, 1104, 960, 1024, 880, 800], #[], 1112, 20⟩,
  ⟨34, 33, 67, none, #[3648, 3104, 2560, 1472, 1120, 352, 160, 64, 0, 264, 384, 640, 1056, 3136, 7072], #[5984, 5280, 4576, 3168, 2656, 1408, 1056, 800, 256, 40, 0, 96, 192, 1472, 4288], #[], 128, 16⟩,
  ⟨35, 34, 69, none, #[6120, 5408, 4696, 3272, 2752, 1480, 1120, 856, 288, 48, 0, 88, 168, 1408, 4168], #[15008, 13888, 12768, 10528, 9600, 7104, 6336, 5664, 3872, 2408, 1952, 1632, 896, 96, 0], #[], 280, 24⟩,
  ⟨36, 35, 71, none, #[15776, 14632, 13488, 11200, 10248, 7680, 6888, 6192, 4328, 2792, 2312, 1968, 1184, 264, 0], #[0, 336, 600, 576, 840, 1080, 720, 984, 10112, 768, 1032, 1368, 1272, 1416, 1464], #[], 1464, 12⟩,
  ⟨37, 36, 73, none, #[1248, 960, 672, 96, 0, 0, 64, 224, 928, 1960, 2336, 2848, 3776, 7136, 12864], #[2624, 2176, 1728, 832, 576, 96, 0, 0, 224, 776, 992, 1344, 1952, 4512, 9120], #[], 64, 36⟩,
  ⟨38, 37, 75, none, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 120, 192, 400, 720, 2560, 6160], #[6800, 6048, 5296, 3792, 3232, 1840, 1440, 1136, 448, 88, 0, 48, 48, 1088, 3568], #[], 120, 18⟩,
  ⟨39, 38, 77, none, #[5848, 5152, 4456, 3064, 2560, 1336, 992, 744, 224, 32, 0, 104, 216, 1536, 4408], #[0, 14680, 768, 1056, 1088, 1176, 7256, 1376, 1280, 3488, 1472, 1368, 1376, 1272, 1408], #[], 1472, 24⟩,
  ⟨40, 39, 79, none, #[15008, 13888, 12768, 10528, 9600, 7104, 6336, 5664, 3872, 2408, 1952, 1632, 896, 96, 0], #[17312, 16032, 14752, 12192, 11104, 8128, 7200, 6368, 4096, 2152, 1536, 1056, 0, 998400, 997184], #[], 160, 16⟩,
  ⟨21, 20, 41, some 62, #[4688, 4064, 3440, 2192, 1760, 752, 480, 304, 0, 24, 64, 240, 496, 2176, 5552], #[12112, 11104, 10096, 8080, 7264, 5104, 4448, 3888, 2432, 1304, 960, 752, 240, 0, 688], #[8512, 7672, 6832, 5152, 4504, 2848, 2360, 1968, 1016, 392, 216, 176, 0, 600, 2464], 72, 12⟩,
  ⟨22, 21, 43, some 65, #[3856, 3296, 2736, 1616, 1248, 432, 224, 112, 0, 216, 320, 560, 944, 2944, 6768], #[6256, 5536, 4816, 3376, 2848, 1552, 1184, 912, 320, 56, 0, 80, 144, 1344, 4048], #[13792, 12352, 11072, 8840, 0, 5568, 4808, 40, 2656, 1360, 992, 896, 256, 0, 544], 40, 10⟩,
  ⟨23, 22, 45, some 68, #[1128, 864, 600, 72, 0, 72, 160, 344, 1120, 2224, 2624, 3160, 4136, 7616, 13512], #[2408, 1984, 1560, 712, 480, 72, 0, 24, 320, 944, 1184, 1560, 2216, 4896, 9672], #[2944, 2464, 1984, 1024, 736, 160, 32, 0, 128, 584, 768, 1088, 1632, 4032, 8416], 96, 22⟩,
  ⟨24, 23, 47, some 71, #[11712, 10720, 9728, 7744, 6944, 4832, 4192, 3648, 2240, 1160, 832, 640, 160, 0, 800], #[16032, 14880, 13728, 11424, 10464, 7872, 7072, 6368, 4480, 2920, 2432, 2080, 1280, 320, 0], #[25432, 23696, 22032, 19256, 17784, 14208, 13520, 12304, 544, 7584, 6584, 5648, 4448, 2104, 0], 800, 8⟩,
  ⟨25, 24, 49, some 74, #[3104, 2608, 2112, 1120, 816, 192, 48, 0, 80, 488, 656, 960, 1472, 3792, 8064], #[7392, 6608, 5824, 4256, 3664, 2176, 1744, 1408, 624, 168, 48, 64, 0, 880, 3136], #[9152, 8280, 7408, 5664, 4984, 3232, 2712, 2288, 1240, 520, 312, 240, 0, 440, 2080], 96, 20⟩,
  ⟨26, 25, 51, some 77, #[4272, 3680, 3088, 1904, 1504, 592, 352, 208, 0, 120, 192, 400, 720, 2560, 6160], #[6800, 6048, 5296, 3792, 3232, 1840, 1440, 1136, 448, 88, 0, 48, 48, 1088, 3568], #[15904, 120, 12928, 10432, 9488, 6952, 120, 5344, 3696, 72, 1648, 1448, 736, 120, 0], 168, 12⟩,
  ⟨27, 26, 53, some 80, #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 48, 0, 16, 168, 376, 1936, 5144], #[12112, 11104, 10096, 8080, 7264, 5104, 4448, 3888, 2432, 1304, 960, 752, 240, 0, 688], #[5048, 4400, 3752, 2456, 2000, 920, 624, 424, 48, 0, 16, 168, 376, 1936, 5144], 16, 18⟩]
private def tests : Array Block.Menu := #[
  ⟨[], [], []⟩,
  ⟨[3, 4], [5, 6, 7], []⟩,
  ⟨[13], [14], []⟩,
  ⟨[3, 4, 5], [5, 6, 7], []⟩,
  ⟨[], [], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 13, 14], []⟩,
  ⟨[7, 8], [9, 10, 11], []⟩,
  ⟨[9, 10, 11, 12], [13, 14], []⟩,
  ⟨[12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], []⟩,
  ⟨[4, 5], [6, 7], []⟩,
  ⟨[8], [9, 10, 11, 12], []⟩,
  ⟨[5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14], []⟩,
  ⟨[13, 14], [12], []⟩,
  ⟨[8, 9, 10], [13], [12]⟩,
  ⟨[8], [10], [4, 13]⟩,
  ⟨[3, 4, 5], [5, 6, 7], [6, 7]⟩,
  ⟨[11, 12, 13], [13, 14], [8, 14]⟩,
  ⟨[6, 7, 8], [10, 11, 12], [12]⟩,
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
  decide (i.val ≠ 79 ∨ s.val < 13)
private def ok (i : Label 9) (s : Orbit) := decide (allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label 9) (s : Orbit), allowed i s = true →
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 81).all (fun i => (List.finRange 15).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap (q : Label 9 ≃ Cell 9) (condition : radius 9 (q 79) < 100) :
    siteScore q ≤ 298534 := by
  have okc : ∀ c : Cell 9, radius 9 c < 100 → (tag c).val < 13 := by decide +kernel
  have admissible (i : Label 9) : allowed i (tag (q i)) = true := by
    apply decide_eq_true
    by_cases a : i.val = 79
    · have e : i = 79 := Fin.ext a
      subst i
      exact Or.inr (okc _ condition)
    exact Or.inl a
  apply at_placement q 298534 allowed P L tag reps admissible (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Inner80
#check DelacorteRadialBound.Inner80.cap
#print axioms DelacorteRadialBound.Inner80.cap
