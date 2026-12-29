import Ledger
/- Price verification on all dihedral orbits. Each incidence has a nonnegative
   share. The general ledger checks that no label is charged twice. -/
namespace DelacorteRadialBound.Joint8
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
open Finset

private abbrev Orbit := Fin 10
private abbrev J := Fin 16
private def coeff : Array ℕ := #[0, 64, 32, 42, 32, 48, 20, 54, 32, 42, 24, 50, 20, 48, 24, 32, 32, 48, 18, 54, 24, 36, 20, 44, 16, 40, 24, 36, 24, 56, 16, 60, 32]
private def wt : Array ℤ := #[64, 96, 106, 128, 112, 158, 118, 160, 148, 168, 114, 210, 112, 174, 186, 192, 112, 218, 118, 224, 196, 166, 108, 258, 152, 168, 184, 230, 120, 278, 124, 224, 156, 144, 166, 270, 64, 150, 154, 256, 64, 272, 64, 198, 228, 140, 64, 290, 118, 208, 154, 200, 64, 254, 162, 262, 160, 152, 64, 354, 64, 156, 238, 224]
private def rows : Array ℤ := #[128, 448, 548, 976, 608, 1868, 716, 1968, 1528, 2368, 644, 4604, 608, 2668, 3268, 3568, 608, 5068, 716, 5416, 3792, 2268, 568, 7868, 1664, 2368, 3168, 5796, 768, 9636, 872, 5416, 1800, 1392, 2268, 8852, 128, 1596, 1732, 7720, 128, 9048, 128, 3908, 5648, 1288, 128, 10812, 716, 4488, 1732, 4024, 128, 8172, 2068, 8164, 1968, 1664, 128, 17660, 128, 1800, 6388, 5416]
private def cols : Array ℤ := #[0, 512, 1408, 2352, 3504, 6032, 6032, 7576, 11224, 17608]
private def rad : Array ℤ := #[2, 10, 18, 26, 34, 50, 50, 58, 74, 98]
private def reps : Array Vec := #[
  (1, 1),
  (1, 3),
  (3, 3),
  (1, 5),
  (3, 5),
  (1, 7),
  (5, 5),
  (3, 7),
  (5, 7),
  (7, 7)]
private def tags : Array Orbit := #[9, 8, 7, 5, 5, 7, 8, 9, 8, 6, 4, 3, 3, 4, 6, 8, 7, 4, 2, 1, 1, 2, 4, 7, 5, 3, 1, 0, 0, 1, 3, 5, 5, 3, 1, 0, 0, 1, 3, 5, 7, 4, 2, 1, 1, 2, 4, 7, 8, 6, 4, 3, 3, 4, 6, 8, 9, 8, 7, 5, 5, 7, 8, 9]
private def data : Array (Block 8) := #[
  ⟨22, 21, 43, none, #[1936, 1120, 688, 304, 128, 0, 0, 216, 1208, 3608], #[3512, 2440, 1752, 1112, 680, 40, 40, 0, 480, 2112], #[], 40, 10⟩,
  ⟨23, 22, 45, none, #[352, 0, 32, 112, 400, 1200, 1200, 1880, 3800, 7592], #[1008, 400, 176, 0, 32, 320, 320, 744, 2152, 5176], #[], 88, 22⟩,
  ⟨24, 23, 47, none, #[7352, 5800, 4632, 3512, 2600, 1000, 1000, 480, 0, 192], #[10232, 8424, 7000, 5624, 4456, 2344, 2344, 1568, 576, 0], #[], 32, 8⟩,
  ⟨25, 24, 49, none, #[1360, 656, 336, 64, 0, 96, 96, 424, 1640, 4376], #[4072, 2920, 2152, 1432, 920, 120, 120, 0, 320, 1712], #[], 80, 20⟩,
  ⟨26, 25, 51, none, #[2032, 1200, 752, 352, 160, 0, 0, 200, 1160, 3512], #[3624, 2536, 1832, 1176, 728, 56, 56, 0, 448, 2032], #[], 48, 12⟩,
  ⟨27, 26, 53, none, #[2800, 1840, 1264, 736, 416, 0, 0, 72, 776, 2744], #[0, 5856, 432, 504, 504, 576, 576, 504, 504, 888], #[], 576, 18⟩,
  ⟨28, 27, 55, none, #[5336, 4008, 3064, 2168, 1480, 328, 328, 32, 0, 864], #[7640, 6056, 4856, 3704, 2760, 1096, 1096, 544, 0, 96], #[], 0, 12⟩,
  ⟨29, 28, 57, none, #[528, 80, 16, 0, 192, 800, 800, 1384, 3112, 6616], #[1360, 656, 336, 64, 0, 96, 96, 424, 1640, 4376], #[], 64, 28⟩,
  ⟨30, 29, 59, none, #[9080, 7368, 6040, 4760, 3688, 1768, 1768, 1088, 288, 0], #[0, 14376, 320, 256, 416, 288, 512, 448, 544, 576], #[], 576, 8⟩,
  ⟨31, 30, 61, none, #[624, 144, 48, 0, 160, 704, 704, 1256, 2920, 6328], #[1488, 752, 400, 96, 0, 32, 32, 328, 1480, 4120], #[], 96, 30⟩,
  ⟨32, 31, 63, none, #[4968, 3688, 2792, 1944, 1304, 248, 248, 0, 64, 1072], #[4968, 3688, 2792, 1944, 1304, 248, 248, 0, 64, 1072], #[], 0, 16⟩,
  ⟨17, 16, 33, some 50, #[384, 0, 0, 48, 304, 1040, 1040, 1688, 3544, 7240], #[1104, 464, 208, 0, 0, 224, 224, 616, 1960, 4888], #[1424, 704, 368, 80, 0, 64, 64, 376, 1560, 4248], 32, 16⟩,
  ⟨18, 17, 35, some 53, #[4632, 3400, 2552, 1752, 1160, 200, 200, 0, 160, 1312], #[8312, 6664, 5400, 4184, 3176, 1384, 1384, 768, 96, 0], #[7664, 288, 4576, 3416, 2536, 928, 928, 512, 96, 0], 300, 6⟩,
  ⟨19, 18, 37, some 56, #[480, 48, 0, 0, 208, 848, 848, 1448, 3208, 6760], #[1296, 608, 304, 48, 0, 128, 128, 472, 1720, 4504], #[1648, 880, 496, 160, 32, 0, 0, 264, 1352, 3896], 36, 18⟩,
  ⟨20, 19, 39, some 59, #[4968, 3688, 2792, 1944, 1304, 248, 248, 0, 64, 1072], #[7208, 5672, 4520, 3416, 2520, 952, 952, 448, 0, 240], #[16952, 256, 12376, 10552, 8712, 5704, 5480, 4256, 2144, 0], 272, 8⟩,
  ⟨21, 20, 41, some 62, #[3400, 2344, 1672, 1048, 632, 24, 24, 0, 512, 2192], #[8504, 6840, 5560, 4328, 3304, 1480, 1480, 848, 144, 0], #[5912, 4520, 3512, 2552, 1800, 520, 520, 160, 0, 672], 288, 12⟩]
private def tests : Array Block.Menu := #[
  ⟨[5, 6], [7], []⟩,
  ⟨[1, 2], [3, 4], []⟩,
  ⟨[8], [9], []⟩,
  ⟨[3, 4], [7], []⟩,
  ⟨[5, 6], [7], []⟩,
  ⟨[4, 5, 6, 7], [0, 2, 3, 4, 7, 8], []⟩,
  ⟨[], [], []⟩,
  ⟨[2, 3], [4], []⟩,
  ⟨[8, 9], [0, 2, 3, 4, 5, 6, 7, 8], []⟩,
  ⟨[2, 3], [4, 5, 6], []⟩,
  ⟨[], [], []⟩,
  ⟨[1, 2], [3, 4], [4]⟩,
  ⟨[5, 6, 7, 8], [8, 9], [1, 8, 9]⟩,
  ⟨[2, 3], [4], [4, 5, 6]⟩,
  ⟨[5, 6, 7, 8], [8, 9], [1, 9]⟩,
  ⟨[5, 6, 7], [8, 9], [7, 8]⟩]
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
  #[11],
  #[12],
  #[13],
  #[14],
  #[15],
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
  #[],
  #[11],
  #[],
  #[12],
  #[],
  #[13],
  #[],
  #[14],
  #[],
  #[15],
  #[],
  #[0],
  #[],
  #[1],
  #[],
  #[2],
  #[],
  #[3],
  #[11],
  #[4],
  #[],
  #[5, 12],
  #[],
  #[6],
  #[13],
  #[7],
  #[],
  #[8, 14],
  #[],
  #[9],
  #[15],
  #[10]]
private def P (j : J) := data[j.val]?.getD ⟨1,0,1,none,#[],#[],#[],0,1⟩
private def L (j : J) := tests[j.val]?.getD ⟨[],[],[]⟩
private def tag (c : Cell 8) := tags[8*c.1.val+c.2.val]!
private def row (i : Label 8) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def cost (s : Orbit) := rad[s.val]!
private def menu (i : Label 8) := allocation[i.val]!.toList.toFinset

private theorem table : ∀ d : Fin (8*8+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label 8, (partialWeight coeff (i.val+1) 65 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 8) : weight 8 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)

private theorem actual : ∀ j, (P j).valid := by decide +kernel
private theorem geometry : ∀ c, Block.val reps (tag c).val = canon (pos 8 c) := by
  decide +kernel
private theorem radiusCheck : ∀ c, radius 8 c = cost (tag c) := by decide +kernel
private theorem lists : ∀ i, menu i = used P i := by decide +kernel
private def test (j : J) := Block.verify 10 reps (P j) (L j)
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

private def ok (i : Label 8) (s : Orbit) := decide (
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s)
private theorem feasible : ∀ (i : Label 8) (s : Orbit),
    (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + price s - wt[i.val]! * cost s := by
  have h : (List.finRange 64).all (fun i => (List.finRange 10).all (ok i)) = true := by decide +kernel
  intro i s
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) s (List.mem_finRange _))

theorem cap : OMA.S_oeis_a261177.a 8 ≤ 137734 := by
  apply local_to_global 137734 P L tag reps (fun i => wt[i.val]!) row price cost menu
    actual geometry radiusCheck wcheck lists checked feasible
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
end DelacorteRadialBound.Joint8
#check DelacorteRadialBound.Joint8.cap
#print axioms DelacorteRadialBound.Joint8.cap
