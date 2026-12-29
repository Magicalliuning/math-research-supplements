import Orbit

/- A checked orbit table. Equal radii may occur in distinct dihedral orbits.
   Prices were found by a relaxation and are used only through integer inequalities. -/
namespace DelacorteRadialBound.Pair10
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
private abbrev J := Fin 17
private abbrev Orbit := Fin 15
private def divs : J ↪ ℕ := ⟨fun j => j.val+34,by
  intro i j h; apply Fin.ext; change i.val+34 = j.val+34 at h; omega⟩
private def l : J ↪ Label 10 := ⟨fun j => ⟨j.val+33,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change i.val+33 = j.val+33 at u; omega⟩
private def r : J ↪ Label 10 := ⟨fun j => ⟨2*j.val+67,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change 2*i.val+67 = 2*j.val+67 at u; omega⟩
private def coeff : Array ℕ := #[
  0, 100, 50, 66, 50, 80, 32, 84, 48, 66, 40, 90, 32, 84,
  42, 48, 48, 80, 30, 90, 40, 48, 40, 88, 32, 80, 36, 54,
  36, 84, 24, 90, 48, 60, 32, 48, 24, 72, 36, 48, 32, 80,
  24, 84, 40, 48, 44, 92, 32, 84, 40]
private def lo : Array ℤ := #[
  1, 1, 3, 1, 3, 1, 5, 3, 5, 1, 3, 7, 5, 7,
  9]
private def hi : Array ℤ := #[
  1, 3, 3, 5, 5, 7, 5, 7, 7, 9, 9, 7, 9, 9,
  9]
private def wt : Array ℤ := #[
  100, 150, 166, 200, 180, 248, 184, 248, 232, 270, 190, 330, 184, 276,
  294, 296, 180, 344, 190, 360, 298, 280, 188, 410, 260, 270, 286, 362,
  184, 440, 190, 344, 316, 262, 312, 450, 172, 276, 298, 440, 180, 446,
  184, 370, 408, 282, 192, 490, 268, 390, 246, 320, 100, 398, 270, 410,
  256, 234, 100, 562, 100, 240, 364, 344, 264, 438, 100, 312, 254, 444,
  100, 530, 100, 222, 374, 326, 274, 416, 100, 488, 286, 230, 100, 564,
  260, 234, 250, 418, 100, 584, 268, 332, 256, 242, 270, 538, 100, 360,
  382, 480]
private def rows : Array ℤ := #[
  200, 700, 860, 1632, 1112, 3488, 1216, 3488, 2720, 4668, 1372, 9332, 1216, 5048,
  6380, 6544, 1112, 10584, 1372, 12024, 6708, 5344, 1320, 17084, 4088, 4668, 5788, 12204,
  1216, 20264, 1372, 10584, 8184, 4204, 7856, 21564, 968, 5048, 6708, 20264, 1112, 21044,
  1216, 12972, 16872, 5492, 1424, 26764, 4552, 14964, 3388, 8512, 200, 15812, 4668, 17084,
  3888, 2788, 200, 36956, 200, 3088, 12384, 10584, 4320, 20052, 200, 7856, 3788, 20784,
  200, 31964, 200, 2380, 13364, 9004, 4900, 17720, 200, 26504, 5788, 2652, 200, 37280,
  4088, 2788, 3588, 17932, 200, 40520, 4552, 9504, 3888, 3188, 4668, 33068, 200, 12024,
  14148, 25464]
private def level : Array ℤ := #[
  2, 10, 18, 26, 34, 50, 50, 58, 74, 82, 90, 98, 106, 130,
  162]
private def cols : Array ℤ := #[
  0, 800, 2128, 3568, 5168, 8912, 8912, 10992, 15376, 17728, 20376, 23288, 26376, 36936,
  54088]
private def groupFees : Array ℤ := #[
  80, 336, 0, 144, 144, 128, 0, 160, 48, 128, 128, 368, 104, 184,
  64, 168, 80]
private def tags : Array Orbit := #[
  14, 13, 12, 10, 9, 9, 10, 12, 13, 14, 13, 11, 8, 7,
  5, 5, 7, 8, 11, 13, 12, 8, 6, 4, 3, 3, 4, 6,
  8, 12, 10, 7, 4, 2, 1, 1, 2, 4, 7, 10, 9, 5,
  3, 1, 0, 0, 1, 3, 5, 9, 9, 5, 3, 1, 0, 0,
  1, 3, 5, 9, 10, 7, 4, 2, 1, 1, 2, 4, 7, 10,
  12, 8, 6, 4, 3, 3, 4, 6, 8, 12, 13, 11, 8, 7,
  5, 5, 7, 8, 11, 13, 14, 13, 12, 10, 9, 9, 10, 12,
  13, 14]
private def metric : Array ℤ := #[
  0, 4, 8, 16, 20, 36, 32, 40, 52, 64, 68, 72, 80, 100,
  128, 4, 0, 4, 4, 8, 16, 20, 20, 32, 36, 40, 52, 52,
  72, 100, 8, 4, 0, 8, 4, 20, 8, 16, 20, 40, 36, 32,
  40, 52, 72, 16, 4, 8, 0, 4, 4, 16, 8, 20, 16, 20,
  40, 32, 52, 80, 20, 8, 4, 4, 0, 8, 4, 4, 8, 20,
  16, 20, 20, 32, 52, 36, 16, 20, 4, 8, 0, 20, 4, 16,
  4, 8, 36, 20, 40, 68, 32, 20, 8, 16, 4, 20, 0, 8,
  4, 32, 20, 8, 16, 20, 32, 40, 20, 16, 8, 4, 4, 8,
  0, 4, 8, 4, 16, 8, 20, 40, 52, 32, 20, 20, 8, 16,
  4, 4, 0, 20, 8, 4, 4, 8, 20, 64, 36, 40, 16, 20,
  4, 32, 8, 20, 0, 4, 40, 16, 36, 64, 68, 40, 36, 20,
  16, 8, 20, 4, 8, 4, 0, 20, 4, 16, 36, 72, 52, 32,
  40, 20, 36, 8, 16, 4, 40, 20, 0, 8, 4, 8, 80, 52,
  40, 32, 20, 20, 16, 8, 4, 16, 4, 8, 0, 4, 16, 100,
  72, 52, 52, 32, 40, 20, 20, 8, 36, 16, 4, 4, 0, 4,
  128, 100, 72, 80, 52, 68, 32, 40, 20, 64, 36, 8, 16, 4,
  0]
private def which (c : Cell 10) := tags[10*c.1.val+c.2.val]!
private def row (i : Label 10) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def rad (s : Orbit) := level[s.val]!
private def col (c : Cell 10) := price (which c)
private def charge (j : J) := groupFees[j.val]!
private def minSum (s t : Orbit) := metric[15*s.val+t.val]!
private theorem table : ∀ d : Fin (10*10+1), mass 10 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label 10, (partialWeight coeff (i.val+1) 101 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 10) : weight 10 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)
private theorem rcheck : ∀ a : Cell 10, radius 10 a = rad (which a) := by decide +kernel
private theorem prices : ∀ i : Label 10, ∀ s : Orbit, wt[i.val]! * rad s ≤ row i + price s := by
  decide +kernel
private theorem tag_check : ∀ a : Cell 10,
    lo[(which a).val]! = min |coord 10 a.1| |coord 10 a.2| ∧
    hi[(which a).val]! = max |coord 10 a.1| |coord 10 a.2| := by decide +kernel
private theorem table_check : ∀ i j : Orbit,
    minSum i j = (lo[i.val]! - lo[j.val]!)^2 + (hi[i.val]! - hi[j.val]!)^2 := by decide +kernel
private theorem geometry (a b : Cell 10) : minSum (which a) (which b) ≤
    (coord 10 a.1 + coord 10 b.1)^2 + (coord 10 a.2 + coord 10 b.2)^2 := by
  rw [table_check,(tag_check a).1,(tag_check b).1,(tag_check a).2,(tag_check b).2]
  exact cheapest _ _ _ _
private def ok (j : J) (s t : Orbit) :=
  decide (
    charge j + parityCharge 10 (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t)
private def page (j : J) := (List.finRange 15).all fun s => (List.finRange 15).all (ok j s)
private theorem page0 : page 0 = true := by decide +kernel
private theorem page1 : page 1 = true := by decide +kernel
private theorem page2 : page 2 = true := by decide +kernel
private theorem page3 : page 3 = true := by decide +kernel
private theorem page4 : page 4 = true := by decide +kernel
private theorem page5 : page 5 = true := by decide +kernel
private theorem page6 : page 6 = true := by decide +kernel
private theorem page7 : page 7 = true := by decide +kernel
private theorem page8 : page 8 = true := by decide +kernel
private theorem page9 : page 9 = true := by decide +kernel
private theorem page10 : page 10 = true := by decide +kernel
private theorem page11 : page 11 = true := by decide +kernel
private theorem page12 : page 12 = true := by decide +kernel
private theorem page13 : page 13 = true := by decide +kernel
private theorem page14 : page 14 = true := by decide +kernel
private theorem page15 : page 15 = true := by decide +kernel
private theorem page16 : page 16 = true := by decide +kernel
private theorem pages (j : J) : page j = true := by
  fin_cases j
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
private theorem bill (j : J) (s t : Orbit) :
    charge j + parityCharge 10 (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t := by
  have q := List.all_eq_true.mp (pages j) s (List.mem_finRange s)
  exact of_decide_eq_true (List.all_eq_true.mp q t (List.mem_finRange t))

theorem cap : OMA.S_oeis_a261177.a 10 ≤ 594160 := by
  apply paired 10 594160 row col divs l r charge (fun d _ => group_card _ _)
  · intro i c
    rw [wcheck,rcheck]; exact prices _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j a b
    rw [wcheck,wcheck,rcheck,rcheck]
    exact (bill j (which a) (which b)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (geometry a b) (by positivity)) _)
  · decide +kernel
end DelacorteRadialBound.Pair10
#print axioms DelacorteRadialBound.Pair10.cap
