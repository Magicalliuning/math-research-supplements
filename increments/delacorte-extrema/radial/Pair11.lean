import Orbit

/- A checked orbit table. Equal radii may occur in distinct dihedral orbits.
   Prices were found by a relaxation and are used only through integer inequalities. -/
namespace DelacorteRadialBound.Pair11
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
private abbrev J := Fin 20
private abbrev Orbit := Fin 21
private def divs : J ↪ ℕ := ⟨fun j => j.val+41,by
  intro i j h; apply Fin.ext; change i.val+41 = j.val+41 at h; omega⟩
private def l : J ↪ Label 11 := ⟨fun j => ⟨j.val+40,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change i.val+40 = j.val+40 at u; omega⟩
private def r : J ↪ Label 11 := ⟨fun j => ⟨2*j.val+81,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change 2*i.val+81 = 2*j.val+81 at u; omega⟩
private def coeff : Array ℕ := #[
  0, 121, 60, 80, 60, 96, 40, 102, 60, 78, 48, 110, 40, 108,
  48, 64, 56, 112, 36, 108, 48, 60, 50, 110, 40, 80, 48, 72,
  48, 112, 32, 90, 48, 60, 48, 72, 36, 108, 54, 72, 48, 80,
  24, 84, 40, 48, 44, 92, 32, 84, 40, 64, 48, 104, 36, 80,
  48, 72, 56, 116, 32]
private def lo : Array ℤ := #[
  0, 0, 2, 0, 2, 4, 0, 2, 4, 0, 2, 6, 4, 0,
  6, 2, 4, 8, 6, 8, 10]
private def hi : Array ℤ := #[
  0, 2, 2, 4, 4, 4, 6, 6, 6, 8, 8, 6, 8, 10,
  8, 10, 10, 8, 10, 10, 10]
private def wt : Array ℤ := #[
  121, 181, 201, 241, 217, 301, 223, 301, 279, 325, 231, 401, 229, 331,
  361, 357, 233, 415, 229, 433, 363, 341, 231, 501, 297, 337, 351, 439,
  233, 541, 211, 405, 371, 341, 391, 551, 229, 343, 381, 541, 201, 535,
  205, 441, 487, 335, 213, 589, 307, 445, 377, 445, 225, 523, 407, 547,
  381, 349, 237, 721, 121, 271, 441, 405, 325, 521, 121, 401, 311, 547,
  121, 651, 121, 289, 441, 403, 333, 529, 121, 597, 351, 261, 121, 683,
  329, 265, 313, 501, 121, 703, 331, 395, 291, 273, 325, 637, 121, 415,
  449, 553, 121, 525, 121, 505, 595, 285, 121, 659, 121, 565, 309, 603,
  121, 535, 327, 409, 459, 297, 335, 869, 231]
private def rows : Array ℤ := #[
  0, 1200, 1600, 2704, 1920, 5464, 2040, 5464, 4320, 6928, 2304, 13440, 2232, 7336,
  9640, 9320, 2384, 14888, 2232, 16760, 9800, 8040, 2304, 24472, 5256, 7752, 8840, 17384,
  2384, 29448, 1800, 13848, 10440, 8040, 12440, 30808, 2232, 8200, 11440, 29448, 1600, 28632,
  1680, 17592, 22848, 7608, 1840, 37040, 5776, 18008, 11040, 18008, 2104, 27048, 14056, 30264,
  11440, 8680, 2544, 60152, 0, 3904, 17592, 13848, 6928, 26792, 0, 13440, 6008, 30264,
  0, 47208, 0, 4840, 17592, 13640, 7472, 27816, 0, 38352, 8840, 3504, 0, 52552,
  7200, 3664, 6136, 24472, 0, 56552, 7336, 12840, 4944, 4008, 6928, 44912, 0, 14888,
  18440, 31136, 0, 27304, 0, 24936, 38024, 4632, 0, 48520, 0, 33104, 5880, 39336,
  0, 28632, 7064, 14264, 19600, 5256, 7608, 89752, 2304]
private def level : Array ℤ := #[
  0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100,
  100, 104, 116, 128, 136, 164, 200]
private def cols : Array ℤ := #[
  0, 484, 968, 1936, 2420, 5096, 6012, 6936, 10188, 13896, 15172, 16512, 19240, 26660,
  26660, 28272, 33644, 39896, 44128, 59556, 84048]
private def groupFees : Array ℤ := #[
  160, 144, 168, 80, 600, 88, 208, 0, 240, 168, 128, 32, 208, 72,
  336, 96, 144, 136, 232, 0]
private def tags : Array Orbit := #[
  20, 19, 18, 16, 15, 13, 15, 16, 18, 19, 20, 19, 17, 14,
  12, 10, 9, 10, 12, 14, 17, 19, 18, 14, 11, 8, 7, 6,
  7, 8, 11, 14, 18, 16, 12, 8, 5, 4, 3, 4, 5, 8,
  12, 16, 15, 10, 7, 4, 2, 1, 2, 4, 7, 10, 15, 13,
  9, 6, 3, 1, 0, 1, 3, 6, 9, 13, 15, 10, 7, 4,
  2, 1, 2, 4, 7, 10, 15, 16, 12, 8, 5, 4, 3, 4,
  5, 8, 12, 16, 18, 14, 11, 8, 7, 6, 7, 8, 11, 14,
  18, 19, 17, 14, 12, 10, 9, 10, 12, 14, 17, 19, 20, 19,
  18, 16, 15, 13, 15, 16, 18, 19, 20]
private def metric : Array ℤ := #[
  0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100,
  100, 104, 116, 128, 136, 164, 200, 4, 0, 4, 4, 8, 20, 16,
  20, 32, 36, 40, 52, 52, 64, 72, 68, 80, 100, 100, 128, 164,
  8, 4, 0, 8, 4, 8, 20, 16, 20, 40, 36, 32, 40, 68,
  52, 64, 68, 72, 80, 100, 128, 16, 4, 8, 0, 4, 16, 4,
  8, 20, 16, 20, 40, 32, 36, 52, 40, 52, 80, 72, 100, 136,
  20, 8, 4, 4, 0, 4, 8, 4, 8, 20, 16, 20, 20, 40,
  32, 36, 40, 52, 52, 72, 100, 32, 20, 8, 16, 4, 0, 20,
  8, 4, 32, 20, 8, 16, 52, 20, 40, 36, 32, 40, 52, 72,
  36, 16, 20, 4, 8, 20, 0, 4, 16, 4, 8, 36, 20, 16,
  40, 20, 32, 68, 52, 80, 116, 40, 20, 16, 8, 4, 8, 4,
  0, 4, 8, 4, 16, 8, 20, 20, 16, 20, 40, 32, 52, 80,
  52, 32, 20, 20, 8, 4, 16, 4, 0, 20, 8, 4, 4, 32,
  8, 20, 16, 20, 20, 32, 52, 64, 36, 40, 16, 20, 32, 4,
  8, 20, 0, 4, 40, 16, 4, 36, 8, 20, 64, 40, 68, 104,
  68, 40, 36, 20, 16, 20, 8, 4, 8, 4, 0, 20, 4, 8,
  16, 4, 8, 36, 20, 40, 68, 72, 52, 32, 40, 20, 8, 36,
  16, 4, 40, 20, 0, 8, 52, 4, 32, 20, 8, 16, 20, 32,
  80, 52, 40, 32, 20, 16, 20, 8, 4, 16, 4, 8, 0, 20,
  4, 8, 4, 16, 8, 20, 40, 100, 64, 68, 36, 40, 52, 16,
  20, 32, 4, 8, 52, 20, 0, 40, 4, 16, 68, 36, 64, 100,
  100, 72, 52, 52, 32, 20, 40, 20, 8, 36, 16, 4, 4, 40,
  0, 20, 8, 4, 4, 8, 20, 104, 68, 64, 40, 36, 40, 20,
  16, 20, 8, 4, 32, 8, 4, 20, 0, 4, 40, 16, 36, 64,
  116, 80, 68, 52, 40, 36, 32, 20, 16, 20, 8, 20, 4, 16,
  8, 4, 0, 20, 4, 16, 36, 128, 100, 72, 80, 52, 32, 68,
  40, 20, 64, 36, 8, 16, 68, 4, 40, 20, 0, 8, 4, 8,
  136, 100, 80, 72, 52, 40, 52, 32, 20, 40, 20, 16, 8, 36,
  4, 16, 4, 8, 0, 4, 16, 164, 128, 100, 100, 72, 52, 80,
  52, 32, 68, 40, 20, 20, 64, 8, 36, 16, 4, 4, 0, 4,
  200, 164, 128, 136, 100, 72, 116, 80, 52, 104, 68, 32, 40, 100,
  20, 64, 36, 8, 16, 4, 0]
private def which (c : Cell 11) := tags[11*c.1.val+c.2.val]!
private def row (i : Label 11) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def rad (s : Orbit) := level[s.val]!
private def col (c : Cell 11) := price (which c)
private def charge (j : J) := groupFees[j.val]!
private def minSum (s t : Orbit) := metric[21*s.val+t.val]!
private theorem table : ∀ d : Fin (11*11+1), mass 11 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
private theorem checkRec : ∀ i : Label 11, (partialWeight coeff (i.val+1) 122 : ℤ) = wt[i.val]! := by
  apply all_fin; decide +kernel
private theorem wcheck (i : Label 11) : weight 11 i = wt[i.val]! :=
  (sum_weight table i).trans (checkRec i)
private theorem rcheck : ∀ a : Cell 11, radius 11 a = rad (which a) := by decide +kernel
private theorem prices : ∀ i : Label 11, ∀ s : Orbit, wt[i.val]! * rad s ≤ row i + price s := by
  decide +kernel
private theorem tag_check : ∀ a : Cell 11,
    lo[(which a).val]! = min |coord 11 a.1| |coord 11 a.2| ∧
    hi[(which a).val]! = max |coord 11 a.1| |coord 11 a.2| := by decide +kernel
private theorem table_check : ∀ i j : Orbit,
    minSum i j = (lo[i.val]! - lo[j.val]!)^2 + (hi[i.val]! - hi[j.val]!)^2 := by decide +kernel
private theorem geometry (a b : Cell 11) : minSum (which a) (which b) ≤
    (coord 11 a.1 + coord 11 b.1)^2 + (coord 11 a.2 + coord 11 b.2)^2 := by
  rw [table_check,(tag_check a).1,(tag_check b).1,(tag_check a).2,(tag_check b).2]
  exact cheapest _ _ _ _
private def ok (j : J) (s t : Orbit) :=
  decide (
    charge j + parityCharge 11 (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t)
private def page (j : J) := (List.finRange 21).all fun s => (List.finRange 21).all (ok j s)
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
private theorem page17 : page 17 = true := by decide +kernel
private theorem page18 : page 18 = true := by decide +kernel
private theorem page19 : page 19 = true := by decide +kernel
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
  · exact page17
  · exact page18
  · exact page19
private theorem bill (j : J) (s t : Orbit) :
    charge j + parityCharge 11 (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t := by
  have q := List.all_eq_true.mp (pages j) s (List.mem_finRange s)
  exact of_decide_eq_true (List.all_eq_true.mp q t (List.mem_finRange t))

theorem cap : OMA.S_oeis_a261177.a 11 ≤ 1103324 := by
  apply paired 11 1103324 row col divs l r charge (fun d _ => group_card _ _)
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
end DelacorteRadialBound.Pair11
#print axioms DelacorteRadialBound.Pair11.cap
