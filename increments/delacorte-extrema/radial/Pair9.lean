import DelacorteRadialPairs
import DelacorteRadialGroupSize

/- A checked orbit table. Equal radii may occur in distinct dihedral orbits.
   Prices were found by a relaxation and are used only through integer inequalities. -/
namespace DelacorteRadialBound.Pair9
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
private abbrev J := Fin 13
private abbrev Orbit := Fin 15
private def divs : J ↪ ℕ := ⟨fun j => j.val+28,by
  intro i j h; apply Fin.ext; change i.val+28 = j.val+28 at h; omega⟩
private def l : J ↪ Label 9 := ⟨fun j => ⟨j.val+27,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change i.val+27 = j.val+27 at u; omega⟩
private def r : J ↪ Label 9 := ⟨fun j => ⟨2*j.val+55,by have := j.isLt; omega⟩,by
  intro i j h; apply Fin.ext
  have u := congrArg Fin.val h
  change 2*i.val+55 = 2*j.val+55 at u; omega⟩
private def wt : Array ℤ := #[
  81, 121, 135, 161, 145, 201, 147, 201, 189, 217, 151, 265, 153, 217,
  239, 241, 145, 279, 153, 289, 237, 221, 147, 329, 205, 229, 243, 281,
  137, 353, 141, 273, 245, 217, 259, 367, 153, 229, 255, 361, 81, 333,
  81, 261, 293, 187, 81, 369, 147, 277, 199, 269, 81, 333, 215, 321,
  207, 177, 81, 449, 81, 181, 291, 273, 217, 341, 81, 257, 201, 361,
  81, 431, 81, 193, 299, 269, 217, 357, 81, 401, 243]
private def rows : Array ℤ := #[
  0, 640, 872, 1488, 1072, 2928, 1112, 2928, 2448, 3592, 1192, 6552, 1232, 3592,
  4800, 4928, 1072, 7504, 1232, 8304, 4672, 3800, 1112, 11504, 3088, 4216, 5056, 7664,
  912, 13904, 992, 7096, 5192, 3592, 6144, 15304, 1232, 4216, 5872, 14704, 0, 11904,
  0, 6280, 8624, 2376, 0, 15504, 1112, 7368, 2848, 6824, 0, 11904, 3488, 10864,
  3168, 2016, 0, 25744, 0, 2160, 8464, 7096, 3592, 12704, 0, 6008, 2928, 14704,
  0, 23440, 0, 2608, 9104, 6824, 3592, 14304, 0, 19600, 5056]
private def level : Array ℤ := #[
  0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100,
  128]
private def cols : Array ℤ := #[
  0, 324, 648, 1296, 1828, 3664, 4356, 5112, 7692, 10496, 11468, 12584, 14816, 21396,
  31728]
private def groupFees : Array ℤ := #[
  0, 128, 32, 152, 0, 216, 88, 176, 48, 96, 112, 192, 64]
private def tags : Array Orbit := #[
  14, 13, 12, 10, 9, 10, 12, 13, 14, 13, 11, 8, 7, 6,
  7, 8, 11, 13, 12, 8, 5, 4, 3, 4, 5, 8, 12, 10,
  7, 4, 2, 1, 2, 4, 7, 10, 9, 6, 3, 1, 0, 1,
  3, 6, 9, 10, 7, 4, 2, 1, 2, 4, 7, 10, 12, 8,
  5, 4, 3, 4, 5, 8, 12, 13, 11, 8, 7, 6, 7, 8,
  11, 13, 14, 13, 12, 10, 9, 10, 12, 13, 14]
private def metric : Array ℤ := #[
  0, 4, 8, 16, 20, 32, 36, 40, 52, 64, 68, 72, 80, 100,
  128, 4, 0, 4, 4, 8, 20, 16, 20, 32, 36, 40, 52, 52,
  72, 100, 8, 4, 0, 8, 4, 8, 20, 16, 20, 40, 36, 32,
  40, 52, 72, 16, 4, 8, 0, 4, 16, 4, 8, 20, 16, 20,
  40, 32, 52, 80, 20, 8, 4, 4, 0, 4, 8, 4, 8, 20,
  16, 20, 20, 32, 52, 32, 20, 8, 16, 4, 0, 20, 8, 4,
  32, 20, 8, 16, 20, 32, 36, 16, 20, 4, 8, 20, 0, 4,
  16, 4, 8, 36, 20, 40, 68, 40, 20, 16, 8, 4, 8, 4,
  0, 4, 8, 4, 16, 8, 20, 40, 52, 32, 20, 20, 8, 4,
  16, 4, 0, 20, 8, 4, 4, 8, 20, 64, 36, 40, 16, 20,
  32, 4, 8, 20, 0, 4, 40, 16, 36, 64, 68, 40, 36, 20,
  16, 20, 8, 4, 8, 4, 0, 20, 4, 16, 36, 72, 52, 32,
  40, 20, 8, 36, 16, 4, 40, 20, 0, 8, 4, 8, 80, 52,
  40, 32, 20, 16, 20, 8, 4, 16, 4, 8, 0, 4, 16, 100,
  72, 52, 52, 32, 20, 40, 20, 8, 36, 16, 4, 4, 0, 4,
  128, 100, 72, 80, 52, 32, 68, 40, 20, 64, 36, 8, 16, 4,
  0]
private def which (c : Cell 9) := tags[9*c.1.val+c.2.val]!
private def row (i : Label 9) := rows[i.val]!
private def price (s : Orbit) := cols[s.val]!
private def rad (s : Orbit) := level[s.val]!
private def col (c : Cell 9) := price (which c)
private def charge (j : J) := groupFees[j.val]!
private def minSum (s t : Orbit) := metric[15*s.val+t.val]!
private theorem wcheck : ∀ i : Label 9, weight 9 i = wt[i.val]! := by decide +kernel
private theorem rcheck : ∀ a : Cell 9, radius 9 a = rad (which a) := by decide +kernel
private theorem prices : ∀ i : Label 9, ∀ s : Orbit, wt[i.val]! * rad s ≤ row i + price s := by
  decide +kernel
private theorem geometry : ∀ a b : Cell 9, minSum (which a) (which b) ≤
    (coord 9 a.1 + coord 9 b.1)^2 + (coord 9 a.2 + coord 9 b.2)^2 := by
  decide +kernel
private theorem bill : ∀ (j : J) (s t : Orbit),
    charge j + parityCharge 9 (divs j) ≤
    (row (l j)+price s-wt[(l j).val]! * rad s) +
    (row (r j)+price t-wt[(r j).val]! * rad t) +
    ((divs j).totient : ℤ) * minSum s t := by decide +kernel

theorem cap : OMA.S_oeis_a261177.a 9 ≤ 299386 := by
  apply paired 9 299386 row col divs l r charge (fun d _ => group_card _ _)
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
end DelacorteRadialBound.Pair9
#print axioms DelacorteRadialBound.Pair9.cap
