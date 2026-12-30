import RankOrder

/-!
One real parameter chooses a convex combination of earlier labels.
The barycentric weights are nonnegative rational functions with no poles
for a nonempty initial segment, and every earlier vertex can be selected.
-/
noncomputable section
namespace V13.Orbit.Motion

variable {n : ℕ} {i j : Labels n} {Y Z : Labels n → E}

def piece (i j : Labels n) (t : ℝ) :=
  ∏ k ∈ (Finset.Iio i).erase j, (t - (k.val:ℝ))^2

def totalPiece (i : Labels n) (t : ℝ) := ∑ j ∈ Finset.Iio i, piece i j t

def blend (Y : Labels n → E) (i : Labels n) (t : ℝ) :=
  (totalPiece i t)⁻¹ • ∑ j ∈ Finset.Iio i, piece i j t • Y j

theorem pieceNN (i j : Labels n) (t : ℝ) : 0 ≤ piece i j t :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem pieceAt (i j : Labels n) : 0 < piece i j j.val := by
  apply Finset.prod_pos
  intro k hk
  apply sq_pos_of_ne_zero
  intro eq
  exact (Finset.mem_erase.mp hk).1 (Fin.ext (Nat.cast_injective (sub_eq_zero.mp eq).symm))

theorem totalPiecePos (ni : i ≠ 0) (t : ℝ) : 0 < totalPiece i t := by
  by_cases hit : ∃ j ∈ Finset.Iio i, t = (j.val:ℝ)
  · obtain ⟨j,hj,rfl⟩ := hit
    exact (pieceAt i j).trans_le (Finset.single_le_sum (fun k _ => pieceNN i k j.val) hj)
  have small : (0:Labels n) ∈ Finset.Iio i :=
    Finset.mem_Iio.mpr (lt_of_le_of_ne (Fin.zero_le _) ni.symm)
  have pos : 0 < piece i 0 t := by
    apply Finset.prod_pos
    intro k hk
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => hit ⟨k,(Finset.mem_erase.mp hk).2,e⟩))
  exact pos.trans_le (Finset.single_le_sum (fun k _ => pieceNN i k t) small)

theorem chooseVertex (Y : Labels n → E) (lt : j < i) : blend Y i j.val = Y j := by
  have mem := Finset.mem_Iio.mpr lt
  have off (k) (_ : k ∈ Finset.Iio i) (ne : k ≠ j) : piece i k j.val = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,mem⟩) (by simp)
  unfold blend totalPiece
  rw [Finset.sum_eq_single_of_mem j mem off,
    Finset.sum_eq_single_of_mem j mem (fun k hk ne => by rw [off _ hk ne,zero_smul]),
    inv_smul_smul₀ (pieceAt i j).ne']

theorem blendCongr (i : Labels n) (t : ℝ) (h : ∀ j, j < i → Y j = Z j) :
    blend Y i t = blend Z i t := by
  unfold blend
  rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.Iio i, piece i j t • Y j =
    piece i j t • Z j from fun j hj => by rw [h _ (Finset.mem_Iio.mp hj)])]

theorem blendDominated (Y : Labels n → E) (ni : i ≠ 0) (t : ℝ) (A : E) :
    ∃ j, j < i ∧ inner ℝ (blend Y i t) A ≤ inner ℝ (Y j) A := by
  have low : (0:Labels n) < i := lt_of_le_of_ne (Fin.zero_le _) ni.symm
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image (Finset.Iio i)
    (fun j => inner ℝ (Y j) A) ⟨0,Finset.mem_Iio.mpr low⟩
  refine ⟨j,Finset.mem_Iio.mp hj,?_⟩
  rw [blend,real_inner_smul_left,inv_mul_le_iff₀ (totalPiecePos ni t),sum_inner,
    totalPiece,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (top _ hk) (pieceNN _ _ _)

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.totalPiecePos
#print axioms V13.Orbit.Motion.chooseVertex
#print axioms V13.Orbit.Motion.blendDominated
