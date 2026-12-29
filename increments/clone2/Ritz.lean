import Krylov
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P D : Projector E) (z : E)

def seed (P : Projector E) (z : E) := (2:ℝ) • P.f z

theorem reward_diff (b c : ℝ) {y v : E} (hy : P.f y = y) (hv : P.f v = v) :
    score D b z c y - score D b z c v =
      2 * ⟪defectAt (twist D P) (seed P z) b v, y-v⟫ -
        (b-1)*en (y-v) - 2*en (D.f (y-v)) := by
  have hd : ⟪D.f v, y⟫ = ⟪D.f y,D.f v⟫ := by
    rw [D.symm y, D.idem,real_inner_comm]
  simp only [score,defectAt,seed,twist_eq,hv,map_sub,diff,inner_add_left,
    inner_sub_left,real_inner_smul_left,P.symm,hy,inner_sub_right,orth D,hd]
  rw [real_inner_comm z y,real_inner_comm z v,real_inner_comm v y]
  unfold en
  ring

theorem improve (b c : ℝ) (hb : 1 < b) {y v : E} (hy : P.f y = y) (hv : P.f v = v) :
    (b-1)*(score D b z c y - score D b z c v) ≤ en (defectAt (twist D P) (seed P z) b v) := by
  rw [reward_diff P D z b c hy hv]
  have h := nonneg (defectAt (twist D P) (seed P z) b v - (b-1) • (y-v))
  rw [diff,scale,real_inner_smul_right] at h
  linarith only [h, mul_nonneg (sub_nonneg.mpr hb.le) (nonneg (D.f (y-v)))]

def mixedTrial (P D : Projector E) (z : E) (b : ℝ) (n : ℕ) :=
  ritzTrial (twist D P) (seed P z) b n

theorem trial_range (b : ℝ) (n : ℕ) : P.f (mixedTrial P D z b n) = mixedTrial P D z b n := by
  have e : seed P z = P.f ((2:ℝ) • z) := (map_smul P.f _ _).symm
  unfold mixedTrial
  rw [e]
  exact compress_range D P _ n _ (in_space _ _ _ _)

theorem bound_seed : en (seed P z) ≤ 4 * en z := by
  rw [seed,scale]
  linarith only [contract P z]

theorem krylov_bound {b : ℝ} (c : ℝ) (hb : 1 < b) (n : ℕ) {y : E} (hy : P.f y = y) :
    cheb b n ^ 2 * ((b-1)*(score D b z c y - score D b z c (mixedTrial P D z b n))) ≤
      en (seed P z) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (improve P D z b c hb hy (trial_range P D z b n)) (sq_nonneg _))
  rw [← scale, mixedTrial, exact_residual _ _ hb]
  exact wave_bound _ _ _ _

/-- The constant j is half the endpoint mass minus half the squared distance
of the two free endpoint vectors. -/
def rating (D : Projector E) (z : E) (j : ℝ) (y : E) : ℝ :=
  (2+(j+4*⟪y,z⟫+en y-2*en (D.f y))/(en z+en y))/8

theorem rating_eq (j b : ℝ) (hz : 0 < en z) (y : E) :
    8 * (en z + en y) * (rating D z j y - (2+b)/8) = score D b z (b*en z-j) y := by
  unfold rating score
  have hn : en z + en y ≠ 0 := (add_pos_of_pos_of_nonneg hz (nonneg y)).ne'
  field_simp
  ring

theorem ritz_gap (j : ℝ) (hz : 0 < en z) (n : ℕ) {y : E} (hy : P.f y = y)
    {b : ℝ} (hb : 1 < b) (he : rating D z j y = (2+b)/8) :
    8 * (b-1) * cheb b n ^ 2 * (en z + en (mixedTrial P D z b n)) *
      (rating D z j y - rating D z j (mixedTrial P D z b n)) ≤ en (seed P z) := by
  have h := krylov_bound P D z (b*en z-j) hb n hy
  rw [← rating_eq D z j b hz y,← rating_eq D z j b hz, he] at h
  rw [he]
  linarith only [h]

end Clone2.Bounds
