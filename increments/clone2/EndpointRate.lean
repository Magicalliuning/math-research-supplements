import EndpointCriterion

/-! An explicit error constant uniform in the response dimension. -/
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P D : Projector E) (b : ℝ) (z : E)

def fraction (b : ℝ) := 2/(b+1/2)
def start (D : Projector E) (b : ℝ) (z : E) := fraction b • D.f z

theorem closed_start : D.f (start D b z) = start D b z := by
  rw [start,map_smul,D.idem]

theorem reflect (w : E) : en ((2:ℝ) • P.f w - w) = en w := by
  rw [diff,scale,real_inner_smul_left,orth]
  ring

theorem weighted (u v : E) :
    en (u - v) ≤ 153/100 * en u + 153/53 * en v := by
  have h := nonneg ((53:ℝ) • u - (-100:ℝ) • v)
  rw [diff,scale,scale,real_inner_smul_left,real_inner_smul_right] at h
  rw [diff]
  linarith only [h]

theorem constants (h : 2598/1000 ≤ b) (hu : b ≤ 26/10) :
    (b*fraction b - 1)^2 ≤ 53/100 * (fraction b * (2 - fraction b)) ∧
      153/100 ≤ 3/5 * (b-1)^2 := by
  have hp : 0 < b+1/2 := by linarith
  constructor
  · unfold fraction
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  · nlinarith

theorem initial (h : 2598/1000 ≤ b) (hu : b ≤ 26/10) :
    en (residual P D b z (start D b z)) ≤ 3/5 * en z := by
  let v := start D b z
  let k := b*fraction b - 1
  let w := z - v
  let u := D.f ((2:ℝ) • P.f w - w)
  have hn : 0 < b-1 := by linarith
  have hr : (b-1) • residual P D b z v = u - k • D.f z := by
    rw [residual,smul_sub,trial,map_smul,smul_smul,mul_div_cancel₀ _ hn.ne']
    unfold u w
    rw [map_sub D.f ((2:ℝ) • _), map_smul D.f (2:ℝ), map_sub D.f z v,show D.f v = v from closed_start _ _ _]
    unfold v start k
    module
  have he : en w = en z - fraction b * (2 - fraction b) * en (D.f z) := by
    unfold w v start
    rw [diff,scale,real_inner_smul_right,real_inner_comm,orth]
    ring
  have hc : en u ≤ en w := (contract D _).trans_eq (reflect P w)
  have ha := weighted u (k • D.f z)
  rw [← hr,scale,scale] at ha
  have hm : k^2 * en (D.f z) ≤ 53/100 * (fraction b * (2 - fraction b)) * en (D.f z) :=
    mul_le_mul_of_nonneg_right (constants b h hu).1 (nonneg _)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
  change (b-1)^2 * en (residual P D b z v) ≤ _
  linarith only [ha,he,hc,hm,mul_le_mul_of_nonneg_right (constants b h hu).2 (nonneg z)]

/-- For qubits, the difference in unaveraged comparisons is at most
6/5 times the squared endpoint norm divided by the squared Chebyshev value. -/
theorem uniform (c : ℝ) (h : 2598/1000 ≤ b) (hu : b ≤ 26/10) (n : ℕ) :
    cheb b n ^ 2 * (upperAt P D b z c (start D b z) n -
      lowerAt P D b z c (start D b z) n) ≤ 6/5 * en z := by
  linarith only [(sandwich P D b z c (by linarith : 1 < b) (closed_start D b z) n).2.2,
    initial P D b z h hu]

theorem score_margin (c N W w : ℝ) (h : 2598/1000 ≤ b) (hu : b ≤ 26/10)
    (n : ℕ) (hN : 0 < N) (hz : en z ≤ N) {y : E} (hy : P.f y = y)
    (he : 8*N*(W-w) = score D b z c y)
    (hl : lowerAt P D b z c (start D b z) n ≤ 0) :
    cheb b n ^ 2 * (W-w) ≤ 3/20 := by
  have hb : 1 < b := by linarith
  have hi := (sandwich P D b z c hb (closed_start D b z) n).2.1 y hy
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [← he] at hi
  linarith only [hz,uniform P D b z c h hu n,
    mul_le_mul_of_nonneg_left hi (sq_nonneg (cheb b n)),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (cheb b n)) hl]

end Clone2.Bounds
