import DomLift
/-! Both projection inequalities (14) and the combined estimate (15)
for the actual complex marks in U117. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def size (z : I → ℂ) := ‖toLp 2 z‖
def missing (z : I → ℂ) := 1 - sqLen z
def overlapGap (u v : I → ℂ) : ℝ :=
  max 0 (‖star u ⬝ᵥ v‖ - √(missing u * missing v))

theorem size_nn (z : I → ℂ) : 0 ≤ size z := norm_nonneg _
theorem size_sq (z : I → ℂ) : size z ^ 2 = sqLen z := rfl
theorem size_inner (u v : I → ℂ) : ‖star u ⬝ᵥ v‖ ≤ size u * size v := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _) (size_nn _))
  rw [mul_pow]; exact dot_sq_le u v
theorem size_apply (A : Matrix I J ℂ) (x : I → ℂ) :
    size (Aᴴ *ᵥ x) ≤ ‖A‖ * size x := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (size_nn _))
  rw [mul_pow, size_sq,size_sq]
  simpa only [frobenius_norm_conjTranspose] using sqLen_mul Aᴴ x

theorem two_cs {a b c d : ℝ} : (a*b+c*d)^2 ≤ (a^2+c^2)*(b^2+d^2) := by
  linarith only [sq_nonneg (a*d-b*c)]

theorem proj_first {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u v : I → ℂ}
    (h : Dom P V u) (hv : sqLen v ≤ sqLen u) :
    overlapGap u v ^ 2 ≤ sqLen u * (sqLen (Pᴴ *ᵥ u) + sqLen (Vᴴ *ᵥ v)) := by
  have hm : 0 ≤ missing u := sub_nonneg.mpr h.len
  have hm' : missing u ≤ missing v := sub_le_sub_left hv 1
  have hr : missing u ≤ √(missing u * missing v) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left hm' hm)
  have hh := h.residual v (hv.trans h.len)
  have hbound : overlapGap u v ≤ ‖star u ⬝ᵥ ((P*Pᴴ+V*Vᴴ) *ᵥ v)‖ := by
    apply max_le (norm_nonneg _)
    unfold missing at hr ⊢
    linarith
  rw [add_mulVec,dotProduct_add,energy_gram_pair,energy_gram_pair] at hbound
  have huv : size v ≤ size u := le_of_sq_le_sq hv (size_nn _)
  have hpu := (size_apply P v).trans (mul_le_mul_of_nonneg_left huv (norm_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left hpu (size_nn (Pᴴ *ᵥ u))
  have h2 := mul_le_mul_of_nonneg_right (size_apply V u) (size_nn (Vᴴ *ᵥ v))
  have h3 := hbound.trans ((norm_add_le _ _).trans
    (add_le_add ((size_inner _ _).trans h1) ((size_inner _ _).trans h2)))
  have hl : overlapGap u v ≤ size u * (‖P‖*size (Pᴴ *ᵥ u)+‖V‖*size (Vᴴ *ᵥ v)) := by
    linarith only [h3]
  apply le_trans (pow_le_pow_left₀ (le_max_left _ _) hl 2)
  rw [mul_pow,size_sq]
  apply mul_le_mul_of_nonneg_left _ (sqLen_nn _)
  exact two_cs.trans (by rw [h.sum, one_mul,size_sq,size_sq])

theorem proj_second {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u v : I → ℂ}
    (hu : sqLen u ≤ 1) (h : Dom P V v) :
    overlapGap u v ^ 2 ≤ (1 + missing u) *
      (sqLen (Pᴴ *ᵥ v)+sqLen (Vᴴ *ᵥ u)+(max 0 (‖P‖-√(missing u)))^2) := by
  obtain ⟨e,f,hv,hef,hres⟩ := h.lift
  have hm : 0 ≤ missing u := sub_nonneg.mpr hu
  have hen : size e ≤ size (Pᴴ *ᵥ v) + √(missing v) := by
    have hl : size (e-Pᴴ *ᵥ v) ≤ √(missing v) := Real.le_sqrt_of_sq_le hres
    have he : size e ≤ size (e-Pᴴ *ᵥ v) + size (Pᴴ *ᵥ v) :=
      norm_le_norm_sub_add (toLp 2 e) (toLp 2 (Pᴴ *ᵥ v))
    linarith
  have hu1 : size u ≤ 1 := le_of_sq_le_sq (by rw [size_sq,one_pow];exact hu) zero_le_one
  have hap := (size_apply P u).trans (mul_le_of_le_one_right (norm_nonneg _) hu1)
  have hρ : ‖star u ⬝ᵥ v‖ ≤ ‖P‖*size e + size (Vᴴ *ᵥ u)*size f := by
    conv_lhs => rw [← hv,dotProduct_add,adjoint_inner P,adjoint_inner V]
    exact (norm_add_le _ _).trans (add_le_add ((size_inner _ _).trans
      (mul_le_mul_of_nonneg_right hap (size_nn _))) (size_inner _ _))
  let A := max 0 (‖P‖-√(missing u))
  let B := size (Vᴴ *ᵥ u)
  let S := A^2+B^2
  have he : A * size e + B * size f ≤ √S := by
    apply Real.le_sqrt_of_sq_le
    exact two_cs.trans (mul_le_of_le_one_right (by positivity) hef)
  have hpu : ‖P‖ ≤ A + √(missing u) := sub_le_iff_le_add.mp (le_max_right ..)
  have hbound : overlapGap u v ≤ √S + √(missing u)*size (Pᴴ *ᵥ v) := by
    refine max_le (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nn _))) ?_
    rw [Real.sqrt_mul hm]
    unfold B at he
    linarith only [he,hρ,mul_le_mul_of_nonneg_right hpu (size_nn e),
      mul_le_mul_of_nonneg_left hen (Real.sqrt_nonneg (missing u))]
  have hs : 0 ≤ S := by unfold S; positivity
  apply le_trans (pow_le_pow_left₀ (le_max_left _ _) hbound 2)
  have hh := two_cs (a:=1) (b:=√S) (c:=√(missing u)) (d:=size (Pᴴ *ᵥ v))
  rw [one_mul,one_pow,Real.sq_sqrt hm,Real.sq_sqrt hs,size_sq] at hh
  refine hh.trans ?_
  unfold S B A at hh
  rw [size_sq] at hh
  unfold S B A
  rw [size_sq]; exact le_of_eq (by ring)

theorem projections {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v) (hv : sqLen v ≤ sqLen u) :
    2 * overlapGap u v ^ 2 ≤
    (sqLen (P₀ᴴ *ᵥ u) + sqLen (V₀ᴴ *ᵥ v)) +
    (sqLen (P₁ᴴ *ᵥ v)+sqLen (V₁ᴴ *ᵥ u)+(max 0 (‖P₁‖-√(missing u)))^2) := by
  have hleft := proj_first h0 hv
  have hu : sqLen u = 1 - missing u := by unfold missing; ring
  conv_rhs at hleft => lhs; rw [hu]
  exact combine_projections (show 0 ≤ missing u from sub_nonneg.mpr h0.len) (by unfold missing; linarith [sqLen_nn u])
    (add_nonneg (sqLen_nn _) (sqLen_nn _))
    (add_nonneg (add_nonneg (sqLen_nn _) (sqLen_nn _)) (sq_nonneg _)) hleft (proj_second h0.len h1)

#print axioms projections
end Qutrit.U117
