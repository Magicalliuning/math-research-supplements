import YangMillsBareSkeleton

namespace YangMillsSharedTransport
open MeasureTheory Filter Set
open scoped BigOperators
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def frame (z w : ℂ) : Mat := !![z,w;-star w,star z]
def diagonal (h : ℂ) : Mat := !![h,0;0,star h]
def axis : Mat := !![1,0;0,-1]

/-- Twice the unprojected average in independent endpoint eigenframes. -/
theorem shared_sum (s t z w : ℂ) :
    frame z w + diagonal s * frame z w * (diagonal t).conjTranspose =
      frame ((1+s*star t)*z) ((1+s*t)*w) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [frame,diagonal] <;> ring

theorem frame_gram (z w : ℂ) :
    frame z w * (frame z w).conjTranspose = (Complex.normSq z + Complex.normSq w : ℂ) • (1:Mat) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [frame,← Complex.mul_conj] <;> ring

/-- The neutral color-axis reading before division by the squared radial norm. -/
theorem axis_reading (z w : ℂ) :
    (axis * frame z w * axis * (frame z w).conjTranspose).trace.re/2 = Complex.normSq z - Complex.normSq w := by
  simp [axis,frame,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,Complex.mul_conj,Complex.normSq_apply]
  ring

theorem mixing_difference (α γ : ℝ) :
    Real.cos ((α-γ)/2)^2 - Real.cos ((α+γ)/2)^2 = Real.sin α*Real.sin γ := by
  have hm := Real.cos_two_mul ((α-γ)/2)
  have hp := Real.cos_two_mul ((α+γ)/2)
  rw [show 2*((α-γ)/2) = α-γ by ring,Real.cos_sub] at hm
  rw [show 2*((α+γ)/2) = α+γ by ring,Real.cos_add] at hp
  linarith

def response (a b z : ℝ) : ℝ :=
  let s := a*z+b*(1-z)
  if s = 0 then 0 else 2*a*z/s-1

/-- Pointwise bias in the squared diagonal amplitude after polar normalization. -/
theorem response_lower {a b z : ℝ} (bp : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1) (ap : 0 < a)
    (zp : 0 ≤ z) (z1 : z ≤ 1) :
    2*z-1+2*(a-b)*(z*(1-z)) ≤ response a b z := by
  let s := a*z+b*(1-z)
  have bs : 0 ≤ b*(1-z) := mul_nonneg bp (sub_nonneg.mpr z1)
  have sz : 0 ≤ s := add_nonneg (mul_nonneg ap.le zp) bs
  have s1 : s ≤ 1 := by
    dsimp only [s]
    nlinarith [mul_le_mul_of_nonneg_right a1 zp,mul_le_mul_of_nonneg_right (ba.trans a1) (sub_nonneg.mpr z1)]
  change _ ≤ if s=0 then 0 else 2*a*z/s-1
  split_ifs with zero
  · have az : a*z = 0 := by dsimp only [s] at zero; linarith [mul_nonneg ap.le zp]
    have zz := (mul_eq_zero.mp az).resolve_left ap.ne'
    simp [zz]
  · have strict := lt_of_le_of_ne sz (Ne.symm zero)
    have id : a*z-z*s = (a-b)*(z*(1-z)) := by dsimp only [s]; ring
    have pos : 0 ≤ (a-b)*(z*(1-z)) := mul_nonneg (sub_nonneg.mpr ba) (mul_nonneg zp (sub_nonneg.mpr z1))
    apply le_sub_iff_add_le.mpr 
    apply (le_div_iff₀ strict).mpr
    nlinarith [mul_le_mul_of_nonneg_left s1 pos]

/-- Only the two scalar Haar moments of the complex coordinate on S3
are needed. The integral bound applies to the bounded neutral reading. -/
theorem mean_response {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Z : X → ℝ) (bounds : ∀ x, Z x ∈ Icc 0 1) (iZ : Integrable Z μ)
    (ivar : Integrable (fun x => Z x*(1-Z x)) μ)
    (mean : (∫ x, Z x ∂μ) = 1/2) (var : (∫ x, Z x*(1-Z x) ∂μ) = 1/6)
    {a b : ℝ} (bp : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 1) (ap : 0 < a)
    (ir : Integrable (fun x => response a b (Z x)) μ) :
    (a-b)/3 ≤ ∫ x, response a b (Z x) ∂μ := by
  have H := integral_mono (((iZ.const_mul 2).sub (integrable_const 1)).add (ivar.const_mul (2*(a-b)))) ir
    (fun x => response_lower bp ba a1 ap (bounds x).1 (bounds x).2)
  change (∫ x, (2*Z x-1)+2*(a-b)*(Z x*(1-Z x)) ∂μ) ≤ _ at H
  have il : Integrable (fun x => 2*Z x-1) μ := (iZ.const_mul 2).sub (integrable_const 1)
  rw [integral_add il (ivar.const_mul _),
    integral_sub (iZ.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,integral_const,
    probReal_univ,one_smul,mean,var] at H
  linarith

end
end YangMillsSharedTransport
