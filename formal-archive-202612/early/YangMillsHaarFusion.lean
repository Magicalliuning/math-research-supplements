import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace YangMillsHaarFusion
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

/-- Finite superposition of a Schur-orthogonal family on one shared tail. -/
theorem schur_sum (μ : Measure X) {κ : ℂ} (u v : ι → ℂ) (w : ι → X → ℂ)
    (hi : ∀ i j, Integrable (fun x => w i x * star (w j x)) μ)
    (hs : ∀ i j, (∫ x, w i x * star (w j x) ∂μ) = if i=j then κ else 0) :
    (∫ x, (∑ i, u i*w i x)*star (∑ j, v j*w j x) ∂μ) =
      (∑ i, u i*star (v i))*κ := by
  have h (i j : ι) := (hi i j).const_mul (u i*star (v j))
  have expand (x : X) : (∑ i, u i*w i x)*star (∑ j, v j*w j x) =
      ∑ i, ∑ j, (u i*star (v j))*(w i x*star (w j x)) := by
    simp only [star_sum,star_mul',Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j),integral_const_mul,hs]
  simp [mul_ite,Finset.sum_mul]

/-- The orthogonality premise is the matrix-coefficient Schur relation for the
irreducible restriction to the identity component (or its translated coset). -/
theorem shared_character (μ : Measure X) (W : X → Matrix ι ι ℂ) (U V : Matrix ι ι ℂ)
    (hi : ∀ i j k l, Integrable (fun x => W x j i * star (W x l k)) μ)
    (hs : ∀ i j k l, (∫ x, W x j i * star (W x l k) ∂μ) =
      if (i,j)=(k,l) then (Fintype.card ι : ℂ)⁻¹ else 0) :
    (∫ x, (U*W x).trace * star (V*W x).trace ∂μ) =
      (U*V.conjTranspose).trace / Fintype.card ι := by
  have t := schur_sum μ (fun i : ι × ι => U i.1 i.2) (fun i => V i.1 i.2)
    (fun i x => W x i.2 i.1) (fun i j => hi _ _ _ _) (fun i j => hs _ _ _ _)
  simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,div_eq_mul_inv] using t

end
end YangMillsHaarFusion
