import Control
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! An explicit Douglas-type lifting for the two Gram families. The lift has
norm at most one. No inverse on a singular support and no padding is needed. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem dom_range {T : SqM I} {u : I → ℂ} (ht : T.IsHermitian)
    (h : ∀ z, ‖star u ⬝ᵥ z‖^2 ≤ energy T z) :
    ∃ y, T *ᵥ y = u := by
  classical
  have he : T.toEuclideanLin.adjoint = T.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,ht.eq]
  have hr : (toLp 2 u : EuclideanSpace ℂ I) ∈ LinearMap.range T.toEuclideanLin := by
    rw [← show (LinearMap.ker T.toEuclideanLin)ᗮ = LinearMap.range T.toEuclideanLin from
      (LinearMap.orthogonal_ker T.toEuclideanLin).trans (by rw [he])]
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hk : T *ᵥ z.ofLp = 0 := by
      exact congrArg (fun t : EuclideanSpace ℂ I => t.ofLp) (LinearMap.mem_ker.mp hz)
    have hs := h z.ofLp
    rw [energy,hk,dotProduct_zero,Complex.zero_re] at hs
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
  obtain ⟨z,hz⟩ := hr
  exact ⟨z.ofLp,congrArg (fun t : EuclideanSpace ℂ I => t.ofLp) hz⟩

theorem vector_dist (x y : I → ℂ) :
    sqLen (x-y) = sqLen x + sqLen y - 2*(star x ⬝ᵥ y).re := by
  have hsy : star y ⬝ᵥ x = conj (star x ⬝ᵥ y) := star_dotProduct _ _
  have h := congrArg Complex.re (sqLen_dot (x-y))
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,sqLen_dot,sqLen_dot,hsy] at h
  simp only [Complex.sub_re, Complex.ofReal_re,Complex.conj_re] at h
  linarith

theorem Dom.lift {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u : I → ℂ}
    (h : Dom P V u) :
    ∃ (e : J → ℂ) (f : K → ℂ), P *ᵥ e + V *ᵥ f = u ∧
      sqLen e + sqLen f ≤ 1 ∧ sqLen (e - Pᴴ *ᵥ u) ≤ 1 - sqLen u := by
  let T := P*Pᴴ + V*Vᴴ
  have ht : T.IsHermitian := (isHermitian_mul_conjTranspose_self _).add
    (isHermitian_mul_conjTranspose_self _)
  have hd : ∀ z, ‖star u ⬝ᵥ z‖^2 ≤ energy T z := by
    intro z
    rw [show T = P*Pᴴ + V*Vᴴ from rfl,energy_add,energy_of_gram,energy_of_gram]
    exact (h.bounds z).1
  obtain ⟨y,hy⟩ := dom_range ht hd
  let e := Pᴴ *ᵥ y
  let f := Vᴴ *ᵥ y
  have he : P *ᵥ e + V *ᵥ f = u := by
    unfold e f; rw [mulVec_mulVec,mulVec_mulVec,← add_mulVec]
    exact hy
  have hs : star y ⬝ᵥ u = ((sqLen e + sqLen f : ℝ) : ℂ) := by
    conv_lhs => rw [← he,dotProduct_add,adjoint_inner P,adjoint_inner V]
    rw [Complex.ofReal_add]
    exact congrArg₂ (· + ·) (sqLen_dot e) (sqLen_dot f)
  have hn : sqLen e + sqLen f ≤ 1 := by
    have hh := hd y
    rw [energy,hy, Matrix.star_dotProduct,hs,norm_star,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Complex.ofReal_re] at hh
    nlinarith
  refine ⟨e,f,he,hn,?_⟩
  have hh := h.bounds u
  have hv : sqLen (Pᴴ *ᵥ u) + sqLen (Vᴴ *ᵥ u) ≤ sqLen u := by
    have h2 := hh.2
    rw [sqLen_dot,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h2
    linarith
  have hi : (star e ⬝ᵥ (Pᴴ *ᵥ u)).re + (star f ⬝ᵥ (Vᴴ *ᵥ u)).re = sqLen u := by
    rw [← Complex.add_re,adjoint_inner Pᴴ,adjoint_inner Vᴴ,conjTranspose_conjTranspose,
      conjTranspose_conjTranspose,← add_dotProduct,← star_add,he,sqLen_dot,Complex.ofReal_re]
  have h0 := sqLen_nn (f - Vᴴ *ᵥ u)
  rw [vector_dist] at h0 ⊢
  linarith

#print axioms Dom.lift
end Qutrit.U117
