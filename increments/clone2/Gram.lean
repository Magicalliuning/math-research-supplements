import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith

/-! Common right gauges for rectangular purifications. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

variable {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

private theorem extend_equal {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (a b : E →ₗ[ℂ] F) (h : ∀ x y, ⟪a x, a y⟫_ℂ = ⟪b x, b y⟫_ℂ) :
    ∃ u : F →ₗᵢ[ℂ] F, u.toLinearMap.comp a = b := by
  obtain ⟨g, hg⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  have ag (y : LinearMap.range a) : a (g y) = y := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg y)
  let f : LinearMap.range a →ₗᵢ[ℂ] F :=
    (b.comp g).isometryOfInner fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, ag, ag]
      rfl
  refine ⟨f.extend, LinearMap.ext fun x => ?_⟩
  change f.extend (a.rangeRestrict x : F) = b x
  rw [LinearIsometry.extend_apply]
  change b (g (a.rangeRestrict x)) = b x
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← h]
  simp [map_sub, ag]

omit [Fintype H] [DecidableEq H] in
private theorem lin_mul {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix H K ℂ) (B : Matrix K J ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  Matrix.toLpLin_mul 2 2 2 A B

set_option maxHeartbeats 800000 in
/-- Matching left Gram matrices, including singular ones, suffice for a unitary on the right. -/
theorem right_unitary (X Y : Matrix H K ℂ) (h : X * Xᴴ = Y * Yᴴ) :
    ∃ U : Matrix K K ℂ, U ∈ unitaryGroup K ℂ ∧ X * U = Y := by
  have hg : (Xᴴ.toEuclideanLin.adjoint).comp Xᴴ.toEuclideanLin =
      (Yᴴ.toEuclideanLin.adjoint).comp Yᴴ.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← lin_mul, ← lin_mul, h]
  obtain ⟨u, hu⟩ := extend_equal Xᴴ.toEuclideanLin Yᴴ.toEuclideanLin (fun x y => by
    have he := LinearMap.congr_fun hg x
    simp only [LinearMap.comp_apply] at he
    rw [← LinearMap.adjoint_inner_left Xᴴ.toEuclideanLin y (Xᴴ.toEuclideanLin x), he,
      LinearMap.adjoint_inner_left])
  let M := Matrix.toEuclideanLin.symm u.toLinearMap
  have hM : M.toEuclideanLin = u.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨Mᴴ, mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    apply Matrix.toEuclideanLin.injective
    rw [lin_mul, toEuclideanLin_conjTranspose_eq_adjoint, hM]
    rw [show (1 : Matrix K K ℂ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2]
    refine LinearMap.ext fun x => ?_
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact u.inner_map_map x y
  · have eq : M * Xᴴ = Yᴴ := by
      apply Matrix.toEuclideanLin.injective
      rw [lin_mul, hM, hu]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose eq

/-- The canonical positive square factor. -/
def root (R : Matrix H H ℂ) := CFC.sqrt R

theorem root_pos (R : Matrix H H ℂ) : (root R).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)

theorem root_gram {R : Matrix H H ℂ} (h : R.PosSemidef) :
    root R * (root R)ᴴ = R := by
  rw [(root_pos R).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ h.nonneg

theorem polar_right (A : Matrix H H ℂ) :
    ∃ U : Matrix H H ℂ, U ∈ unitaryGroup H ℂ ∧ A * U = root (A * Aᴴ) :=
  right_unitary _ _ (root_gram (posSemidef_self_mul_conjTranspose A)).symm

end Clone2
