import Array

/-! Complete orthogonal ranges to a projective measurement. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

structure PVM (P : I → Op H) : Prop where
  herm : ∀ i, (P i)ᴴ = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

def Tests.valid (T : Tests H) : Prop := PVM T.joint ∧ PVM T.row ∧ PVM T.col

def separated (B : I → Op H) : Prop := ∀ i j, i ≠ j → (B i)ᴴ * B j = 0

omit [Fintype I] in
private theorem initial_ranges (B : I → Op H) (hb : separated B) :
    ∃ P : I → Op H, (∀ i, (P i)ᴴ = P i) ∧ (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ (∀ i, P i * B i = B i) := by
  let S := fun i => LinearMap.range (B i).toEuclideanLin
  let P := fun i => Matrix.toEuclideanLin.symm (S i).starProjection.toLinearMap
  have hp (i) : (P i).toEuclideanLin = (S i).starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have mul (A D : Op H) : (A * D).toEuclideanLin =
      A.toEuclideanLin.comp D.toEuclideanLin := Matrix.toLpLin_mul 2 2 2 A D
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_conjTranspose_eq_adjoint, hp]
    exact (S i).starProjection_isSymmetric.adjoint_eq
  · intro i
    apply Matrix.toEuclideanLin.injective
    rw [mul, hp]
    exact LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
      ((S i).starProjection_apply_mem x)
  · intro i j hij
    have hh : Submodule.IsOrtho (S i) (S j) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have h := congrArg Matrix.toEuclideanLin (hb i j hij)
      rw [mul, toEuclideanLin_conjTranspose_eq_adjoint, map_zero] at h
      have hy := LinearMap.congr_fun h y
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hy
      rw [← LinearMap.adjoint_inner_left, hy, inner_zero_left]
    apply Matrix.toEuclideanLin.injective
    rw [mul, hp, hp, map_zero]
    exact LinearMap.ext fun x => DFunLike.congr_fun hh.starProjection_comp_starProjection x
  · intro i
    apply Matrix.toEuclideanLin.injective
    rw [mul, hp]
    exact LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
      (LinearMap.mem_range_self (B i).toEuclideanLin x)

theorem complete_ranges (B : I → Op H) (hb : separated B) (k : I) :
    ∃ Q : I → Op H, PVM Q ∧ ∀ i, Q i * B i = B i := by
  classical
  obtain ⟨P, hp, hi, ho, hf⟩ := initial_ranges B hb
  let R : Op H := 1 - ∑ i, P i
  have rh : Rᴴ = R := by simp [R, conjTranspose_sum, hp]
  have rp (i) : R * P i = 0 := by
    rw [show R = 1 - ∑ j, P j from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sum_mul, Finset.sum_eq_single i]
    · rw [hi, sub_self]
    · exact fun j _ h => ho j i h
    · simp
  have pr (i) : P i * R = 0 := by
    simpa only [conjTranspose_mul, hp, rh, conjTranspose_zero] using
      congrArg conjTranspose (rp i)
  have rr : R * R = R := by
    have he : R * (1 - ∑ i, P i) = R := by simp [Matrix.mul_sub, Matrix.mul_sum, rp]
    exact he
  have rb (i) : R * B i = 0 := by
    rw [← hf i, ← Matrix.mul_assoc, rp, Matrix.zero_mul]
  let Q := fun i => P i + if i = k then R else 0
  refine ⟨Q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : i = k <;> simp [Q, h, hp, rh]
  · intro i
    by_cases h : i = k <;> simp [Q, h, Matrix.add_mul, Matrix.mul_add, hi, rp, pr, rr]
  · intro i j hij
    by_cases h : i = k
    · have h' : j ≠ k := fun hj => hij (h.trans hj.symm)
      subst i
      simp [Q, h', Matrix.add_mul, rp, ho k j hij]
    · by_cases h' : j = k
      · subst j
        simp [Q, h, Matrix.mul_add, pr, ho i k hij]
      · simp [Q, h, h', ho i j hij]
  · simp [Q, Finset.sum_add_distrib, R]
  · intro i
    by_cases h : i = k <;> simp [Q, h, Matrix.add_mul, hf, rb]

end Clone2
