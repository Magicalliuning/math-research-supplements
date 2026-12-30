import Mathlib

namespace YangMillsPhaseCompression
open scoped ComplexOrder
noncomputable section
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positivity of a compressed operator survives evaluation at EVERY
character of the closed ground algebra. No almost-everywhere choice of phase. -/
theorem character_nonneg (A : StarSubalgebra ℂ (D →L[ℂ] D)) (hA : IsClosed (A : Set (D →L[ℂ] D)))
    (χ : A →⋆ₐ[ℂ] ℂ) (Q : A) (positive : (Q.val).IsPositive) : 0 ≤ (χ Q).re := by
  have spectral : χ Q ∈ spectrum ℂ Q.val :=
    (StarSubalgebra.mem_spectrum_iff (S := A) (hS := hA)).mp (AlgHom.apply_mem_spectrum χ.toAlgHom Q)
  have realSpectrum := positive.isSelfAdjoint.spectrumRestricts.apply_mem spectral
  exact SpectrumRestricts.nnreal_iff.mp positive.spectrumRestricts _ realSpectrum

/-- Native separated-word Gram elements are compressions on the ground
space. If their difference is B† F B with F positive in the unselected
chamber, the phase evaluated Gram difference is nonnegative. -/
theorem compressed_margin (A : StarSubalgebra ℂ (D →L[ℂ] D)) (hA : IsClosed (A : Set (D →L[ℂ] D)))
    (χ : A →⋆ₐ[ℂ] ℂ) (G J : A) (B : D →L[ℂ] H) (F : H →L[ℂ] H) (c : ℝ)
    (hF : F.IsPositive)
    (ident : ((c:ℂ) • G-J).val = B.adjoint.comp (F.comp B)) :
    (χ J).re ≤ c * (χ G).re := by
  have h := hF.adjoint_conj B
  have q := character_nonneg A hA χ ((c:ℂ) • G-J) (ident ▸ h)
  rw [map_sub,show χ ((c:ℂ) • G) = (c:ℂ) • χ G from χ.toAlgHom.toLinearMap.map_smul _ _] at q
  simpa [smul_eq_mul,sub_nonneg] using q
end
end YangMillsPhaseCompression
