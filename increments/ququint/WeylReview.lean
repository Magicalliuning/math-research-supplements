import WeylCertificates
import MaskReduction
open QuquintMask OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2
theorem QuquintMask.transforms : H1 := by
  intro ψ hn r K
  exact ⟨real_dual ψ, obstruction ψ hn⟩
theorem QuquintMask.incidence : H2 := by
  intro Z hz hc s h
  obtain ⟨a,ha,b,hb,hab⟩ := h
  exact incidence_gap Z hz hc ha hb hab

theorem QuquintMask.to_parent : H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 :=
  OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2.main transforms incidence
#print axioms QuquintMask.transforms
#print axioms QuquintMask.incidence
#print axioms QuquintMask.to_parent
#print axioms QuquintMask.low_mass_structure
#print axioms QuquintMask.exact_sparse
#print axioms QuquintMask.selfPolar.closed
#print axioms QuquintMask.recover
#print axioms QuquintMask.block_bijective
#print axioms QuquintMask.score_identity
#print axioms QuquintMask.exterior_iff
#print axioms QuquintMask.h2_iff

namespace QuquintMask

/-- The reduction is lossless. Its last hypothesis alone is equivalent to the
unrestricted inequality, once the two checked steps are supplied. -/
theorem ceiling_iff :
    H3 ↔ ∀ ψ : F2 → ℂ, IsNormalized ψ → 49 / 625 ≤ purity ψ := by
  constructor
  · intro h
    exact QuquintGlobal.exact.mpr (QuquintBridge.exactWindow.mp (to_parent h))
  intro h ψ hn r s K A _ hc q Z B _ _ _ _
  obtain ⟨u,hu⟩ := (exterior_iff ψ A hc.le).mp (h ψ hn)
  let v : P4 → ℝ := fun a => if ha : a ∈ A then u ⟨a,ha⟩ else 0
  have hv (a : ↥A) : v a.val = u a := by simp [v,a.property]
  have hk (a b : P4) : K b a = cosine a b := cosine_symm b a
  have ht (a : ↥A) : 25 * v a.val - (∑ b ∈ A, K b a.val * v b) = transfer A u a := by
    rw [hv, ← Finset.sum_coe_sort A (fun b => K b a.val * v b)]
    simp_rw [hk, hv]
    rfl
  refine ⟨v, ?_⟩
  rw [← Finset.sum_coe_sort A (fun a => v a * ∑ b ∈ B, K a b * r b),
    ← Finset.sum_coe_sort A (fun a => (25 * v a - ∑ b ∈ A, K b a * v b) ^ 2)]
  simp_rw [ht,hv]
  exact hu

end QuquintMask
#print axioms QuquintMask.ceiling_iff
