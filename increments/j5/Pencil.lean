import Qutrit
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Positive semidefinite pencils under kernel-preserving perturbations.
No eigenvalue gap is assumed. Compactness is used on a complement of the kernel. -/
noncomputable section
open Set Filter Topology Matrix
namespace Qutrit
abbrev V := Fin 3 → ℝ

theorem H_symm (x : Spec) (d e : Fin 9) : (H x d e).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H]

theorem H_add (x y : Spec) (d e : Fin 9) : H (x+y) d e = H x d e + H y d e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H] <;> ring

@[simp] theorem H_zero (d e : Fin 9) : H 0 d e = 0 := by
  simpa using H_scale (0 : Spec) 0 d e

theorem symmetry {A : Test} (h : A.IsHermitian) (u v : V) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← h.eq, vecMul_conjTranspose, h.eq]
  simp [dotProduct_comm]

theorem psd_iff {A : Test} (h : A.IsHermitian) :
    A.PosSemidef ↔ ∀ u : V, 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right h]
  simp

theorem psd_closed {A B : Test} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    IsClosed {t : ℝ | (A + t • B).PosSemidef} := by
  have h (t : ℝ) : (A + t • B).IsHermitian := ha.add (hb.smul (by rfl))
  simp_rw [psd_iff (h _), ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le continuous_const (by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop)

theorem psd_local {A B : Test} (ha : A.PosSemidef) (hb : B.IsHermitian)
    (hk : ∀ u : V, A *ᵥ u = 0 → B *ᵥ u = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (A + t • B).PosSemidef := by
  obtain ⟨W, hW⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
  let K := Metric.sphere (0 : V) 1 ∩ (W : Set V)
  have hK : IsCompact K :=
    (isCompact_sphere (0 : V) 1).inter_right W.closed_of_finiteDimensional
  let f : ℝ × V → ℝ := fun p => p.2 ⬝ᵥ ((A + p.1 • B) *ᵥ p.2)
  have hf : Continuous f := by
    simp only [f, mulVec, dotProduct]
    fun_prop
  have hpos : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨t, z⟩ ⟨(rfl : t = 0), hnorm, hz⟩
    have hz0 : z ≠ 0 := by
      intro he
      simp [he] at hnorm
    have hn : A *ᵥ z ≠ 0 := fun he =>
      hz0 (Submodule.disjoint_def.mp hW.disjoint z he hz)
    have hlt := lt_of_le_of_ne (ha.dotProduct_mulVec_nonneg z)
      (Ne.symm (mt (ha.dotProduct_mulVec_zero_iff z).mp hn))
    simpa [f] using hlt
  obtain ⟨u, v, hu, _, hu0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_Ioi.preimage hf) hpos
  refine eventually_of_mem (hu.mem_nhds (singleton_subset_iff.mp hu0)) fun t ht => ?_
  have hsym := ha.isHermitian.add (hb.smul (k := t) (by rfl))
  apply (psd_iff hsym).mpr
  intro x
  have hx : x ∈ LinearMap.ker A.mulVecLin ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have he : (A + t • B) *ᵥ y = 0 := by
    change A *ᵥ y = 0 at hy
    rw [add_mulVec, smul_mulVec, hy, hk y hy, smul_zero, zero_add]
  rw [mulVec_add, he, zero_add, add_dotProduct, symmetry hsym y z, he, dotProduct_zero, zero_add]
  by_cases hz0 : z = 0
  · simp [hz0]
  let r := ‖z‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz0)
  have hrz : r • z ∈ K := by
    refine ⟨?_, W.smul_mem r hz⟩
    simp [r, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hl : 0 < (r • z) ⬝ᵥ ((A + t • B) *ᵥ (r • z)) := huv (mk_mem_prod ht (hv hrz))
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hl
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right hl hr.le) hr.le).le

#print axioms psd_local
end Qutrit
