import Peak
import OptLocal
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem ortho_of_cols {ι : Type} [DecidableEq ι] [Fintype ι] {U : Matrix ι ι ℂ}
    (h : Uᴴ*U=1) : ortho U := ⟨h,mul_eq_one_comm.mp h⟩
theorem extend_ortho {V : Mat} {s : I3 → ℝ} (h : Vᴴ*V=diagonal (supp s)) :
    ∃ U : Mat, ortho U ∧ ∀ i, s i ≠ 0 → ∀ j, U j i = V j i := by
  classical
  let α : Set I3 := {i | s i ≠ 0}
  let f : I3 → E := fun i => WithLp.toLp 2 (colV V i)
  have ho : Orthonormal ℂ (α.domRestrict f) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change (Vᴴ*V) i.val j.val = _
    rw [h,diagonal_apply]
    have hi : s i.val ≠ 0 := i.property
    simp [supp,hi,Subtype.val_inj]
  have card : Module.finrank ℂ E = Fintype.card I3 := by simp [E]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq card ho
  let U := Matrix.of fun i j => (b j).ofLp i
  refine ⟨U,ortho_of_cols ?_,?_⟩
  · ext i j
    have hh := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
    rw [Matrix.one_apply]
    exact hh
  · intro i hi j
    rw [show U j i=(b i).ofLp j from rfl,hb i hi]
    rfl

def perm_cols (U : Mat) (σ : Equiv.Perm I3) : Mat := Matrix.of fun i j => U i (σ j)
theorem perm_ortho {U : Mat} (hu : ortho U) (σ : Equiv.Perm I3) :
    ortho (perm_cols U σ) := by
  apply ortho_of_cols
  ext i j
  have hh := congrFun (congrFun hu.1 (σ i)) (σ j)
  simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq] at hh
  rw [Matrix.one_apply]
  exact hh

theorem kron_ortho {U V : Mat} (hu : ortho U) (hv : ortho V) :
    ortho (U ⊗ₖ V) := by
  apply ortho_of_cols
  rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu.1,hv.1,Matrix.one_kronecker_one]

theorem full_schmidt (v : Vec) :
    ∃ U V : Mat, ∃ s : I3 → ℝ, ortho U ∧ ortho V ∧ (∀ i, 0 ≤ s i) ∧ Antitone s ∧
      (star v ⬝ᵥ v).re = ∑ i, s i ^ 2 ∧ v = (U ⊗ₖ V) *ᵥ diagv s := by
  obtain ⟨U,V,s,hu,hv,_,hs,ht,he⟩ := schmidt v
  obtain ⟨R,hr,hc⟩ := extend_ortho hv
  let σ := Tuple.sort (fun i => -s i)
  refine ⟨perm_cols U σ,perm_cols R σ,s ∘ σ,perm_ortho (ortho_of_cols hu) _,
    perm_ortho hr _,fun i => hs (σ i),?_,?_,?_⟩
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -s i) hij)
  · exact ht.trans (Equiv.sum_comp σ (fun i => s i^2)).symm
  · funext ⟨i,a⟩
    rw [expand_diagv,he,← Equiv.sum_comp σ (fun j => U i j * (s j:ℂ) * V a j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [perm_cols,of_apply,Function.comp_apply]
    by_cases hz : s (σ j) = 0
    · simp [hz]
    · rw [hc _ hz]

end
end Wave.Witness

#print axioms Wave.Witness.full_schmidt
