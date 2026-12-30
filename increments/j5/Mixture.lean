import Physical

/-! Connect the density-matrix statement to normalized pure product
ensembles, including a return map for any grid certificate. -/
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
namespace Qutrit
open Wick

def Mixture (M : Op) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (a b : Fin n → LocalVec), n ≤ 81 ∧
    (∀ i, 0 ≤ w i ∧ star (a i) ⬝ᵥ a i = 1 ∧ star (b i) ⬝ᵥ b i = 1) ∧
    (∑ i, w i) = 1 ∧ M = ∑ i, w i • outer (productVec (a i) (b i))

theorem pair_outer (a b : LocalVec) :
    Zeta2.ket a ⊗ₖ Zeta2.ket b = outer (productVec a b) := by
  ext i j
  simp [Zeta2.ket,outer,productVec,vecMulVec_apply]
  ring

theorem Sep.finite_mix {M : Op} (h : Sep M) : Zeta2.FiniteMix M := by
  induction h with
  | zero =>
    refine ⟨0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    simp
  | product a b =>
    rw [← pair_outer]
    exact Zeta2.mix_product _ _ (Zeta2.ket_pos _) (Zeta2.ket_pos _)
  | add _ _ ha hb => exact Zeta2.mix_add _ _ ha hb
  | scale hr _ ha => exact Zeta2.mix_scale _ _ hr ha

theorem Mixture.sep {M : Op} (h : Mixture M) : Sep M := by
  obtain ⟨n,w,a,b,_,hw,_,rfl⟩ := h
  exact Sep.sum _ fun i => .scale (hw i).1 (.product _ _)

theorem sep_iff_mixture {M : Op} (ht : M.trace = 1) : Sep M ↔ Mixture M := by
  refine ⟨fun h => ?_,Mixture.sep⟩
  obtain ⟨n,w,a,b,hn,hw,hs,he⟩ := Zeta2.mix_normalized ht h.finite_mix
  exact ⟨n,w,a,b,hn,hw,hs,by simpa only [pair_outer] using he⟩

def DensityQuestion : Prop :=
  ∀ A : Op, A.PosSemidef → A.trace = 1 →
    ((∀ V : Op, Vᴴ*V = 1 → V*Vᴴ = 1 → (revA (V*A*Vᴴ)).PosSemidef) ↔
      (∀ V : Op, Vᴴ*V = 1 → V*Vᴴ = 1 → Mixture (V*A*Vᴴ)))

theorem density_equivalence : DensityQuestion ↔ PhysicalProblem := by
  have ha (A : Op) (ht : A.trace = 1) : EveryOrientation A Mixture ↔ AbsoluteSep A := by
    refine ⟨fun h V hl hr => (h V hl hr).sep,fun h V hl hr => ?_⟩
    exact (sep_iff_mixture (by rw [trace_mul_cycle,hl,one_mul,ht])).mp (h V hl hr)
  exact ⟨fun h A hd => (h A hd.1 hd.2).trans (ha A hd.2),
    fun h A hp ht => (h A ⟨hp,ht⟩).trans (ha A ht).symm⟩

theorem density_grid : (¬ DensityQuestion) ↔ ∃ V w x, GridContact V w x := by
  rw [density_equivalence,physical_grid]

theorem density_eight :
    DensityQuestion ↔ ∀ x : Spec, Feasible x → Eight x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → (∑ i, w i) = 1 →
      Block V w → 0 ≤ ∑ i, x i * w i := by
  rw [density_equivalence,physical_eight]

theorem GridContact.density {V : Frame} {w x : Spec} (h : GridContact V w x) :
    let A := orbit V ((total x)⁻¹ • x)
    Density A ∧ AbsolutePPT A ∧ ¬ Mixture A := by
  obtain ⟨hv,_,h1,hg,hx,hs,hn⟩ := h
  have hp := section_pos hx
  have hz := ((normal_certificate_iff hx.1 hs h1).mp hn).2
  have he := strict_bad hx hv (grid_strict hg) hz
  have hy := hx.1.scale (inv_pos.mpr hp).le
  refine ⟨orbit_density hv hy.2.1 ?_,(test_on_orbit hv _).mpr (sufficient_tests hy),?_⟩
  · simp only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  · intro hm
    have hsep := Sep.scale hp.le hm.sep
    rw [orbit_scale,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at hsep
    exact he hsep

#print DensityQuestion
#check density_eight
#check GridContact.density
#print axioms sep_iff_mixture
#print axioms density_grid
#print axioms density_eight
#print axioms GridContact.density
end Qutrit
