import Uniqueness
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Edge Wave.Witness
noncomputable section

/-- At most one complex line can lie in the partial transpose kernel.
    No assumption of a preselected Schmidt basis is made. -/
def KernelLine (p : ℕ) (r : ℝ) :=
  ∀ P : Op, IsProjection p P → ∀ v : Vec, star v ⬝ᵥ v=1 →
    rowPT (1+r • P) *ᵥ v = 0 →
    ∀ w : Vec, rowPT (1+r • P) *ᵥ w = 0 → ∃ c : ℂ, w=c • v

theorem pure_support {P : Op} {r : ℝ} {v : Vec} (hu : star v ⬝ᵥ v=1)
    (h : rowPT (1+r • P) *ᵥ v = 0) : Supporting P r (rowPT (ket v)) := by
  refine ⟨normal_pt ⟨bp_pos (ket_pos _),unit_trace hu⟩,?_⟩
  rw [pt_bilinear,trace_mul_comm,trace_form,h,dotProduct_zero,Complex.zero_re]

theorem line_from_face {p : ℕ} {r : ℝ} (f : FaceLaw p r) : KernelLine p r := by
  intro P hp v hv hv0 w hw0
  rcases (mass_nonneg w).eq_or_lt with h|h
  · exact ⟨0,by rw [mass_zero h.symm,zero_smul]⟩
  let u := (√(mass w))⁻¹ • w
  obtain ⟨hu,he⟩ := unit_normalize h (dot_mass w)
  have hu0 : rowPT (1+r • P) *ᵥ u = 0 := by
    unfold u
    rw [Matrix.mulVec_smul,hw0,smul_zero]
  have hw' : rowPT (ket u) = rowPT (ket v) :=
    (f P hp _ (pure_support hv hv0)).2 _ (pure_support hu hu0)
  have e : ket u = ket v := by
    rw [← pt_involutive (ket u),hw',pt_involutive]
  have h1 : u = (star v ⬝ᵥ u) • v := by
    rw [← ket_vector,← e,ket_vector,show star u ⬝ᵥ u=1 from hu,one_smul]
  refine ⟨(√(mass w):ℂ) * (star v ⬝ᵥ u),?_⟩
  rw [mul_smul,← h1]
  exact he.symm

/-- Fixed witnesses for the explicit endpoint matrices; no certificate needed. -/
theorem explicit_support {p : ℕ} {r : ℝ} (h : pairAt p r) :
    Supporting (bad p) r (witnessAt p r) := by
  refine ⟨witness_normal h,?_⟩
  rw [witness_value h,div_self (at_positive h).ne',sub_self]

theorem explicit_kernel {p : ℕ} {r : ℝ} (h : pairAt p r) :
    rowPT (1+r • bad p) *ᵥ detector p r = 0 := by
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have H : AllPPT p r := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ppt4 (by linarith [t4_pos]) le_rfl
    · exact ppt5 (by linarith [t5_pos]) le_rfl
    · exact ppt6 (by norm_num) le_rfl
  apply ((H _ (bad_h p) (bad_idem p) (bad_rank hp)).2.dotProduct_mulVec_zero_iff _).mp
  rw [← trace_form,trace_mul_comm,← pt_bilinear]
  apply Complex.ext
  · exact (explicit_support h).2
  · exact (trace_real (witness_normal h).1.1 (isHermitian_one.add (by
        unfold IsHermitian
        rw [conjTranspose_smul,star_trivial,(bad_h p).eq]))).symm

end
end Wave
#print axioms Wave.line_from_face
#print axioms Wave.explicit_support
#print axioms Wave.explicit_kernel
