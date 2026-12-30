import NeutralComplex
import GramMark
/-! Simultaneously orthogonal, equally long contractions. The second
factor can have arbitrary finite dimension. -/
noncomputable section
open Matrix
open scoped Real Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.Neutral
open U117

theorem normalized_triple {A B C : M ℂ}
    (ha : NullTrace A) (hb : NullTrace B) (hc : NullTrace C) :
    ∃ u : Vec ℂ, star u ⬝ᵥ u = 1 ∧ star u ⬝ᵥ (A *ᵥ u) = 0 ∧
      star u ⬝ᵥ (B *ᵥ u) = 0 ∧ star u ⬝ᵥ (C *ᵥ u) = 0 := by
  obtain ⟨v,hv,h1,h2,h3⟩ := triple_zero ha hb hc
  have hp : 0 < sqLen v := by
    rw [sqLen_sum]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  let k := (√(sqLen v))⁻¹
  refine ⟨k • v,?_,?_,?_,?_⟩
  · rw [star_smul,star_trivial,smul_dotProduct,dotProduct_smul,smul_smul,
      ← sq,show k^2 = (sqLen v)⁻¹ by unfold k; rw [inv_pow,Real.sq_sqrt hp.le],
      sqLen_dot,Complex.real_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one]
  all_goals
    simp only [star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,h1,h2,h3,smul_zero]

theorem mixed_zero {D E : M ℂ} (hd : NullTrace D) (he : E.trace = 0) :
    ∃ v : Vec ℂ, star v ⬝ᵥ v = 1 ∧ star v ⬝ᵥ (D *ᵥ v) = 0 ∧
      star v ⬝ᵥ (E *ᵥ v) = 0 := by
  have hp : NullTrace (E+Eᴴ) := by
    constructor
    · rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    · rw [trace_add,trace_conjTranspose,he]; simp
  have hm : NullTrace (Complex.I • (E-Eᴴ)) := by
    constructor
    · rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
        Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    · rw [trace_smul,trace_sub,trace_conjTranspose,he]; simp
  obtain ⟨v,hv,hD,h1,h2⟩ := normalized_triple hd hp hm
  rw [add_mulVec,dotProduct_add] at h1
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,sub_mulVec,dotProduct_sub] at h2
  have h := (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
  refine ⟨v,hv,hD,?_⟩
  linear_combination (h1+h)/2

variable {J : Type} [Fintype J]

theorem contracted (X Y : Matrix J (Fin 3) ℂ) (v : Vec ℂ) :
    star (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) = star v ⬝ᵥ ((Xᴴ * Y) *ᵥ v) := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

theorem balance (X Y : Matrix J (Fin 3) ℂ)
    (hx : (Xᴴ * X).trace = 1) (hy : (Yᴴ * Y).trace = 1) (hxy : (Xᴴ * Y).trace = 0) :
    ∃ (v : Vec ℂ) (p : ℝ), star v ⬝ᵥ v = 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
      star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = p ∧ star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) = p ∧
      star (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) = 0 := by
  have hd : NullTrace (Xᴴ * X - Yᴴ * Y) := by
    exact ⟨(isHermitian_conjTranspose_mul_self _).sub (isHermitian_conjTranspose_mul_self _),
      by rw [trace_sub,hx,hy,sub_self]⟩
  obtain ⟨v,hv,h1,h2⟩ := mixed_zero hd hxy
  have he : star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
    rw [contracted,contracted]
    rw [sub_mulVec,dotProduct_sub] at h1
    exact sub_eq_zero.mp h1
  refine ⟨v,sqLen (X *ᵥ v),hv,sqLen_nn _,?_,sqLen_dot _,he.symm.trans (sqLen_dot _),?_⟩
  · have hv' : sqLen v = 1 := Complex.ofReal_injective ((sqLen_dot _).symm.trans hv)
    have hx' : ‖X‖^2 = 1 := by
      rw [trace_mul_comm,gram_trace] at hx
      exact Complex.ofReal_injective hx
    simpa [hv',hx'] using sqLen_mul X v
  · rw [contracted]; exact h2

#check balance
#print axioms normalized_triple
#print axioms mixed_zero
#print axioms balance
end Qutrit.Neutral
