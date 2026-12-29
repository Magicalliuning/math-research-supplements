import NeutralReal

/-! A Gaussian rational unitary sends every real vector to a vector
with conjugate first two coordinates. This annihilates the singular
complex Hermitian combination on an entire real three-space. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit.Neutral

def phase : M ℂ :=
  !![(1+Complex.I)/2,(1-Complex.I)/2,0;
     (1-Complex.I)/2,(1+Complex.I)/2,0;
     0,0,1]

def realPart (A : M ℂ) : M ℝ := Matrix.of fun i j => (A i j).re
def embed (v : Vec ℝ) : Vec ℂ := fun i => (v i : ℂ)

theorem phase_unit : Isometry phase := by
  have hu : phaseᴴ*phase = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [phase,Matrix.mul_apply,Fin.sum_univ_succ,one_apply,Fin.ext_iff,Complex.div_re,
        Complex.div_im,Complex.mul_re,Complex.mul_im]
  exact ⟨hu,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hu⟩

theorem phase_flat (v : Vec ℝ) (d : ℂ) :
    value (diagonal ![d,-d,0]) (phase *ᵥ embed v) = 0 := by
  let z := phase *ᵥ embed v
  have he : z 1 = conj (z 0) := by
    simp [z,dotProduct,Fin.sum_univ_succ,phase,embed,show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1 + 1 by ring,map_add,map_one]]
    exact Or.inl (sub_eq_add_neg _ _)
  have hz : star z ⬝ᵥ (diagonal ![d,-d,0] *ᵥ z) = 0 := by
    norm_num [dotProduct,mulVec_diagonal,Fin.sum_univ_succ]
    rw [he,Complex.conj_conj]
    ring
  change (star z ⬝ᵥ (diagonal ![d,-d,0] *ᵥ z)).re = 0
  rw [hz,Complex.zero_re]

theorem embed_ne {v : Vec ℝ} (hv : v ≠ 0) : embed v ≠ 0 := by
  intro he
  apply hv
  funext i
  have h := congrFun he i
  simpa [embed] using h

theorem restrict_null {A : M ℂ} (ha : NullTrace A) : NullTrace (realPart A) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    have he := congrArg Complex.re (ha.1.apply i j)
    simpa [realPart] using he
  · have he := congrArg Complex.re ha.2
    simpa [realPart,Matrix.trace,Complex.re_sum] using he

theorem real_value (A : M ℂ) (v : Vec ℝ) :
    value (realPart A) v = value A (embed v) := by
  change star v ⬝ᵥ (realPart A *ᵥ v) = (star (embed v) ⬝ᵥ (A *ᵥ embed v)).re
  simp [realPart,embed,dotProduct,mulVec,Complex.re_sum,
    Complex.mul_re]

theorem triple {A B C : M ℂ} (ha : NullTrace A) (hb : NullTrace B) (hc : NullTrace C) :
    ∃ v : Vec ℂ, v ≠ 0 ∧ value A v = 0 ∧ value B v = 0 ∧ value C v = 0 := by
  obtain ⟨S,D,hs,hdet,hd,he⟩ := singular_pair ha hb
  obtain ⟨U,d,hu,hdiag⟩ := singular_axes hs hdet
  have hd' := restrict_null ((hd.rotate hu).rotate phase_unit)
  have hc' := restrict_null ((hc.rotate hu).rotate phase_unit)
  obtain ⟨v,hv,hv1,hv2⟩ := real_pair hd' hc'
  rw [real_value,transform_value,transform_value] at hv1 hv2
  let z := U *ᵥ (phase *ᵥ embed v)
  have hz : z ≠ 0 := hu.nonzero (phase_unit.nonzero (embed_ne hv))
  have hs0 : value S z = 0 := by
    unfold z
    rw [← transform_value,hdiag]
    exact phase_flat v d
  obtain ⟨h1,h2⟩ := he z hs0 hv1
  exact ⟨z,hz,h1,h2,hv2⟩

theorem zero_form {A : M ℂ} (ha : A.IsHermitian) {v : Vec ℂ} (h : value A v = 0) :
    star v ⬝ᵥ (A *ᵥ v) = 0 := by
  have he : star v ⬝ᵥ (A *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ v)) := by
    conv_lhs => rw [Matrix.star_dotProduct,star_mulVec,ha.eq,← dotProduct_mulVec]
  have hh := congrArg Complex.im he
  simp at hh
  exact Complex.ext h (by rw [Complex.zero_im]; linarith)

theorem triple_zero {A B C : M ℂ} (ha : NullTrace A) (hb : NullTrace B) (hc : NullTrace C) :
    ∃ v : Vec ℂ, v ≠ 0 ∧ star v ⬝ᵥ (A *ᵥ v) = 0 ∧
      star v ⬝ᵥ (B *ᵥ v) = 0 ∧ star v ⬝ᵥ (C *ᵥ v) = 0 := by
  obtain ⟨v,hv,h1,h2,h3⟩ := triple ha hb hc
  exact ⟨v,hv,zero_form ha.1 h1,zero_form hb.1 h2,zero_form hc.1 h3⟩

#check triple_zero
#print axioms phase_unit
#print axioms triple_zero
end Qutrit.Neutral
