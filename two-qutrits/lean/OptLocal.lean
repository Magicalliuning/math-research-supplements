import Optimum
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem turn_twice (W : Op) : turn (turn W) = W := by ext ⟨i,j⟩ ⟨k,l⟩; rfl
theorem turn_proj {k : ℕ} {Q : Op} (h : Proj k Q) : Proj k (turn Q) :=
  ⟨IsHermitian.ext fun _ _ => h.1.apply _ _,
    by rw [← turn_mul,h.2.1],by rw [turn_trace,h.2.2]⟩
theorem turn_max {k : ℕ} {W Q : Op} (h : MaxPair k W Q) :
    MaxPair k (turn W) (turn Q) := by
  refine ⟨normal_turn h.1,turn_proj h.2.1,?_⟩
  intro A B ha hb
  rw [← turn_mul,turn_trace]
  have e := h.2.2 _ _ (normal_turn ha) (turn_proj hb)
  rwa [← turn_mul,turn_trace] at e

theorem bp_zero {A : Op} (ha : BP A) (ht : A.trace.re = 0) : A = 0 := by
  ext i j
  have e := (bp_entry ha i j).trans (purity_bound ha)
  rw [ht] at e
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (A i j)]

theorem multiplier {W Q A : Op} {k : ℕ} (h : MaxPair k W Q) (ha : BP A) :
    (A*Q).trace.re ≤ A.trace.re * (W*Q).trace.re := by
  have ht := (Complex.nonneg_iff.mp (marg_pos ha).trace_nonneg).1
  rw [marg_trace] at ht
  rcases ht.eq_or_lt with ht|ht
  · rw [bp_zero ha ht.symm]
    simp
  let r := A.trace.re⁻¹
  have hr : 0 < r := inv_pos.mpr ht
  have e : Normal (r • A) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold IsHermitian
      rw [conjTranspose_smul,star_trivial,ha.1.eq]
    · intro x y
      rw [Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg hr.le (ha.2 _ _)
    · rw [trace_smul,Complex.real_smul,realtrace _ ha.1]
      dsimp only [r]
      rw [Complex.ofReal_inv,inv_mul_cancel₀]
      exact_mod_cast ht.ne'
  have hm := h.2.2 _ _ e h.2.1
  rw [Matrix.smul_mul,tr_real_scale] at hm
  exact (inv_mul_le_iff₀ ht).mp hm

theorem product_action (L R : Mat) (x y : Col) :
    (L ⊗ₖ R) *ᵥ tensorCol x y = tensorCol (L *ᵥ x) (R *ᵥ y) := by
  funext ⟨i,j⟩
  simp only [tensorCol,Matrix.mulVec,dotProduct,kronecker_apply,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem bp_action {W : Op} (hw : BP W) (L R : Mat) :
    BP ((L ⊗ₖ R)ᴴ * W * (L ⊗ₖ R)) := by
  refine ⟨?_,?_⟩
  · unfold IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hw.1.eq,Matrix.mul_assoc]
  · intro x y
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec,
      product_action]
    exact hw.2 _ _

end
end Wave.Witness

#print axioms Wave.Witness.multiplier
