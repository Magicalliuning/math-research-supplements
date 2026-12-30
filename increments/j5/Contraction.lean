import Projections

/-! A common contraction for the rank-one mark. It is enough to factor
I−uu† as D†D. A Hermitian square root is used, without any invertibility requirement. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem mark_sq (u : I → ℂ) : mark u * mark u = sqLen u • mark u := by
  rw [mark,vecMulVec_mul_vecMulVec,sqLen_dot,vecMulVec_smul]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem factor_mark [DecidableEq I] {u : I → ℂ} (hu : sqLen u ≤ 1) :
    ∃ D : SqM I, D.IsHermitian ∧ Dᴴ * D = 1 - mark u := by
  have hp : (1 - mark u).PosSemidef := by
    apply psd_of_energy (isHermitian_one.sub (posSemidef_vecMulVec_self_star _).1)
    intro x
    change 0 ≤ energy (1-mark u) x
    rw [energy_sub,mark_energy,energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
    exact sub_nonneg.mpr ((dot_sq_le u x).trans (mul_le_of_le_one_left (sqLen_nn _) hu))
  obtain ⟨D,hD,_,he⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hp.isHermitian
    (QuasispectrumRestricts.nnreal_of_nonneg hp.nonneg)
  refine ⟨D,hD,?_⟩
  have hh : Dᴴ = D := hD
  rw [hh]
  exact he

theorem reduced_norm [DecidableEq I] {u : I → ℂ} {D : SqM I} (hd : Dᴴ * D = 1 - mark u)
    (A : Matrix I J ℂ) :
    ‖D*A‖^2 = ‖A‖^2 - sqLen (Aᴴ *ᵥ u) := by
  have ht : ((D*A)*(D*A)ᴴ).trace = (A*Aᴴ).trace - (sqLen (Aᴴ *ᵥ u) : ℂ) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc, trace_mul_cycle,← Matrix.mul_assoc,
      hd, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,trace_sub,
      Matrix.mul_assoc (mark u),trace_mark,eval_gram]
  rw [gram_trace,gram_trace] at ht
  exact_mod_cast ht

theorem loss_identity [DecidableEq I] {u : I → ℂ} {D : SqM I}
    (hs : D.IsHermitian) (hd : Dᴴ*D = 1-mark u) (z : I → ℂ) :
    ‖star u ⬝ᵥ (Dᴴ *ᵥ z)‖^2 + missing u * sqLen (Dᴴ *ᵥ z) = missing u * sqLen z := by
  have hd' : D * Dᴴ = 1-mark u := by rw [hs.eq] at hd ⊢; exact hd
  have hw : D * mark u * Dᴴ = missing u • mark u := by
    have hu : mark u = 1-Dᴴ*D := by rw [hd,sub_sub_cancel]
    conv_lhs => rw [hu,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc Dᴴ, ← Matrix.mul_assoc D,hd']
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,mark_sq,missing,sub_smul,one_smul]
    abel
  have h1 : energy (D * mark u * Dᴴ) z = ‖star u ⬝ᵥ (Dᴴ *ᵥ z)‖^2 := by
    rw [energy, ← mulVec_mulVec, ← mulVec_mulVec,adjoint_inner]
    exact mark_energy _ _
  have h2 := energy_of_gram D z
  rw [hd',energy_sub,energy,one_mulVec,sqLen_dot,Complex.ofReal_re] at h2
  rw [hw,energy,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul] at h1
  rw [← h1, ← h2]
  unfold energy
  ring
end Qutrit.U117

namespace Qutrit.U117
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem Dom.contract_adjoint [DecidableEq I] {P : Matrix I J ℂ} {V : Matrix I K ℂ}
    {u : I → ℂ} (h : Dom P V u) {D : SqM I} (hs : D.IsHermitian)
    (hd : Dᴴ*D = 1-mark u) (z : I → ℂ) :
    sqLen ((D*P)ᴴ *ᵥ z) ≤ missing u * sqLen z := by
  rw [conjTranspose_mul,← mulVec_mulVec]
  have h0 := (h.bounds (Dᴴ *ᵥ z)).2
  rw [← loss_identity hs hd z]
  exact le_trans (le_add_of_nonneg_right (sqLen_nn _)) h0

theorem operator_to_Frob {A : Matrix I J ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ z, sqLen (Aᴴ *ᵥ z) ≤ c * sqLen z) (B : Matrix J L ℂ) :
    ‖A*B‖^2 ≤ c * ‖B‖^2 := by
  have hcol (x : J → ℂ) : sqLen (A *ᵥ x) ≤ c * sqLen x := by
    let z := A *ᵥ x
    have hh := dot_sq_le (Aᴴ *ᵥ z) x
    rw [← adjoint_inner A] at hh
    change ‖star z ⬝ᵥ z‖^2 ≤ _ at hh
    rw [sqLen_dot,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
    have hle := hh.trans (mul_le_mul_of_nonneg_right (h z) (sqLen_nn x))
    rcases (sqLen_nn z).eq_or_lt with hz|hz
    · exact hz.symm.trans_le (mul_nonneg hc (sqLen_nn _))
    · apply le_of_mul_le_mul_left _ hz
      linarith only [hle]
  have hsum (C : Matrix I L ℂ) : ‖C‖^2 = ∑ j, sqLen (C.col j) := by
    rw [fsum,Finset.sum_comm]
    simp only [sqLen_sum,col_apply]
  rw [hsum, fsum B, Finset.sum_comm (f := fun i j => ‖B i j‖^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    have hh := hcol (B.col j)
    rwa [sqLen_sum (B.col j)] at hh

theorem Dom.contract [DecidableEq I] {P : Matrix I J ℂ} {V : Matrix I K ℂ}
    {u : I → ℂ} (h : Dom P V u) {D : SqM I} (hs : D.IsHermitian)
    (hd : Dᴴ*D = 1-mark u) (B : Matrix I J ℂ) :
    ‖D*P*Bᴴ‖ ≤ min ‖D*P‖ (√(missing u)) * ‖B‖ := by
  have hm : 0 ≤ missing u := sub_nonneg.mpr h.len
  rw [min_mul_of_nonneg _ _ (norm_nonneg B)]
  apply le_min
  · simpa only [frobenius_norm_conjTranspose] using frobenius_norm_mul (D*P) Bᴴ
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hm]
    simpa only [frobenius_norm_conjTranspose] using
      operator_to_Frob hm (h.contract_adjoint hs hd) Bᴴ

#print axioms Dom.contract
end Qutrit.U117
