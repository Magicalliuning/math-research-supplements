import PhasePairs
/-! Orthogonal row decompositions with no division by a singular value. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Qutrit

def OrthRows (b : Tri → LocalVec) : Prop :=
  ∀ i j, i ≠ j → ip (b i) (b j) = 0

theorem weight_nn (a : LocalVec) : 0 ≤ weight a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ip_weight (a : LocalVec) : ip a a = (weight a : ℂ) := by
  simp [ip, weight, Complex.sq_norm, dotProduct, mul_comm, Complex.mul_conj]

theorem rows_exist (v : Ket) (hm : mass v = 1) :
    ∃ a b : Tri → LocalVec, diagKet a b = v ∧
      (∑ i, smallOuter (a i)) = 1 ∧ OrthRows b ∧ (∑ i, weight (b i)) = 1 := by
  let T : LocalOp := of fun i j => v (i,j)
  have h := isHermitian_mul_conjTranspose_self T
  let A : LocalOp := h.eigenvectorUnitary
  let B := Aᴴ * T
  have ha : A * Aᴴ = 1 := h.eigenvectorUnitary.property.2
  have hab : A * B = T := by rw [show B = Aᴴ * T from rfl, ← Matrix.mul_assoc, ha, one_mul]
  have hb : B * Bᴴ = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    unfold B
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc T, ← Matrix.mul_assoc]
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using!
      h.conjStarAlgAut_star_eigenvectorUnitary
  have he (i j : Tri) : ip (B.row i) (B.row j) = (B * Bᴴ) j i := by
    simp [ip, dotProduct, row_apply, Matrix.mul_apply, mul_comm]
  refine ⟨A.col, B.row, ?_, ?_, ?_, ?_⟩
  · funext ⟨i,j⟩
    have e := congrArg (fun M : LocalOp => M i j) hab
    simp only [diagKet, Pi.add_apply, productVec, col_apply, row_apply]
    simpa [Matrix.mul_apply, T, Fin.sum_univ_succ, add_assoc] using e
  · apply Eq.trans _ ha
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, smallOuter, vecMulVec_apply, col_apply]
  · intro i j hij
    rw [he,hb,diagonal_apply_ne _ (Ne.symm hij)]
  · have htr : (B * Bᴴ).trace = mass v := by
      rw [show B = Aᴴ * T from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc T, trace_mul_comm, Matrix.mul_assoc,
        ha, Matrix.mul_one]
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.star_def, T, of_apply, mass]
      exact Finset.sum_comm
    have hsum : ((∑ i, weight (B.row i) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      simp_rw [← ip_weight, he]
      exact htr.trans hm
    exact_mod_cast hsum

theorem small_mul (a b : LocalVec) :
    smallOuter a * smallOuter b = vecMulVec a (ip a b • star b) :=
  vecMulVec_mul_vecMulVec _ _ _ _

theorem orth_sum (b : Tri → LocalVec) (ho : OrthRows b) (q : Tri → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hb : ∀ i, q i * weight (b i) ≤ 1) :
    (1 - ∑ i, q i • smallOuter (b i) : LocalOp).PosSemidef := by
  let P (i : Tri) := q i • smallOuter (b i)
  let M := ∑ i, P i
  have hp (i : Tri) : (P i).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).smul (hq i)
  have hm : M.IsHermitian := (posSemidef_sum _ (fun i _ => hp i)).1
  have hid (i : Tri) : P i * M = (q i * weight (b i)) • P i := by
    unfold M
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · unfold P
      rw [Matrix.smul_mul, Matrix.mul_smul, small_mul, ip_weight, vecMulVec_smul]
      ext j k
      simp only [smallOuter, Complex.real_smul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    · intro j _ hji
      unfold P
      rw [Matrix.smul_mul, Matrix.mul_smul, small_mul, ho i j (Ne.symm hji)]
      simp
    · simp
  have hres : (M - M * M).PosSemidef := by
    have he : M - M * M = ∑ i, (1 - q i * weight (b i)) • P i := by
      conv_lhs => lhs; unfold M
      conv_lhs => rhs; lhs; unfold M
      rw [Matrix.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hid,sub_smul,one_smul]
    rw [he]
    exact posSemidef_sum _ fun i _ => (hp i).smul (sub_nonneg.mpr (hb i))
  have he : 1 - M = (1 - M)ᴴ * (1-M) + (M - M*M) := by
    rw [conjTranspose_sub,conjTranspose_one,hm.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one]
    abel
  change (1 - M).PosSemidef
  rw [he]
  exact (posSemidef_conjTranspose_mul_self _).add hres

#print axioms rows_exist
#print axioms orth_sum
end Qutrit
