import sos.Symmetry

/-! Real orthogonality for Pauli words with different initial labels. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

variable {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
  {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
  (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
  (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)

private theorem apply_mul {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem append_charge (a b : List ℕ) :
    (chargeW (a ++ b)).val = (chargeW a).val ^^^ (chargeW b).val := by
  induction a with
  | nil => simp [chargeW]
  | cons l a ih =>
    simp only [List.cons_append, chargeW, xor16, ih, Nat.xor_assoc]

private theorem rev_charge (a : List ℕ) :
    (chargeW a.reverse).val = (chargeW a).val := by
  induction a with
  | nil => rfl
  | cons l a ih =>
    rw [List.reverse_cons,append_charge,ih]
    simp [chargeW,xor16,Nat.xor_comm]

def label (x : Fin 4) (m : Fin 16) : ℕ := 16*x.val + m.val

theorem mask_label (x : Fin 4) (m : Fin 16) : letterMask (label x m) = m := by
  apply Fin.ext
  simp only [letterMask,label]
  omega

theorem chal_label (x : Fin 4) (m : Fin 16) : letterChal (label x m) = x := by
  apply Fin.ext
  simp only [letterChal,label]
  omega

theorem pair_charge (x : Fin 4) (i j : Fin 16) (a : List ℕ) :
    (chargeW ((label x i :: a).reverse ++ (label x j :: a))).val = i.val ^^^ j.val := by
  rw [append_charge, rev_charge]
  simp only [chargeW, mask_label, xor16]
  rw [Nat.xor_assoc, ← Nat.xor_assoc (chargeW a).val, Nat.xor_comm (chargeW a).val j.val,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def wordVec (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (y : Fin 4) (a b : List ℕ) :=
  (evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ y)

include hU hV

theorem word_norm (ψ : EuclideanSpace ℂ (Idx dA dB)) (y : Fin 4) (a b : List ℕ) :
    ‖wordVec U V ψ y a b‖ ^ 2 = ‖gVec U V ψ y‖ ^ 2 := by
  have h : (evalWordA U a * evalWordB V b : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ *
      (evalWordA U a * evalWordB V b) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (evalWordA U a)ᴴ,
        evalWordA_unitary hU,Matrix.one_mul,evalWordB_unitary hV]
  unfold wordVec
  rw [← re_inner_self_eq_norm_sq,← re_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← apply_mul,h,Matrix.toLpLin_one,
    LinearMap.id_apply]

theorem overlap (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4)
    (a b : List ℕ) (i : Fin 16) (hi : i.val &&& allowedA x = i.val) :
    (⟪gVec U V ψ x, wordVec U V ψ y (label x i :: a) b⟫_ℂ).re =
      rawMom U V ψ x y a b := by
  simp only [wordVec,evalWordA,chal_label,mask_label,Matrix.mul_assoc,apply_mul]
  rw [← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      opA_herm]
  have hh : (opA U x i).toEuclideanLin (gVec U V ψ x) = gVec U V ψ x := by
    rw [gVec,← apply_mul,opA_bellProj hU hV x i hi]
  rw [hh,rawMom,apply_mul]

theorem orthogonal (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4)
    (a b : List ℕ) (i j : Fin 16) (hij : (i.val ^^^ j.val) &&& allowedB y ≠ 0) :
    (⟪wordVec U V ψ y (label x i :: a) b, wordVec U V ψ y (label x j :: a) b⟫_ℂ).re = 0 := by
  let u := label x i :: a
  let w := label x j :: a
  have h : rawMom U V ψ y y (u.reverse ++ w) [] = 0 :=
    rawMom_zero_of_antiB hU hV ψ y _ (by unfold u w; rw [pair_charge]; exact hij)
  have hs : rawMom U V ψ y y (joinW u.reverse w) (joinW b.reverse b) = 0 := by
    unfold rawMom at h ⊢
    rw [evalWordA_join hU,evalWordB_join hV,← evalWordB_conjTranspose,
        evalWordB_unitary hV,← evalWordA_append]
    exact h
  change (⟪wordVec U V ψ y u b, wordVec U V ψ y w b⟫_ℂ).re = 0
  unfold wordVec
  rw [rawMom_inner_word hU hV,hs,mul_zero]

/-- All masks need only be distinguished by a wire assigned to Bob in y. -/
theorem multiplier (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List ℕ)
    {N : ℕ} (m : Fin N → Fin 16) (r : ℝ) (hr : 0 < r) (hN : (N:ℝ) = r^2)
    (hx : ∀ i, (m i).val &&& allowedA x = (m i).val)
    (hy : ∀ i j, i ≠ j → ((m i).val ^^^ (m j).val) &&& allowedB y ≠ 0) :
    r * |rawMom U V ψ x y a b| ≤ ‖gVec U V ψ x‖ * ‖gVec U V ψ y‖ := by
  let w := fun i => wordVec U V ψ y (label x (m i) :: a) b
  let S := ∑ i, w i
  have hdiag (i : Fin N) :
      ∑ j, (⟪w i,w j⟫_ℂ).re = ‖gVec U V ψ y‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [re_inner_self_eq_norm_sq]
      exact word_norm hU hV ψ y _ _
    · intro j _ hj
      exact orthogonal hU hV ψ x y a b _ _ (hy i j hj.symm)
    · simp
  have hnorm : ‖S‖ = r * ‖gVec U V ψ y‖ := by
    have hsq : ‖S‖^2 = (r * ‖gVec U V ψ y‖)^2 := by
      rw [←re_inner_self_eq_norm_sq]
      unfold S
      rw [sum_inner]
      simp only [inner_sum,Complex.re_sum,hdiag,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hN,mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg S) (by positivity)).mp hsq
  have hinner : (⟪gVec U V ψ x,S⟫_ℂ).re = r^2*rawMom U V ψ x y a b := by
    have hi (i : Fin N) : (⟪gVec U V ψ x,w i⟫_ℂ).re = rawMom U V ψ x y a b :=
      overlap hU hV ψ x y a b _ (hx i)
    simp only [S,inner_sum,Complex.re_sum,hi,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hN]
  have hc := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (gVec U V ψ x) S)
  rw [hinner,hnorm,abs_mul,abs_of_nonneg (sq_nonneg r)] at hc
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [hc]

end Clone2.SOS.WordBound
