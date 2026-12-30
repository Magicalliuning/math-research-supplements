import word_bound.Symmetric

/-! A simultaneous bound for several Pauli-word moments which are distinguished
    on the wires sent to Bob in the second question. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

variable {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
  {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
  (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
  (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
  {ι : Type*} [Fintype ι]

def distinguished (y : Fin 4) (a : ι → List ℕ) :=
  ∀ i j, i ≠ j →
    ((chargeW (a i)).val ^^^ (chargeW (a j)).val) &&& allowedB y ≠ 0

private theorem charge_pair (a c : List ℕ) :
    (chargeW (a.reverse ++ c)).val = (chargeW a).val ^^^ (chargeW c).val := by
  have app (u v : List ℕ) :
      (chargeW (u ++ v)).val = (chargeW u).val ^^^ (chargeW v).val := by
    induction u with
    | nil => simp [chargeW]
    | cons l u ih => simp only [List.cons_append,chargeW,xor16,ih,Nat.xor_assoc]
  have rev (u : List ℕ) : (chargeW u.reverse).val = (chargeW u).val := by
    induction u with
    | nil => rfl
    | cons l u ih => rw [List.reverse_cons, app, ih]; simp [chargeW,xor16,Nat.xor_comm]
  rw [app,rev]

include hU hV
theorem cross_zero (ψ : EuclideanSpace ℂ (Idx dA dB)) (y : Fin 4)
    (a c b : List ℕ) (h : ((chargeW a).val ^^^ (chargeW c).val) &&& allowedB y ≠ 0) :
    (⟪wordVec U V ψ y a b,wordVec U V ψ y c b⟫_ℂ).re = 0 := by
  have hz := rawMom_zero_of_antiB hU hV ψ y (a.reverse ++ c) (by rw [charge_pair];exact h)
  have he : rawMom U V ψ y y (joinW a.reverse c) (joinW b.reverse b) = 0 := by
    unfold rawMom at hz ⊢
    rw [evalWordA_join hU,evalWordB_join hV,←evalWordB_conjTranspose,
      evalWordB_unitary hV,←evalWordA_append]
    exact hz
  unfold wordVec
  rw [rawMom_inner_word hU hV,he,mul_zero]

theorem sum_sq (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4)
    (a : ι → List ℕ) (b : List ℕ) (ha : distinguished y a) :
    ∑ i, (rawMom U V ψ x y (a i) b)^2 ≤ ‖gVec U V ψ x‖^2 * ‖gVec U V ψ y‖^2 := by
  classical
  let r := fun i => rawMom U V ψ x y (a i) b
  let w := fun i => (r i : ℂ) • wordVec U V ψ y (a i) b
  let S := ∑ i, w i
  let R := ∑ i, (r i)^2
  have hdiag (i : ι) :
      ∑ j, (⟪w i,w j⟫_ℂ).re = (r i)^2*‖gVec U V ψ y‖^2 := by
    rw [Finset.sum_eq_single i]
    · rw [re_inner_self_eq_norm_sq]
      unfold w
      rw [norm_smul,mul_pow,word_norm hU hV,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · intro j _ hj
      simp only [w,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
        cross_zero hU hV ψ y _ _ _ (ha i j hj.symm),mul_zero]
    · simp
  have hn : ‖S‖^2 = R*‖gVec U V ψ y‖^2 := by
    rw [← re_inner_self_eq_norm_sq]
    unfold S
    rw [sum_inner]
    simp only [inner_sum,Complex.re_sum,hdiag,← Finset.sum_mul,R]
  have he : (⟪gVec U V ψ x,S⟫_ℂ).re = R := by
    unfold S R
    rw [inner_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w,inner_smul_right,Complex.re_ofReal_mul,sq]
    rfl
  have hc := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (gVec U V ψ x) S)
  rw [he] at hc
  change R ≤ _
  rcases (show 0 ≤ R from Finset.sum_nonneg fun i _ => sq_nonneg _).eq_or_lt with hr|hr
  · rw [←hr];positivity
  have h₂ := pow_le_pow_left₀ (abs_nonneg R) hc 2
  rw [sq_abs,mul_pow,hn] at h₂
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [h₂]

end Clone2.SOS.WordBound
