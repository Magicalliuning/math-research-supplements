import Polarize
noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
variable {X : State A B} {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

omit [DecidableEq B] [Fintype A] in
theorem insert_apply (Z : Matrix A B ℂ) (v : Label × B → ℂ) (i : Label) (a : A) :
    (insert Z *ᵥ v) (i,a) = (Z *ᵥ fun b => v (i,b)) a := by
  simp only [mulVec, dotProduct, insert, Fintype.sum_prod_type, ite_mul, zero_mul,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem ker_backward (h : Opt X L q) (v : Label × B → ℂ) (hy : insert (read X) *ᵥ v = 0) :
    X *ᵥ v = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨⟨k,b⟩,hk⟩ := Function.ne_iff.mp hv
  funext ⟨i,a⟩
  let w : Label × B → ℂ := fun p => if p.1 = i then v (k,p.2) else 0
  have hw : insert (read X) *ᵥ w = 0 := by
    funext ⟨j,c⟩
    rw [insert_apply]
    by_cases hj : j = i
    · simpa only [w,if_pos hj,Pi.zero_apply,insert_apply] using congrFun hy (k,c)
    · simp [w,hj,Matrix.mulVec,dotProduct]
  have he := Matrix.ext_iff.mpr (cross_vanish h v w hy hw) a b
  simp only [op1,mul_vecMulVec,read,vecMulVec_apply,w,Pi.star_apply,apply_ite star,
    star_zero,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_right (star_ne_zero.mpr hk)

theorem same_ker (h : Opt X L q) :
    LinearMap.ker X.mulVecLin = LinearMap.ker (insert (read X)).mulVecLin := by
  ext v
  exact ⟨ker_forward h v, ker_backward h v⟩

omit [Fintype A] [DecidableEq B] in
def splitKer (Z : Matrix A B ℂ) :
    LinearMap.ker (insert Z).mulVecLin ≃ₗ[ℂ] (Label → LinearMap.ker Z.mulVecLin) where
  toFun v i := ⟨fun b => v.val (i,b), by
    have h : insert Z *ᵥ v.val = 0 := v.property
    change (Z *ᵥ fun b => v.val (i,b)) = 0
    funext a
    simpa only [insert_apply,Pi.zero_apply] using congrFun h (i,a)⟩
  invFun w := ⟨fun p => (w p.1).val p.2, by
    change (insert Z *ᵥ fun p => (w p.1).val p.2) = 0
    funext ⟨i,a⟩
    rw [insert_apply]
    exact congrFun (show Z *ᵥ (w i).val = 0 from (w i).property) a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_multiple (h : Opt X L q) : X.rank = 4 * (read X).rank := by
  have hx := X.mulVecLin.finrank_range_add_finrank_ker
  have hz := (read X).mulVecLin.finrank_range_add_finrank_ker
  rw [same_ker h, (splitKer (read X)).finrank_eq] at hx
  simp only [Module.finrank_pi, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, smul_eq_mul,Label] at hx hz
  unfold Matrix.rank
  rw [← hz, mul_add] at hx
  exact Nat.add_right_cancel hx

end Clone2.Bell
