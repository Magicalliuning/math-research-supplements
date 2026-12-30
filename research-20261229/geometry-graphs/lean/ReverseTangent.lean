import ReverseMoment

/-! Elementary tangent summation in the reciprocal-moment bound. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube

lemma bern_tangent (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ((j:ℝ)+1)*y^j ≤ 1+(j:ℝ)*y^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (pow_nonneg hy j))
      (sq_nonneg (y-1))
    rw [Nat.cast_succ,pow_succ y (j+1),pow_succ]
    rw [pow_succ] at ih
    linarith only [ih,hp]

lemma inv_tangent {j : ℕ} {c m x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : 1 ≤ c^j*m) :
    ((j:ℝ)+1)*x^j ≤ m + (j:ℝ)*x^(j+1)*c := by
  have hp : 0 < c^j := lt_of_le_of_ne (pow_nonneg hc _) (by
    intro hz
    rw [← hz,zero_mul] at h
    norm_num at h)
  apply le_of_mul_le_mul_left _ hp
  have ha := bern_tangent j (mul_nonneg hx hc)
  rw [mul_pow,mul_pow,pow_succ x,pow_succ c] at ha
  rw [pow_succ x]
  linarith only [ha,h]

theorem dual_pow {j : ℕ} {L B M : ℝ} (hl : 0 ≤ L) (hb : 0 < B)
    (h : ∀ x : ℝ, 0 ≤ x → ((j:ℝ)+1)*x^j*L ≤ M+(j:ℝ)*x^(j+1)*B) :
    L^(j+1) ≤ B^j*M := by
  have hi := h (L/B) (by positivity)
  rw [pow_succ (L/B),div_pow] at hi
  have ht : ((j:ℝ)+1)*(L^j/B^j)*L ≤ M+(j:ℝ)*(L^j/B^j)*L := by
    convert hi using 1
    field_simp
  have hz : L^j/B^j*L ≤ M := by linarith only [ht]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hz
  rwa [pow_succ,mul_comm (B^j)]

variable {E : Type*} [DecidableEq E] {R F : Finset E}

def inside (R : Finset E) (x : Finset E) := mark (fun y => y ⊆ R) x

theorem restrict_avg (h : R ⊆ F) (f : Finset E → ℝ) :
    avg F ∅ (fun x => inside R x*f x) =
      avg F ∅ (inside R) * avg R ∅ f := by
  have he : (F.powerset.filter fun x => x ⊆ R) = R.powerset := by
    ext x
    simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
    exact fun hx => hx.trans h
  simp only [avg,inside,mark,empty_union,ite_mul,one_mul,zero_mul,← sum_filter,he,
    sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma inside_pos (F R : Finset E) : 0 < avg F ∅ (inside R) := by
  have he : (∅ : Finset E) ∈ F.powerset := mem_powerset.mpr (empty_subset _)
  exact div_pos (sum_pos' (fun x _ => by simp only [inside,mark]; split <;> norm_num)
    ⟨∅,he,by simp [inside,mark]⟩) (by positivity)

#print axioms inv_tangent
#print axioms dual_pow
#print axioms restrict_avg
end FairCube
