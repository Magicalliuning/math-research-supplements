import BiasedCube

/-! Bound the fair exponential average by a plain biased expectation;
bound the residual number of merging bits in a biased completion. -/
noncomputable section
open Finset Real
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {e : E}
  {f : Finset E → ℝ} {p t : ℝ}

lemma Law.bias_shift (h : Law f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (R W : Finset E) (e : E) :
    0 ≤ bias p R W f - bias p R (insert e W) f ∧
    bias p R W f - bias p R (insert e W) f ≤ 1 := by
  rw [bias_force,bias_diff]
  exact ⟨bias_lower hp hp' (fun _ _ => (h.range _ _).1),
    bias_upper hp hp' (fun _ _ => (h.range _ _).2)⟩

lemma exp_shift {a b : ℝ} (ht : 0 ≤ t) (hs : 2*p*exp t ≤ 1) (hp : 0 ≤ p)
    (ha : 0 ≤ a-b) (hb : a-b ≤ 1) :
    exp (t*a)+exp (t*b) ≤ 2*exp (t*((1-p)*a+p*b)) := by
  let u := t*(a-b)
  have hu : 0 ≤ u := mul_nonneg ht ha
  have hv : u ≤ t := by simpa [u] using mul_le_mul_of_nonneg_left hb ht
  have hx : 2*p ≤ exp (-u) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv) (by positivity : 0 ≤ 2*p)).trans hs
  have hy := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hy
  have hz : 1+exp (-u) ≤ 2*exp (-(p*u)) := by
    linarith only [hy,mul_le_mul_of_nonneg_right hx hu,add_one_le_exp (-(p*u))]
  have he := mul_le_mul_of_nonneg_left hz (exp_pos (t*a)).le
  rw [mul_add,mul_one,← exp_add,mul_left_comm,← exp_add] at he
  rw [show t*a+-u=t*b by unfold u; ring,
      show t*a+-(p*u)=t*((1-p)*a+p*b) by unfold u; ring] at he
  exact he

theorem Law.exp_tilt (h : Law f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (hs : 2*p*exp t ≤ 1) (R W : Finset E) :
    avg R W (fun x => exp (t*f x)) ≤ exp (t*bias p R W f) := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    rw [bias_insert p W _ he]
    obtain ⟨ha,hb⟩ := h.bias_shift hp hp' R W e
    linarith only [exp_shift ht hs hp ha hb,ih W,ih (insert e W),
      bit_add W (fun x => exp (t*f x)) he]

lemma Law.bias_residual (h : Law f) (hp : 0 ≤ p) (hp' : p ≤ 1) (R W : Finset E) :
    bias p R W f + p*bias p R W (fun x => ∑ u ∈ R, drop f x u) ≤ f W := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    have h₁ : bias p R W (fun x => drop f x e) ≤ drop f W e :=
      bias_upper hp hp' fun _ _ => h.diminish subset_union_left e
    have h₂ : bias p R (insert e W) (fun x => drop f x e) = 0 := by
      simp only [bias,drop,insert_union,insert_idem,sub_self,mul_zero,sum_const_zero]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p)
    have h₄ := mul_le_mul_of_nonneg_left (add_le_add (ih W) h₃) (sub_nonneg.mpr hp')
    have h₅ := mul_nonneg (sq_nonneg p) (h.range W e).1
    simp_rw [sum_insert he]
    rw [bias_insert p W f he,bias_insert p W _ he,bias_add,bias_add,h₂]
    unfold drop at h₄ h₅ ih
    unfold drop
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_left (ih (insert e W)) hp]

#print axioms Law.exp_tilt
#print axioms Law.bias_residual
end FairCube
