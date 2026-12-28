import FairCube

/-! Hereditary cubic influence bound. We use a decreasing component
count, whose drop on addition of a bit is diminishing. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {e : E} {f : Finset E → ℝ}

def drop (f : Finset E → ℝ) (W : Finset E) (e : E) := f W - f (insert e W)

structure Law (f : Finset E → ℝ) : Prop where
  unit : ∀ W, 1 ≤ f W
  range : ∀ W e, 0 ≤ drop f W e ∧ drop f W e ≤ 1
  diminish : ∀ ⦃W X⦄, W ⊆ X → ∀ e, drop f X e ≤ drop f W e
  cheap : ∀ R W, 6*f W ≤ (∑ e ∈ R, drop f W e) ∨ f W ≤ 4096*avg R W f

lemma Law.mean (h : Law f) (R W : Finset E) : 1 ≤ avg R W f :=
  lower fun _ _ => h.unit _

lemma Law.half (h : Law f) (he : e ∈ R) (W : Finset E) :
    0 ≤ jump R W f e ∧ 2*jump R W f e ≤ drop f W e := by
  have h₂ := two_jump W f he
  have hr : 0 ≤ 2*jump R W f e := by
    rw [h₂]
    exact lower fun _ _ => (h.range _ _).1
  refine ⟨by linarith,?_⟩
  rw [h₂]
  exact upper fun _ _ => h.diminish subset_union_left _

lemma Law.total_nn (h : Law f) (R W : Finset E) : 0 ≤ total R W f :=
  sum_nonneg fun _ he => (h.half he W).1

lemma Law.start_le (h : Law f) (R W : Finset E) : f W ≤ avg R W f + R.card := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    have h₁ := ih W
    have h₂ := ih (insert e W)
    have h₃ := (h.range W e).2
    unfold drop at h₃
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂,h₃,bit_add W f he]

lemma Law.basic (h : Law f) (R W : Finset E) : total R W f ≤ f W - avg R W f := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp [total]
  | @insert e R he ih =>
    have ha := split_total W f (mem_insert_self e R)
    rw [erase_insert he] at ha
    have hu := (h.half (mem_insert_self e R) W).2
    unfold drop at hu
    linarith only [ih W,ih (insert e W),ha,hu,bit_add W f he]

def coeff : ℝ := 4096^2

lemma coeff_pos : 0 < coeff := by norm_num [coeff]

lemma small_case (h : Law f) (hs : f W ≤ 4096*avg R W f) :
    (total R W f)^3 ≤ coeff * f W * (avg R W f)^2 := by
  have h₁ := h.mean R W
  have h₂ := h.unit W
  have hi := pow_le_pow_left₀ (h.total_nn R W)
    ((h.basic R W).trans (by linarith : f W - avg R W f ≤ f W)) 3
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ f W) hs 2)
    (by linarith : 0 ≤ f W)
  unfold coeff
  linarith only [hi,hu]

lemma tangent_cubic {z a b : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (h : z^3 ≤ a*b^2) {t : ℝ} (ht : 0 ≤ t) : 3*z*t^2 ≤ a+2*b*t^3 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  have haux := mul_nonneg (sq_nonneg (z-t*b)) (by positivity : 0 ≤ z+2*t*b)
  linarith only [haux,h]

lemma finish_cubic {z a b : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (h : ∀ t : ℝ, 0 ≤ t → 3*z*t^2 ≤ a+2*b*t^3) : z^3 ≤ a*b^2 := by
  have ht := h (z/b) (div_nonneg hz hb.le)
  field_simp at ht
  linarith only [ht]

lemma power_three {m I k u : ℝ} (hm : 1 < m) (hk : 0 ≤ k) (hu : 0 < u)
    (hi : 0 ≤ I)
    (h : ∀ t : ℝ, 0 ≤ t →
      3*(2*(m-1)*I)*t^2 ≤ coeff*(2*(m-3)*k)+2*(2*m*u)*t^3) :
    I^3 ≤ coeff*k*u^2 := by
  have hp := finish_cubic (show 0 < 2*m*u by positivity)
    (show 0 ≤ 2*(m-1)*I from mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hi) h
  have hs := mul_nonneg (by linarith : 0 ≤ 3*m-1)
    (show 0 ≤ coeff*k*u^2 from mul_nonneg (mul_nonneg coeff_pos.le hk) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < (m-1)^3 from pow_pos (by linarith) _)
  linarith only [hp,hs]

#print axioms Law.basic
#print axioms power_three
end FairCube
