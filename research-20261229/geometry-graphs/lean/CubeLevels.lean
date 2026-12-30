import AdaptiveVariance

/-! Consequences on the fair cube: a dimension-free second moment
and a quantitative lower bound on every upper boundary. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {f g : Finset E → ℝ}
  {A : Finset E → Prop}

theorem avg_add (R W : Finset E) (f g : Finset E → ℝ) :
    avg R W (fun x => f x + g x) = avg R W f + avg R W g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_scale (R W : Finset E) (a : ℝ) (f : Finset E → ℝ) :
    avg R W (fun x => a*f x) = a * avg R W f := by
  simp only [avg,← mul_sum,mul_div_assoc]

lemma centered (R W : Finset E) (f : Finset E → ℝ) :
    variance R W f = avg R W (fun x => (f x-avg R W f)^2) := by
  have he : (fun x => (f x-avg R W f)^2) = fun x => f x^2 +
      (-(2*avg R W f)*f x+(avg R W f)^2) := by funext x; ring
  rw [he,avg_add,avg_add,avg_scale,avg_const,variance]
  ring

lemma var_mark (R W : Finset E) (A : Finset E → Prop) :
    variance R W (mark A) = avg R W (mark A)*(1-avg R W (mark A)) := by
  have he : (fun x => mark A x^2) = mark A := by
    funext x
    by_cases h : A x <;> simp [mark,h]
  rw [variance,he]
  ring

lemma Law.covers_self (h : Law f) : Covered f f (fun _ => 1/4) := by
  refine ⟨fun _ => by norm_num,fun _ _ _ _ => le_rfl,?_⟩
  intro R W e he
  rw [avg_const]
  obtain ⟨hp,hq⟩ := h.half he W
  have hr := (h.range W e).2
  nlinarith

lemma atom_square (ha : ∀ X, A X → f X = 1)
    (hh : 1/2 ≤ avg R W (mark A)) :
    avg R W (fun x => f x^2) ≤ 5*variance R W f + 2 := by
  have h : (1-avg R W f)^2/2 ≤ variance R W f := by
    rw [centered]
    apply le_trans (b := (1-avg R W f)^2*avg R W (mark A))
    · linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (1-avg R W f))]
    rw [← avg_scale]
    apply mono
    intro x _
    by_cases hx : A (W ∪ x)
    · simp [mark,hx,ha _ hx]
    simp only [mark,if_neg hx,mul_zero]
    exact sq_nonneg _
  unfold variance at h ⊢
  linarith only [h,sq_nonneg (avg R W f-2)]

theorem Law.second (h : Law f) (ha : ∀ X, A X → f X = 1)
    (hh : 1/2 ≤ avg R W (mark A)) :
    avg R W (fun x => f x^2) < 2^68 := by
  have he := adaptive_pow h h.covers_self 21 R W
  rw [avg_const] at he
  norm_num at he
  linarith only [he,atom_square ha hh]

def level (f : Finset E → ℝ) (s : ℝ) := mark fun x => f x ≤ s
def strip (f : Finset E → ℝ) (s : ℝ) := mark fun x => s < f x ∧ f x ≤ s+1

theorem Law.covers_level (h : Law f)
    (hd : ∀ x e, drop f x e = 0 ∨ drop f x e = 1) (s : ℝ) :
    Covered f (level f s) (strip f s) := by
  have hb : ∀ x, 0 ≤ strip f s x := by
    intro x; unfold strip mark; split <;> norm_num
  have hl (x : Finset E) (e : E) :
      0 ≤ level f s (insert e x) - level f s x ∧
      level f s (insert e x) - level f s x ≤ drop f x e ∧
      level f s (insert e x) - level f s x ≤ strip f s x := by
    have hg := hd x e
    have hr := h.range x e
    unfold drop at hg hr ⊢
    by_cases hx : f x ≤ s
    · have hx' : f (insert e x) ≤ s := by linarith
      simp [level,strip,mark,hx,hx',hr.1,not_lt.mpr hx]
    by_cases hx' : f (insert e x) ≤ s
    · have he : f x-f (insert e x) = 1 := hg.resolve_left (by intro he; linarith)
      have hp : f x ≤ s+1 := by linarith
      simp [level,strip,mark,hx,hx',he,hp,lt_of_not_ge hx]
    simp only [level,mark,if_neg hx,if_neg hx',sub_self]
    exact ⟨le_rfl,hr.1,hb x⟩
  have hm (R W : Finset E) (e : E) : 0 ≤ -jump R W (level f s) e ∧
      -jump R W (level f s) e ≤ jump R W f e ∧
      -jump R W (level f s) e ≤ avg R W (strip f s) := by
    rw [jump_value,jump_value]
    have hs : -avg R W (fun x => level f s x - level f s (insert e x)) =
      avg R W (fun x => level f s (insert e x) - level f s x) := by
      simp only [avg,← neg_div,← sum_neg_distrib,neg_sub]
    rw [hs]
    exact ⟨lower fun _ _ => (hl _ _).1,mono fun _ _ => (hl _ _).2.1,
      mono fun _ _ => (hl _ _).2.2⟩
  refine ⟨hb,?_,?_⟩
  · intro R W e _
    have hh := hm R W e
    simpa using pow_le_pow_left₀ hh.1 hh.2.1 2
  intro R W e he
  obtain ⟨hp,hq,hr⟩ := hm R W e
  have hh := (h.half he W).2
  have hs := (h.range W e).2
  nlinarith

theorem Law.boundary (h : Law f) (ha : ∀ X, A X → f X = 1)
    (hh : 1/2 ≤ avg R W (mark A)) (hd : ∀ x e, drop f x e = 0 ∨ drop f x e = 1)
    (s : ℝ) (w : ℕ) :
    avg R W (level f s)*(1-avg R W (level f s)) <
      2^(3*w)*avg R W (strip f s) + 3*2^85/(2:ℝ)^w := by
  have he := adaptive_pow h (h.covers_level hd s) w R W
  unfold level at he ⊢
  rw [var_mark] at he
  apply lt_of_le_of_lt he
  apply add_lt_add_right
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (h.second ha hh) (by positivity))
  ring

set_option exponentiation.threshold 400 in
theorem Law.beyond_half (h : Law f) (hd : ∀ x e, drop f x e = 0 ∨ drop f x e = 1)
    (hh : avg R W (level f 1) = 1/2) :
    1 < 2^271 * avg R W (strip f 1) := by
  have hg := h.boundary (A := fun X => f X ≤ 1)
    (fun X hX => le_antisymm hX (h.unit X)) hh.ge hd 1 89
  rw [hh] at hg
  norm_num at hg
  rw [show (2:ℝ)^271 = 16*2^267 by rw [show (271:ℕ)=4+267 by decide,pow_add]; norm_num]
  linarith only [hg]

#print axioms Law.second
#print axioms Law.boundary
#print axioms Law.beyond_half
end FairCube
