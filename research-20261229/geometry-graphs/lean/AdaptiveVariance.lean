import CubicTail

/-! Always reveal a low-influence bit. Near the leaves, charge instead
to an arbitrary nonnegative function that covers squared jumps. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {f g b : Finset E → ℝ} {T : ℕ}

theorem square_mean (R W : Finset E) (f : Finset E → ℝ) :
    avg R W f ^ 2 ≤ avg R W (fun x => f x^2) := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    have h₁ := ih W
    have h₂ := ih (insert e W)
    have hs := bit_add W f he
    have hs' := congrArg (· ^ 2) hs
    linarith only [h₁,h₂,hs',sq_nonneg (avg R W f - avg R (insert e W) f),
      bit_add W (fun x => f x^2) he]

structure Covered (f g b : Finset E → ℝ) : Prop where
  nn : ∀ x, 0 ≤ b x
  byDrop : ∀ R W, ∀ e ∈ R, (jump R W g e)^2 ≤ (jump R W f e)^2
  byCost : ∀ R W, ∀ e ∈ R, (jump R W g e)^2 ≤ avg R W b

lemma choose_bit (h : Law f) (hc : Covered f g b) (ht : 0 < T)
    (hn : R.Nonempty) (W : Finset E) :
    ∃ e ∈ R,
      (jump R W g e)^2 + (↑(min T (R.card-1)):ℝ)*avg R W b +
        pen T (R.card-1)*avg R W (fun x => f x^2) ≤
      (↑(min T R.card):ℝ)*avg R W b + pen T R.card*avg R W (fun x => f x^2) := by
  have hm := card_pos.mpr hn
  obtain ⟨e,he,he'⟩ := h.small_bit hn W
  refine ⟨e,he,?_⟩
  rcases le_or_gt R.card T with hl|hl
  · rw [min_eq_right hl,min_eq_right (by omega : R.card-1 ≤ T),pen,pen,
      max_eq_left hl,max_eq_left (by omega : R.card-1 ≤ T),
      Nat.cast_sub (by omega : 1 ≤ R.card),Nat.cast_one]
    linarith only [hc.byCost R W e he]
  rw [min_eq_left hl.le,min_eq_left (by omega : T ≤ R.card-1)]
  have h₁ := (hc.byDrop R W e he).trans (cubic_square hm he' (h.half he W).1)
  have h₂ := mul_le_mul (pen_inc ht hl) (square_mean R W f) (sq_nonneg _)
    (le_trans (by have := root_nn R.card; positivity) (pen_inc ht hl))
  linarith only [h₁,h₂]

theorem adaptive (h : Law f) (hc : Covered f g b) (ht : 0 < T) (R W : Finset E) :
    variance R W g ≤ (↑(min T R.card):ℝ)*avg R W b +
      pen T R.card*avg R W (fun x => f x^2) := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hn
    · simp [variance,pen_zero]
    obtain ⟨e,he,ha⟩ := choose_bit h hc ht hn W
    have hb := ih _ (erase_ssubset he) W
    have hc' := ih _ (erase_ssubset he) (insert e W)
    rw [card_erase_of_mem he] at hb hc'
    have hd := add_le_add hb hc'
    rw [add_add_add_comm _ (_ * avg _ _ _) _ (_ * avg _ _ _),← mul_add,← mul_add,
      split W b he,split W (fun x => f x^2) he] at hd
    linarith only [hd,ha,split_var W g he]

theorem adaptive_bound (h : Law f) (hc : Covered f g b) (ht : 0 < T) (R W : Finset E) :
    variance R W g ≤ (T:ℝ)*avg R W b +
      2^17*3*root T*avg R W (fun x => f x^2) := by
  apply le_trans (adaptive h hc ht R W)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
    (lower fun _ _ => hc.nn _)) (mul_le_mul_of_nonneg_right (pen_limit _ _)
      (lower fun _ _ => sq_nonneg _))

theorem adaptive_pow (h : Law f) (hc : Covered f g b) (w : ℕ) (R W : Finset E) :
    variance R W g ≤ 2^(3*w)*avg R W b +
      (2^17*3/(2:ℝ)^w)*avg R W (fun x => f x^2) := by
  have he := adaptive_bound h hc (by positivity : 0 < 2^(3*w)) R W
  rw [pen_pow,Nat.cast_pow,Nat.cast_ofNat] at he
  simpa only [mul_one_div] using he

#print axioms adaptive
#print axioms adaptive_pow
end FairCube
