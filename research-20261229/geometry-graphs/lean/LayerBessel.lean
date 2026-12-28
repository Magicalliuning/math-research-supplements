import CubeLevels

/-! The projection of a function to its singleton characters on a
fair cube.  We give a finite induction that also works with fixed bits. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {e : E}
  {f g : Finset E → ℝ}

theorem bessel (R W : Finset E) (g : Finset E → ℝ) :
    (∑ e ∈ R, jump R W g e ^ 2) ≤ variance R W g := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp [variance]
    have hp (u : E) (_ : u ∈ R.erase e) : 2 * jump R W g u ^ 2 ≤
        jump (R.erase e) W g u ^ 2 + jump (R.erase e) (insert e W) g u ^ 2 := by
      have hj : jump (R.erase e) W g u + jump (R.erase e) (insert e W) g u =
          2*jump R W g u := by
        unfold jump
        rw [insert_comm u e W]
        linarith only [split W g he,split (insert u W) g he]
      linarith only [congrArg (· ^ 2) hj,
        sq_nonneg (jump (R.erase e) W g u-jump (R.erase e) (insert e W) g u)]
    have h := sum_le_sum hp
    rw [← mul_sum,sum_add_distrib] at h
    rw [← sum_erase_add R _ he]
    linarith only [h,ih _ (erase_ssubset he) W,ih _ (erase_ssubset he) (insert e W),
      split_var W g he]

lemma mark_bounds (R W : Finset E) (A : Finset E → Prop) :
    0 ≤ avg R W (mark A) ∧ avg R W (mark A) ≤ 1 := by
  constructor
  · apply lower
    intro x _
    unfold mark
    split <;> norm_num
  apply upper
  intro x _
  unfold mark
  split <;> norm_num

theorem level_bessel (R W : Finset E) (f : Finset E → ℝ) (t : ℝ) :
    (∑ e ∈ R, jump R W (level f t) e ^ 2) ≤ avg R W (level f t) ∧
    (∑ e ∈ R, jump R W (level f t) e ^ 2) ≤ 1/4 := by
  have h := bessel R W (level f t)
  unfold level at h ⊢
  rw [var_mark] at h
  generalize avg R W (mark fun x => f x ≤ t) = a at *
  constructor <;> linarith only [h,sq_nonneg a,sq_nonneg (a-1/2)]

lemma Law.layer_jump (h : Law f) (t : ℝ) (W : Finset E) (_he : e ∈ R) :
    0 ≤ -jump R W (level f t) e ∧
    -jump R W (level f t) e ≤ avg R W (strip f t) ∧
    (drop f W e = 0 → jump R W (level f t) e = 0) := by
  have hz (X : Finset E) :
      0 ≤ level f t (insert e X) - level f t X ∧
      level f t (insert e X) - level f t X ≤ strip f t X ∧
      (drop f X e = 0 → level f t (insert e X) = level f t X) := by
    have hr := h.range X e
    unfold drop at hr ⊢
    unfold level strip mark
    split_ifs <;> simp_all <;> linarith
  rw [jump_value]
  have hs : -avg R W (fun x => level f t x - level f t (insert e x)) =
      avg R W (fun x => level f t (insert e x) - level f t x) := by
    simp only [avg,← neg_div,← sum_neg_distrib,neg_sub]
  rw [hs]
  refine ⟨lower fun _ _ => (hz _).1,mono fun _ _ => (hz _).2.1,?_⟩
  intro hd
  have hh (x : Finset E) : level f t (insert e (W ∪ x)) = level f t (W ∪ x) :=
    (hz _).2.2 (le_antisymm ((h.diminish subset_union_left _).trans hd.le) (h.range _ _).1)
  simp only [avg,hh,sub_self,sum_const_zero,zero_div]

lemma Law.layer_bound (h : Law f) (hd : ∀ X e, drop f X e = 0 ∨ drop f X e = 1)
    (t : ℝ) (R W : Finset E) :
    0 ≤ -total R W (level f t) ∧
    -total R W (level f t) ≤ (∑ e ∈ R, drop f W e)*avg R W (strip f t) ∧
    total R W (level f t) ^ 2 ≤ (∑ e ∈ R, drop f W e)*avg R W (level f t) := by
  have hh (e) (he : e ∈ R) : -jump R W (level f t) e ≤
      drop f W e * avg R W (strip f t) := by
    obtain ⟨_,ha,hb⟩ := h.layer_jump t W he
    rcases hd W e with hz|hz
    · rw [hb hz,hz]; simp
    simpa only [hz,one_mul] using ha
  have hb := sum_le_sum hh
  rw [sum_neg_distrib,← sum_mul] at hb
  have hn : 0 ≤ -total R W (level f t) := by
    rw [total,← sum_neg_distrib]
    exact sum_nonneg (fun _ he => (h.layer_jump t W he).1)
  refine ⟨hn,hb,?_⟩
  have hv (u : ℝ) : 2*u*total R W (level f t) ≤
      u^2*(∑ e ∈ R, drop f W e)+avg R W (level f t) := by
    have aux (e) (he : e ∈ R) : 2*u*jump R W (level f t) e ≤
        u^2*drop f W e+jump R W (level f t) e^2 := by
      rcases hd W e with hz|hz
      · simp [hz,(h.layer_jump t W he).2.2 hz]
      rw [hz]
      linarith only [sq_nonneg (u-jump R W (level f t) e)]
    have hu := sum_le_sum aux
    rw [← mul_sum,sum_add_distrib,← mul_sum] at hu
    exact hu.trans (add_le_add le_rfl (level_bessel R W f t).1)
  have hl := sum_nonneg (s := R) (fun e _ => (h.range W e).1)
  rcases hl.eq_or_lt with hz|hp
  · rw [← hz] at hb ⊢
    change -total R W (level f t) ≤ _ at hb
    rw [show total R W (level f t) = 0 by linarith only [hn,hb]]
    simp
  have hu := hv (total R W (level f t) / (∑ e ∈ R, drop f W e))
  field_simp at hu
  linarith only [hu]

#print axioms bessel
#print axioms Law.layer_bound
end FairCube
