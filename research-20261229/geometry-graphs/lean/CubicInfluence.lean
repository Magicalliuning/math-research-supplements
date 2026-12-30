import CubeDrop

/-! Average the two kinds of restriction over every free bit. If the
total initial drop is large, concavity pays for the bit that is lost. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {f : Finset E → ℝ}

lemma Law.total_drop (h : Law f) (R W : Finset E) :
    (∑ e ∈ R, drop f W e) ≤ (R.card:ℝ) := by
  have hh := sum_le_sum (s := R) (fun e _ => (h.range W e).2)
  simpa using hh

lemma step_total (h : Law f) (hd : 6*f W ≤ (∑ e ∈ R, drop f W e))
    (ih : ∀ e ∈ R, ∀ X : Finset E,
      (total (R.erase e) X f)^3 ≤ coeff*f X*(avg (R.erase e) X f)^2) :
    (total R W f)^3 ≤ coeff*f W*(avg R W f)^2 := by
  have hu := h.unit W
  have hm : 1 < (R.card:ℝ) := by linarith only [hu,hd,h.total_drop R W]
  apply power_three hm (by linarith only [hu]) (by linarith only [h.mean R W]) (h.total_nn R W)
  intro t ht
  have aux (e) (he : e ∈ R) (X : Finset E) :=
    tangent_cubic (by linarith only [h.mean (R.erase e) X] : 0 < avg (R.erase e) X f)
      (h.total_nn _ _) (ih e he X) ht
  have each (e) (he : e ∈ R) :
      3*(total (R.erase e) W f+total (R.erase e) (insert e W) f)*t^2 ≤
        coeff*(2*f W-drop f W e)+2*(2*avg R W f)*t^3 := by
    have heq := split W f he
    rw [← heq]
    unfold drop
    linarith only [aux e he W,aux e he (insert e W)]
  have hh := sum_le_sum each
  rw [← sum_mul,← mul_sum,all_totals,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hd coeff_pos.le]

theorem Law.cubic (h : Law f) (R W : Finset E) :
    (total R W f)^3 ≤ coeff*f W*(avg R W f)^2 := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    rcases h.cheap R W with hd|hs
    · exact step_total h hd fun e he => ih _ (erase_ssubset he)
    exact small_case h hs

/-- On at least one coordinate the conditional means differ by at
most twice a constant times m^(-2/3) times the current mean. -/
theorem Law.small_bit (h : Law f) (hn : R.Nonempty) (W : Finset E) :
    ∃ e ∈ R, (R.card:ℝ)^2*(jump R W f e)^3 ≤ 2^25*(avg R W f)^3 := by
  obtain ⟨e,he,hmin⟩ := exists_min_image R (jump R W f) hn
  refine ⟨e,he,?_⟩
  have hm : 1 ≤ (R.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hu := h.mean R W
  have hi : (R.card:ℝ)*jump R W f e ≤ total R W f := by
    have hh := sum_le_sum hmin
    rwa [sum_const,nsmul_eq_mul] at hh
  have hl : f W ≤ 2*R.card*avg R W f := by
    nlinarith only [h.start_le R W,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu),hm,hu]
  have ht := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (h.half he W).1) hi 3
  have ha := h.cubic R W
  have hc := mul_le_mul_of_nonneg_right hl (sq_nonneg (avg R W f))
  apply le_of_mul_le_mul_left _ (show 0 < (R.card:ℝ) by linarith)
  unfold coeff at ha
  linarith only [ht,ha,hc]

#print axioms Law.cubic
#print axioms Law.small_bit
end FairCube
