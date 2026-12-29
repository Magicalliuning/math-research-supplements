import Completions

/-! Worst ordered completion for a witness having three or more negative
roots. The flag includes every negative eigendirection beyond the first
two, with no assumption on their number. -/
noncomputable section
namespace Qutrit.TailSix
open U117 U126

def flagged (a b d : ℝ) (w : Spec) : Spec :=
  fun i => if i = 0 then 1+a else if i = 1 then 1+b else if w i < 0 then 1+d else 1

theorem flag_price (a b d : ℝ) (w : Spec) :
    price (flagged a b d w) w = total w + a*w 0 + b*w 1 - d*loss w := by
  rw [show total w + a*w 0 + b*w 1 - d*loss w =
      total w + (a*w 0 + b*w 1 - d*loss w) by ring,← total_charge,total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i; simp [flagged,charge,tail]; ring
  by_cases hj : i = 1
  · subst i; simp [flagged,charge,tail]; ring
  simp only [flagged,charge,tail,hi,hj,or_self,if_false,negPart]
  rcases lt_or_ge (w i) 0 with h|h
  · rw [if_pos h,max_eq_right (neg_nonneg.mpr h.le)]; ring
  · rw [if_neg h.not_gt,max_eq_left (neg_nonpos.mpr h)]; ring

theorem flag_order {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    {w : Spec} (ho : Monotone w) : Antitone (flagged a b d w) := by
  intro i j hij
  have hw := ho hij
  unfold flagged
  split_ifs <;> first | linarith | omega

theorem flag_fixed {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    {w : Spec} (ho : Monotone w) (hw : total w = 1) (h2 : w 2 < 0) :
    FixedFour a b d (flagged a b d w) := by
  have h8 : 0 ≤ w 8 := by
    have hh : total w ≤ ∑ _i : Fin 9, w 8 :=
      Finset.sum_le_sum fun i _ => ho (Fin.le_last i)
    simp [hw] at hh
    linarith
  exact ⟨flag_order ha hb hd ho,by simp [flagged],by simp [flagged],
    by simp [flagged,h2],by simp [flagged,not_lt.mpr h8]⟩

theorem flag_minimum {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    {w : Spec} (ho : Monotone w) (hw : total w = 1) (h2 : w 2 < 0) :
    FixedFour a b d (flagged a b d w) ∧
    ∀ x, FixedFour a b d x → price (flagged a b d w) w ≤ price x w := by
  refine ⟨flag_fixed ha hb hd ho hw h2,fun x hx => ?_⟩
  rw [flag_price]
  exact lower_price hx w

theorem average_limit {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    (hf : Feasible (triple a b d)) :
    a+((b+d)/2)^2 ≤ 2 ∧ (b+d)/2 ≤ 1 := by
  have hs : a+((b+d)/2)^2 ≤ 2 := by linarith only [polar_test hf 1 1 ((b+d)/2)]
  exact ⟨hs,by nlinarith⟩

theorem large_tail {a b d : ℝ} (ha : b ≤ a) (hb : d ≤ b) (hd : 0 ≤ d)
    (hf : Feasible (triple a b d)) {V : Frame} {w : Spec} (hv : Unitary V)
    (ho : Monotone w) (hw : total w = 1) (hbl : Block V w)
    (h2 : w 2 < 0) (hl : -w 1 ≤ loss w) :
    a*(-w 0) + b*(-w 1) + d*loss w ≤ 1 := by
  have h1 := (ho (show (1 : Fin 9) ≤ 2 by decide)).trans_lt h2
  have h0 := (ho (show (0 : Fin 9) ≤ 1 by decide)).trans_lt h1
  have hsum : tailLoss w = -w 1 + loss w := by
    rw [loss,negPart,max_eq_right (neg_nonneg.mpr h1.le)]; ring
  obtain ⟨hs,ht⟩ := average_limit ha hb hd hf
  have he := all_negative hv hw hbl (show 0 ≤ (b+d)/2 by linarith) ht
  rw [hsum] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_right hs (neg_nonneg.mpr h0.le)]

#print axioms flag_minimum
#print axioms large_tail
end Qutrit.TailSix
