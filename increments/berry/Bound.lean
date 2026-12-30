import Reversal
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The index counts pulls after the first. A minus superscript in the note
-- increments b alone. All masses are real.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange monotone_gap swap_gap avg_le)

lemma one_loss {p q t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    q * max ((q*t+1)/(t+1)-p) 0 + (1-q) * max (q*t/(t+1)-p) 0 ≤
      max (q-p) 0 + p*(1-p)/(t+1) := by
  have e : q*((q*t+1)/(t+1)-p) + (1-q)*(q*t/(t+1)-p) = q-p := by
    field_simp
    ring
  have shift : q*t/(t+1) ≤ (q*t+1)/(t+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have pos : 0 ≤ p*(1-p)/(t+1) := by have := sub_pos.mpr hp1; positivity
  rcases le_or_gt p (q*t/(t+1)) with high | low
  · rw [max_eq_left (sub_nonneg.mpr (high.trans shift)),max_eq_left (sub_nonneg.mpr high),e]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right pos)
  rw [max_eq_right (sub_nonpos.mpr low.le),mul_zero,add_zero]
  rcases le_or_gt ((q*t+1)/(t+1)) p with sm | lg
  · rw [max_eq_right (sub_nonpos.mpr sm),mul_zero]
    exact add_nonneg (le_max_right _ _) pos
  rw [max_eq_left (sub_nonneg.mpr lg.le)]
  rcases le_total q p with u | u
  · rw [max_eq_right (sub_nonpos.mpr u),zero_add, mul_div_assoc]
    exact mul_le_mul u (by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have he := div_mul_cancel₀ (1-p) (show t+1 ≠ 0 by positivity)
      nlinarith only [he,mul_le_mul_of_nonneg_right u ht.le]
      ) (sub_nonneg.mpr lg.le) hp.le
  · rw [max_eq_left (sub_nonneg.mpr u)]
    have hr : (1-q)*(p-q*t/(t+1)) ≤ (1-p)*(p/(t+1)) :=
      mul_le_mul (by linarith) (by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        nlinarith) (by linarith) (by linarith)
    rw [← mul_div_assoc,mul_comm (1-p)] at hr
    linarith only [e,hr]

lemma first_mart (p s : ℝ) (hs : 0 < s) (q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    max (p-q) 0 ≤ p * max ((p*s+1)/(s+1)-q) 0 + (1-p) * max (p*s/(s+1)-q) 0 := by
  have he : p*((p*s+1)/(s+1)-q) + (1-p)*(p*s/(s+1)-q) = p-q := by
    field_simp
    ring
  have hf := sub_nonneg.mpr hp1
  apply max_le
  · exact he.ge.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hf))
  exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hf (le_max_right _ _))

lemma one_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d) : gap 0 a (b+1) c d ≤ gap 1 a b c d := by
  let p := a/(a+b)
  let q := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ep : p*(a+b)=a := div_mul_cancel₀ _ (by positivity)
  have eq : q*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have f := first_mart p (a+b) (by positivity) q hp.le hp1.le
  have g := one_loss (q := q) hp hp1 (add_pos hc hd)
  rw [ep] at f
  rw [eq] at g
  have hg := sub_le_sub f g
  have hv : max (p-q) 0 - max (q-p) 0 = p-q := by
    rcases le_total p q with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]; ring
    rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]; ring
  have hm : a/(a+b+1) = p-p/(a+b+1) := by unfold p; field_simp; ring
  have small : p*(1-p)/(c+d+1) ≤ p/(a+b+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [ep,h,hp]
  unfold gap
  rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
  simp only [pullFirst,pullSecond,value,mul_one,mul_zero,add_zero]
  rw [show a+1+b=a+b+1 by ring,show a+(b+1)=a+b+1 by ring,
    show c+1+d=c+d+1 by ring,show c+(d+1)=c+d+1 by ring]
  exact le_trans (by linarith only [hv,hm,small] : a/(a+b+1)-q ≤
    max (p-q) 0 - (max (q-p) 0 + p*(1-p)/(c+d+1))) hg

end BerryShift
#print axioms BerryShift.one_bound
