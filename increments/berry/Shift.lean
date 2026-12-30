import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

-- Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- The matched comparison below adapts the identical observations argument of
-- https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/main/indifference-test-for-berrys-bandit-conjecture/crossing
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap avg_le equal_actions)

lemma matched (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hd : 0 < d) (hs : a+b ≤ u+v)
    (h : u * (a+b+n) ≤ a * (u+v+n)) :
    pullFirst n u v c d - pullSecond n u v c d ≤
      pullFirst n a b c d - pullSecond n a b c d := by
  induction n generalizing a b u v c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one]
    refine sub_le_sub ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hmean : u/(u+v) ≤ a/(a+b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_total a u with h' | h'
      · nlinarith only [h,mul_le_mul_of_nonneg_right h' (show 0 ≤ (n:ℝ)+1 by positivity)]
      · exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans
          (mul_le_mul_of_nonneg_left hs ha.le)
    have hdil : u*(a+b+(n:ℝ)) ≤ a*(u+v+(n:ℝ)) := by
      rcases le_total a u with h' | h'
      · linarith
      exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) ha.le)
    rw [exchange n _ _ _ _ (by positivity) (by positivity),
        exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
          show v/(u+v) = 1-u/(u+v) by field_simp; ring]
      apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hmean
      · exact max_le_max_right _ (ih _ _ _ _ _ _ (by positivity) hb (by positivity) hv hc hd
          (by linarith) (by linarith))
      · exact max_le_max_right _ (ih _ _ _ _ _ _ ha (by positivity) hu (by positivity) hc hd
          (by linarith) (by linarith))
      · apply max_le_max_right
        exact monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v (c+1) d ha hb hu hv (by positivity) hd hs hdil))) (by positivity))
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v c (d+1) ha hb hu hv hc (by positivity) hs hdil))) (by positivity))

lemma mass (p s : ℝ) : p*s+(1-p)*s = s := by ring

lemma success_shift (n : ℕ) (p s t c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) (hd : 0 < d)
    (h : ((n : ℝ)+1)*p ≤ 1) :
    pullFirst n (p*t+1) ((1-p)*t) c d - pullSecond n (p*t+1) ((1-p)*t) c d ≤
      pullFirst n (p*s+1) ((1-p)*s) c d - pullSecond n (p*s+1) ((1-p)*s) c d := by
  have ht := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  apply matched n _ _ _ _ c d (by positivity) (by positivity) (by positivity) (by positivity) hc hd
  · linarith [mass p s, mass p t]
  · linarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

lemma compare_with_gain (k : ℕ) (p s t c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) (hd : 0 < d)
    (h : ((k : ℝ)+1)*p ≤ 1)
    (hsucc : max (-(pullFirst k (p*s) ((1-p)*s) (c+1) d -
      pullSecond k (p*s) ((1-p)*s) (c+1) d)) 0 ≤
      max (-(pullFirst k (p*t) ((1-p)*t) (c+1) d -
      pullSecond k (p*t) ((1-p)*t) (c+1) d)) 0)
    (hfail : max (-(pullFirst k (p*s) ((1-p)*s) c (d+1) -
      pullSecond k (p*s) ((1-p)*s) c (d+1))) 0 ≤
      max (-(pullFirst k (p*t) ((1-p)*t) c (d+1) -
      pullSecond k (p*t) ((1-p)*t) c (d+1))) 0)
    (hf : pullFirst k (p*t) ((1-p)*t+1) c d ≤ pullSecond k (p*t) ((1-p)*t+1) c d) :
    pullFirst (k+1) (p*t) ((1-p)*t) c d - pullSecond (k+1) (p*t) ((1-p)*t) c d +
      (1-p) * max (pullFirst k (p*s) ((1-p)*s+1) c d -
        pullSecond k (p*s) ((1-p)*s+1) c d) 0 ≤
    pullFirst (k+1) (p*s) ((1-p)*s) c d - pullSecond (k+1) (p*s) ((1-p)*s) c d := by
  have ht := hs.trans_le hst
  rw [exchange k _ _ _ _ (by rw [mass]; exact ht) (by positivity),
      exchange k (p*s) ((1-p)*s) c d (by rw [mass]; exact hs) (by positivity)]
  dsimp only
  rw [mass p t, mass p s, mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ hs.ne',
    max_eq_right (sub_nonpos.mpr hf), mul_zero, add_zero]
  rw [mul_div_cancel_right₀ _ hs.ne']
  have x := mul_le_mul_of_nonneg_left (max_le_max_right 0
    (success_shift k p s t c d hp hp1 hs hst hc hd h)) hp.le
  have y := add_le_add (mul_le_mul_of_nonneg_left hsucc (show 0 ≤ c/(c+d) by positivity))
      (mul_le_mul_of_nonneg_left hfail (show 0 ≤ d/(c+d) by positivity))
  linarith only [x,y]

lemma compare_negative (k : ℕ) (p s t c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) (hd : 0 < d)
    (h : ((k : ℝ)+1)*p ≤ 1)
    (hsucc : max (-(pullFirst k (p*s) ((1-p)*s) (c+1) d -
      pullSecond k (p*s) ((1-p)*s) (c+1) d)) 0 ≤
      max (-(pullFirst k (p*t) ((1-p)*t) (c+1) d -
      pullSecond k (p*t) ((1-p)*t) (c+1) d)) 0)
    (hfail : max (-(pullFirst k (p*s) ((1-p)*s) c (d+1) -
      pullSecond k (p*s) ((1-p)*s) c (d+1))) 0 ≤
      max (-(pullFirst k (p*t) ((1-p)*t) c (d+1) -
      pullSecond k (p*t) ((1-p)*t) c (d+1))) 0)
    (hf : pullFirst k (p*t) ((1-p)*t+1) c d ≤ pullSecond k (p*t) ((1-p)*t+1) c d) :
    pullFirst (k+1) (p*t) ((1-p)*t) c d - pullSecond (k+1) (p*t) ((1-p)*t) c d ≤
    pullFirst (k+1) (p*s) ((1-p)*s) c d - pullSecond (k+1) (p*s) ((1-p)*s) c d := by
  have hp' := sub_pos.mpr hp1
  exact (le_add_of_nonneg_right (by positivity)).trans
    (compare_with_gain k p s t c d hp hp1 hs hst hc hd h hsucc hfail hf)

end BerryShift
#print axioms BerryShift.compare_negative
