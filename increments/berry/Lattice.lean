import External
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- histories_fixed adapts the final quantified premise of BerryCrossing.histories.
-- Source: https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean
-- Credit for that proof: @TommyMaHaoKun, GPT 6.3 Astra
-- SPDX-License-Identifier: Apache-2.0
namespace BerryLattice
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit

lemma histories_fixed {n : ℕ} {p s t : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (safe : ∀ h i j d e : ℕ, h+i+j ≤ n → h < n → d ≤ i → e ≤ j →
      (i:ℝ)*(1-p) < d → (e:ℝ) ≤ j*(1-p) → gap h (post p t i d) (post p s j e) ≤ 0)
    (h i j d e : ℕ) (ht : h+i+j ≤ n) (hd : d ≤ i) (he : e ≤ j)
    (hd' : (d:ℝ) ≤ i*(1-p)) (he' : (e:ℝ) ≤ j*(1-p)) :
    gap h (post p t i d) (post p s j e) ≤ gap h (post p s i d) (post p t j e) := by
  induction h generalizing i j d e with
  | zero =>
    rw [gap_zero, gap_zero]
    exact sub_le_sub (post_shift hs hst hd') (post_shift hs hst he')
  | succ h ih =>
    have leg : ∀ a b c f : ℕ, h+1+a+b ≤ n → c ≤ a → f ≤ b →
        (c:ℝ) ≤ a*(1-p) → (f:ℝ) ≤ b*(1-p) →
        bonus h (post p t a c) (post p s b f) ≤ bonus h (post p s a c) (post p t b f) := by
      intro a b c f hab hc hf hc' hf'
      apply bonus_le (post_ok hp hp' (hs.trans_le hst) hc)
        (post_ok hp hp' hs hc) (post_ok hp hp' (hs.trans_le hst) hf) (post_shift hs hst hc')
      · rw [post_win, post_win]
        apply max_le_max_right
        apply ih _ _ _ _ (by omega) (by omega) hf _ hf'
        push_cast
        linarith
      · rw [post_fail, post_fail]
        by_cases hz : ((c+1:ℕ):ℝ) ≤ ((a+1:ℕ):ℝ)*(1-p)
        · exact max_le_max_right _ (ih _ _ _ _ (by omega) (by omega) hf hz hf')
        · have hz' := safe h (a+1) b (c+1) f (by omega) (by omega) (by omega) hf
            (lt_of_not_ge hz) hf'
          exact max_le (hz'.trans (le_max_right _ _)) (le_max_right _ _)
    rw [step h (post_ok hp hp' (hs.trans_le hst) hd) (post_ok hp hp' hs he),
      step h (post_ok hp hp' hs hd) (post_ok hp hp' (hs.trans_le hst) he)]
    exact sub_le_sub (leg i j d e ht hd he hd' he') (leg j i e d (by omega) he hd he' hd')

end BerryLattice
#print axioms BerryLattice.histories_fixed
#print axioms BerryCrossing.high_mean
