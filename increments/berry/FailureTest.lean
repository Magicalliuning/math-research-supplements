import Transfer
import Reduction

-- The sufficient test below only targets H1 of PR 399828.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap lost_one)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1)

theorem safe_small (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (j : ℕ) (hj : j < 2) : Safe j p := by
  intro r c d hr hc hd _ hq _
  have hf := sub_pos.mpr hp1
  have hq' : p*r/(p*r+(1-p)*r) ≤ c/(c+d) := by rw [mass,mul_div_cancel_right₀ _ hr.ne']; exact hq.le
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have h := monotone_gap 0 (p*r) ((1-p)*r+1) (p*r) ((1-p)*r) c d
      (by positivity) (by positivity) hc hd le_rfl (by linarith)
    exact le_trans h (by simpa [pullFirst,pullSecond,value] using hq')
  exact lost_one _ _ _ _ (by positivity) (by positivity) hc hd hq'

def FailureTest : Prop :=
  ∀ (j : ℕ) (p : ℝ), 2 ≤ j → 0 < p → p < 1 → ((j:ℝ)+2)*p ≤ 1 → Safe j p

theorem low_branch (test : FailureTest) : H1 := by
  intro k a b c d ha hb hc hd he hs _ _ h _
  let p := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have subgoals : ∀ j < k, Safe j p := by
    intro j hj
    rcases lt_or_ge j 2 with sm | lg
    · exact safe_small p hp hp1 j sm
    apply test j p lg hp hp1
    have hu : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hj
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ)+2 ≤ (k:ℝ)+1) hp.le) h
  have lo := low k p hp hp1 h subgoals (a+b) (c+d) (by positivity) hs.le
  have h₁ : p*(a+b) = a := by change c/(c+d)*_ = _; rw [← he,div_mul_cancel₀ _ (by positivity)]
  have h₂ : p*(c+d) = c := div_mul_cancel₀ _ (by positivity)
  unfold fresh gap at lo
  rw [h₁,h₂,show (1-p)*(a+b)=b by linarith,show (1-p)*(c+d)=d by linarith] at lo
  exact sub_nonneg.mp lo

theorem necessary (h : ¬ H1) :
    ∃ (j : ℕ) (p r c d : ℝ), 2 ≤ j ∧ 0 < p ∧ p < 1 ∧ ((j:ℝ)+2)*p ≤ 1 ∧
      0 < r ∧ 0 < c ∧ 0 < d ∧ r+1 < c+d ∧ p < c/(c+d) ∧
      fresh (j+1) p r c d = 0 ∧ 0 < gap j (p*r) ((1-p)*r+1) c d := by
  have hn : ¬ FailureTest := fun f => h (low_branch f)
  unfold FailureTest Safe at hn
  push Not at hn
  obtain ⟨j,p,hj,hp,hp1,hb,r,c,d,hr,hc,hd,hm,hq,e,g⟩ := hn
  exact ⟨j,p,r,c,d,hj,hp,hp1,hb,hr,hc,hd,hm,hq,e,g⟩

end BerryShift
#print axioms BerryShift.same_gain
#print axioms BerryShift.low_branch
#print axioms BerryShift.necessary
