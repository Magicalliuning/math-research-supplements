import Harmonic
import Reduction

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange swap_gap monotone_gap)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (compl_prob chord chord_step extend_back H1 H2)

theorem gain (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (prev : pullSecond k a b c d ≤ pullFirst k a b c d) :
    c/(c+d) * (r*(d/(c+1+d)) - (b/(a+1+b) + k*oracle c d (a+1) b)) ≤
      pullFirst (k+1) a b c d - pullSecond (k+1) a b c d := by
  have hprev := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap k c d a b] at hprev
  have hstop : pullFirst k c (d+1) a b - pullSecond k c (d+1) a b ≤ 0 := by linarith
  have hlo := loss k (a+1) b c d (by positivity) hb hc hd
  have hup := chord k (c+1) d a b r (by positivity) hd ha hb hr hr1
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have hue := chord_step (a := c+1) (b := d) (x := b/(a+b)) (k := (k : ℝ))
    (by positivity) hd (by positivity) hr
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have eb : b/(a+b) = d/(c+d) := by
    rw [← compl_prob _ _ ha hb, ← compl_prob _ _ hc hd, he]
  rw [symmetric_exchange k a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_right hstop, mul_zero, add_zero, he]
  have hp : 0 ≤ c/(c+d) := by positivity
  have hf : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
  refine le_trans (le_of_eq ?_) (sub_le_sub
    ((mul_le_mul_of_nonneg_left (hlo.trans (le_max_left _ 0)) hp).trans
      (le_add_of_nonneg_right (by positivity)))
    (mul_le_mul_of_nonneg_left (max_le hup hue) hp))
  unfold mu
  rw [eb,← compl_prob (a+1) b (by positivity) hb,← compl_prob c d hc hd]
  ring

theorem improved (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (hs : b/(a+1+b) + k*oracle c d (a+1) b ≤ r*(d/(c+1+d))) :
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  induction k with
  | zero =>
    have prev : pullSecond 0 a b c d ≤ pullFirst 0 a b c d := by
      simpa only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one] using he.ge
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (gain 0 a b c d r ha hb hc hd he hr hr1 h prev))
  | succ k ih =>
    have h' := h
    rw [Nat.cast_succ] at h'
    have z := extend_back (a := c+1) (b := d) (k := (k : ℝ)) (x := b/(a+b))
      (by positivity) hd (by positivity) (by positivity)
      (by rwa [show c+1+d = c+d+1 by ring])
    rw [show c+1+d = c+d+1 by ring] at z
    have hprev := ih z (by
      rw [Nat.cast_succ] at hs
      refine le_trans ?_ hs
      linarith only [oracle_pos c d (a+1) b hc hd (by positivity) hb])
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (gain _ a b c d r ha hb hc hd he hr hr1 h hprev))

/-- Both witnesses lie in the residual parameter regimes of the submitted split.
The assertions include the threshold conditions and the actual action comparison. -/
theorem inside1 :
    let k : ℕ := 99
    let a : ℝ := 1/150
    let b : ℝ := 99/150
    let c : ℝ := 3/100
    let d : ℝ := 297/100
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a/(a+b) = c/(c+d) ∧ a+b < c+d ∧ c+d+4 < a+b+((k : ℝ)+1) ∧
    (c+d)/(c+d+((k : ℝ)+1)) < ((k : ℝ)+1)*(a+b)/(a+b+1) ∧
    ((k : ℝ)+1)*(c/(c+d)) ≤ 1 ∧
    (c+d)/(c+d+1) < (1+k*(c/(c+d)))*((a+b)/(a+b+1)) ∧
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,improved 99 _ _ _ _ (1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [oracle,mix,mu]

theorem inside2 :
    let k : ℕ := 99
    let a : ℝ := 1/150
    let b : ℝ := 4/150
    let c : ℝ := 3/5
    let d : ℝ := 12/5
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a/(a+b) = c/(c+d) ∧ a+b < c+d ∧ c+d+4 < a+b+((k : ℝ)+1) ∧
    (c+d)/(c+d+((k : ℝ)+1)) < ((k : ℝ)+1)*(a+b)/(a+b+1) ∧
    1 < ((k : ℝ)+1)*(c/(c+d)) ∧
    (b/(a+b)*(c+d+1+k)/(d+k))*((c+d)/(c+d+1)) <
      (1+k*(c/(c+d)))*((a+b)/(a+b+1)) ∧
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,improved 99 _ _ _ _ (4/5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [oracle,mix,mu]

end BerryShift
#print axioms BerryShift.gain
#print axioms BerryShift.improved
#print axioms BerryShift.inside1
#print axioms BerryShift.inside2
