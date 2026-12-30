import Regret
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
noncomputable section

lemma avg_prior (p r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    p*mean (win (prior p r))+(1-p)*mean (fail (prior p r)) = p := by
  have e := average _ (prior_ok hp hp1 hr)
  unfold E at e
  rwa [prior_mean p hr] at e

/-- An upper arm with the larger success parameter and the smaller failure
parameter bounds the effect of either change after a common first draw. -/
lemma fresh_bound (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    let U := (p*t,(1-p)*s)
    valid U ∧ improves (prior p s) U ∧ improves (prior p t) U ∧
    p*mean (win U)+(1-p)*mean (fail U) - p ≤ p*(t-s) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  have e := mul_lt_mul_of_pos_left hst hp
  have f := mul_lt_mul_of_pos_left hst hu
  refine ⟨⟨mul_pos hp ht,mul_pos hu hs⟩,⟨e.le,le_rfl,Or.inl e⟩,
    ⟨le_rfl,f.le,Or.inr f⟩,?_⟩
  have h0 : 0 < p*t+(1-p)*s+1 := by positivity
  rw [mean,mean,win_mass,fail_mass]
  simp only [mass,win,fail]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,sub_le_iff_le_add,div_le_iff₀ h0]
  have w := mul_nonneg (show 0 ≤ p*(t-s) by exact mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    (show 0 ≤ p*t+(1-p)*s by positivity)
  linarith only [w,mul_nonneg hp.le (show 0 ≤ p*(t-s) from
    mul_nonneg hp.le (sub_nonneg.mpr hst.le))]

lemma fresh_V (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    V n (prior p s) B - V n (prior p t) B ≤ (n:ℝ)*(p*(t-s)) := by
  have ht := hs.trans hst
  have hn := sub_pos.mpr hp1
  have hu : 0 ≤ p*(t-s) := mul_nonneg hp.le (sub_nonneg.mpr hst.le)
  obtain ⟨hv,x,y,h⟩ := fresh_bound p s t hp hp1 hs hst
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n generalizing B with
  | zero => simp [V,OMA.S_finance_berry_two_armed_bandit.value]
  | succ n ih =>
    have dif : first n (prior p s) B - first n (prior p t) B ≤ n*(p*(t-s)) := by
      have f := ordered n a.win_ok hb hv.win_ok x.up
      have g := ordered n a.fail_ok hb hv.fail_ok x.down
      have u := V_lip n b.win_ok hb hv.win_ok y.up
      have v := V_lip n b.fail_ok hb hv.fail_ok y.down
      unfold first E
      rw [prior_mean p hs,prior_mean p ht]
      linarith only [mul_le_mul_of_nonneg_left u hp.le,mul_le_mul_of_nonneg_left v hn.le,
        mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left g hn.le,
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
        congrArg (fun z => (n:ℝ)*z) (avg_prior p t hp hp1 ht)]
    have other : second n (prior p s) B - second n (prior p t) B ≤ n*(p*(t-s)) := by
      unfold second E
      linarith only [mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le,
        mul_le_mul_of_nonneg_left (ih hb.fail_ok) (sub_nonneg.mpr hb.mean_lt.le)]
    rw [bellman n a hb,bellman n b hb,sub_le_iff_le_add,Nat.cast_succ]
    exact max_le (by linarith only [dif,hu,le_max_left (first n (prior p t) B) (second n (prior p t) B)])
      (by linarith only [other,hu,le_max_right (first n (prior p t) B) (second n (prior p t) B)])

lemma fresh_commit (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    commit n (prior p t) B - commit n (prior p s) B ≤ (n:ℝ)*(p*(t-s)) := by
  have ht := hs.trans hst
  have hn := sub_pos.mpr hp1
  have hu : 0 ≤ p*(t-s) := mul_nonneg hp.le (sub_nonneg.mpr hst.le)
  obtain ⟨hv,x,y,h⟩ := fresh_bound p s t hp hp1 hs hst
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  cases n with
  | zero => simp [commit]
  | succ n =>
    have f := active_order n b.win_ok hb hv.win_ok y.up
    have g := ordered n b.fail_ok hb hv.fail_ok y.down
    have u := commit_lip n a.win_ok hb hv.win_ok x.up
    have v := V_lip n a.fail_ok hb hv.fail_ok x.down
    rw [commit,commit,prior_mean p hs,prior_mean p ht,Nat.cast_succ]
    linarith only [hu,mul_le_mul_of_nonneg_left u hp.le,mul_le_mul_of_nonneg_left v hn.le,
      mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left g hn.le,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
      congrArg (fun z => (n:ℝ)*z) (avg_prior p s hp hp1 hs)]

lemma reserve_fresh (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    reserve n B (prior p s) - reserve n B (prior p t) ≤ 2*n*(p*(t-s)) := by
  rw [regret n (prior_ok hp hp1 hs) hb,regret n (prior_ok hp hp1 (hs.trans hst)) hb]
  linarith only [fresh_V n p s t hp hp1 hs hst hb,fresh_commit n p s t hp hp1 hs hst hb]

end
end BerryRuns
#print axioms BerryRuns.reserve_fresh
