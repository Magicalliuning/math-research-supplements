import Cone

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (region)
noncomputable section

lemma radial {s r : ℝ} (hs : 0 < s) (hr : 1/6 + 4*s/3 ≤ r) :
    2*s*(1+r) ≤ (3+2*s)*r^2 := by
  let L := 1/6 + 4*s/3
  have h : 0 ≤ r-L := sub_nonneg.mpr hr
  have l : 0 < L := by unfold L; positivity
  have u := mul_nonneg h (show 0 ≤ 3*(r+L)-2*s by unfold L; linarith)
  have v := mul_nonneg h (show 0 ≤ r+L by linarith)
  unfold L at u v
  have w : 1/36+4*s/9 ≤ r^2 := by linarith only [v,sq_nonneg s]
  linarith only [u,mul_le_mul_of_nonneg_left w hs.le,sq_nonneg (128*s-17)]

lemma radial_floor {s t k r : ℝ} (hs : 0 < s) (hst : s < t)
    (eq : r*(t+1)=t-s) (lim : 2*(k+1)*s ≤ 1)
    (outside : 4 < (5*t+7)*k*s) :
    1/6 + 4*s/3 ≤ r := by
  have ht := hs.trans hst
  have hu : 0 < 1-r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ t+1 by positivity)
    linarith only [eq,hs]
  have u := mul_lt_mul_of_pos_left outside hu
  have a : (1-r)*(5*t+7) = 7+5*s-2*r := by linarith only [eq]
  have b : 4*(1-r) < (7+5*s-2*r)*(1/2-s) := by
    rw [← a]
    linarith only [u,mul_le_mul_of_nonneg_left
      (show k*s ≤ 1/2-s by linarith) (show 0 ≤ (1-r)*(5*t+7) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 3+2*s by positivity)
  linarith only [b,hs,sq_nonneg s]

lemma divide_cases {s t k p : ℝ} (hs : 0 < s) (hst : s < t)
    (hp : 0 < p) (lim : 2*(k+1)*s ≤ 1) :
    (k+1)*s*p ≤ (1-p)*((t-s)/(t+1)) ∨ budget k p s t := by
  have ht := hs.trans hst
  let r := (t-s)/(t+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have eq : r*(t+1) = t-s := div_mul_cancel₀ _ (by positivity)
  rcases le_total ((k+1)*s*p) ((1-p)*r) with le|rev
  · exact Or.inl le
  right
  rcases le_or_gt ((5*t+7)*k*s) 4 with c|outside
  · exact Or.inl c
  right
  have e := radial hs (radial_floor hs hst eq lim outside)
  have inner : s*(1+r)/2 ≤ r^2*(1-k*s/2) := by
    linarith only [e,mul_le_mul_of_nonneg_left lim (sq_nonneg r)]
  have l : (1-p)*r ≤ p/2 := by
    linarith only [rev,mul_le_mul_of_nonneg_right lim hp.le]
  have m : r*(s*(p*t+1)) ≤ (t+1)*p*(s*(1+r)/2) := by
    linarith only [mul_le_mul_of_nonneg_left l hs.le,congrArg (fun a => p*s*a) eq,
      mul_nonneg hp.le (sq_nonneg s)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [m,mul_le_mul_of_nonneg_left inner (show 0 ≤ (t+1)*p by positivity),
    congrArg (fun a => r*a*(p*(1-k*s/2))) eq]

lemma small_separation (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (ht : 0 < t)
    (sep : ((k:ℝ)+1)*s*p ≤ (1-p)*((t-s)/(t+1))) :
    0 ≤ gap (k+1) (prior p s) (prior p t) := by
  have hu := sub_pos.mpr hp1
  have pair (r : ℝ) : p*r+(1-p)*r=r := by ring
  have hm : p*s/(p*s+(1-p)*s) = p*t/(p*t+(1-p)*t) := by
    rw [pair,pair,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne']
  have hd : p*t/(p*t+(1-p)*t) = p := by
    rw [pair,mul_div_cancel_right₀ _ ht.ne']
  apply sub_nonneg.mpr
  apply region k (p*s) ((1-p)*s) (p*t) ((1-p)*t) (1-p) (by positivity) (by positivity)
    (by positivity) (by positivity) hm hu.le (by linarith)
  · rw [pair,pair,mul_div_cancel_right₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left (by nlinarith) hu.le
  rw [hd,pair,pair]
  field_simp at sep ⊢
  linarith only [sep]

theorem half_gap (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (lim : 2*((k:ℝ)+1)*s ≤ 1) : 0 ≤ gap (k+1) (prior p s) (prior p t) := by
  rcases divide_cases hs hst hp lim with h|h
  · exact small_separation k p s t hp hp1 hs (hs.trans hst) h
  exact budget_gap k p s t hp hp1 hs hst h

theorem half_mass (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (size : 2*(n:ℝ)*(a+b) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := (a,b)
  let Y : Arm := (c,d)
  have x : valid X := ⟨ha,hb⟩
  have y : valid Y := ⟨hc,hd⟩
  have prior_le : 0 ≤ gap n (prior (mean Y) (mass X)) Y := by
    rcases hm.eq_or_lt with e|e
    · change 0 ≤ gap n (prior (mean Y) (a+b)) Y
      rw [e,show c+d=mass Y from rfl,prior_self y,gap_self]
    cases n with
    | zero => rw [gap_zero,prior_mean _ x.mass_pos,sub_self]
    | succ k =>
      rw [Nat.cast_succ] at size
      have u := half_gap k (mean Y) (mass X) (mass Y) y.mean_pos y.mean_lt x.mass_pos e size
      rwa [prior_self y] at u
  have g := weak_at_mass n (prior_ok y.mean_pos y.mean_lt x.mass_pos) y x
    (prior_mass ..) (by rw [prior_mean _ x.mass_pos]; exact he)
  exact sub_nonneg.mp (prior_le.trans g)

end
end BerryRuns
#print axioms BerryRuns.divide_cases
#print axioms BerryRuns.half_mass
