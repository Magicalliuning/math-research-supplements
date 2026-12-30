import Recovery

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRecovery
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma rate_after (p s : ℝ) :
    mean (fail (prior p s)) = p*s/(s+1) := by
  rw [mean,fail_mass,prior_mass]
  rfl

lemma rate_retry (p s : ℝ) :
    mean (win (fail (prior p s))) = (p*s+1)/(s+2) := by
  rw [mean,win_mass,fail_mass,prior_mass,show s+1+1=s+2 by ring]
  rfl

lemma margin_pos (p s : ℝ) (hp : 0 < p) (h8 : p ≤ 1/8) (hs : 16 ≤ s) :
    let q := p + p/(12*(s+1))
    0 < 2*mean (fail (prior p s))*(mean (win (fail (prior p s)))-q) +
      (mean (fail (prior p s))-q) := by
  dsimp only
  rw [rate_retry,rate_after]
  have hsp : 0 < s := by linarith
  have hu : 0 < s+1 := by linarith
  have hv : 0 < s+2 := by linarith
  have x : p*s/(s+1) ≤ 1 := (div_le_one hu).mpr
    (by linarith only [mul_le_mul_of_nonneg_right h8 hsp.le,hsp])
  have e : 2*(p*s/(s+1))*((p*s+1)/(s+2)-p)+(p*s/(s+1)-p) =
      p/(s+1)*((s-4*p*s-2)/(s+2)) := by
    field_simp
    ring
  have c : (1:ℝ)/3 ≤ (s-4*p*s-2)/(s+2) := by
    rw [le_div_iff₀ hv]
    linarith only [hs,mul_le_mul_of_nonneg_right h8 hsp.le]
  have z : 0 < p/(s+1) := by positivity
  have d : p/(12*(s+1)) = (p/(s+1))/12 := by field_simp
  rw [d]
  linarith only [e,z,mul_le_mul_of_nonneg_left c z.le,
    mul_le_mul_of_nonneg_right x z.le]

/-- A failure leaves the less concentrated arm strictly optimal in this range. -/
theorem retry (n : ℕ) (p s t : ℝ) (hn : 3 ≤ n) (hp : 0 < p) (h8 : p ≤ 1/8)
    (hs : 16 ≤ s) (ht : 0 < t) (large : 12*(n:ℝ)*(s+1) ≤ p*t) :
    0 < gap (n-1) (fail (prior p s)) (prior p t) := by
  have hs' : 0 < s := by linarith
  have hsp : 0 < s+1 := by linarith
  have hp1 : p < 1 := by linarith
  have hf := sub_pos.mpr hp1
  let q := p+p/(12*(s+1))
  have hq : q ≤ 1 := by
    have x : p/(12*(s+1)) ≤ p := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hs hp.le,hp]
    unfold q
    linarith
  have hq' : mean (fail (prior p s)) ≤ q := by
    rw [rate_after]
    exact le_trans ((div_le_iff₀ hsp).mpr (show p*s ≤ p*(s+1) by linarith))
      (le_add_of_nonneg_right (by positivity))
  have cap : capped (n-1) (prior p t) q := by
    unfold capped
    rw [prior_mass]
    change p*t + ((n-1:ℕ):ℝ) ≤ _
    have hd : (n:ℝ) ≤ p/(12*(s+1))*t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [large]
    have hx : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 1)
    have hy : 0 ≤ q := by unfold q; positivity
    rw [mul_add]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hy (Nat.cast_nonneg _)))
    unfold q
    linarith only [hd,hx]
  have e : n-1 = (n-3)+2 := by omega
  rw [e] at cap ⊢
  exact recover (n-3) (prior_ok hp hp1 hs').fail_ok (prior_ok hp hp1 ht)
    hq cap hq' (margin_pos p s hp h8 hs)

/-- When the concentrations differ by one, a failure aligns the masses
and strictly lowers the first mean. -/
theorem switch (m : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    gap m (fail (prior p s)) (prior p (s+1)) < 0 := by
  have a := (prior_ok hp hp1 hs).fail_ok
  have b := prior_ok hp hp1 (show 0 < s+1 by positivity)
  have ord : mean (fail (prior p s)) < mean (prior p (s+1)) := by
    rw [rate_after,prior_mean p (by positivity),div_lt_iff₀ (by positivity)]
    linarith
  have g := strict_at_mass m a b b (by rw [fail_mass,prior_mass,prior_mass]) ord
  rwa [gap_self] at g

end
end BerryRecovery
#print axioms BerryRecovery.retry
#print axioms BerryRecovery.switch
