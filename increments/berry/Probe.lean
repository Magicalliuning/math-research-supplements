import Returning
import Moments

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Diagnostic inspired by the equal-data / different-payoff protocol test.
namespace BerryProbe
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma equal_products (a T : ℝ) (ha : 0 < a) (hT : a+1 < T) :
    let r := a*(T+1)/(2*T-a)
    0 < r ∧ a/2 ≤ r ∧ r < a ∧
    scaled r*scaled T = scaled a*scaled (a+1) := by
  have ht : 0 < T := by linarith
  have hd : 0 < 2*T-a := by linarith
  dsimp only
  refine ⟨by positivity, (le_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_, ?_⟩
  · nlinarith
  · nlinarith only [mul_lt_mul_of_pos_left hT ha]
  let r := a*(T+1)/(2*T-a)
  have hr : 0 < r := by unfold r; positivity
  have h : r*(2*T-a) = a*(T+1) := div_mul_cancel₀ _ hd.ne'
  change r/(r+1)*(T/(T+1)) = a/(a+1)*((a+1)/(a+1+1))
  rw [← mul_div_assoc (a/(a+1)) (a+1) (a+1+1),div_mul_cancel₀ a (show a+1 ≠ 0 by positivity)]
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  linarith only [h]

lemma root (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (h : (n:ℝ)*p ≤ 1) (ht : 3*(n:ℝ) ≤ t+24) :
    0 ≤ gap n (prior p s) (prior p t) := by
  have ht' := hs.trans_le hst
  have hf := sub_pos.mpr hp1
  apply sub_nonneg.mpr
  apply BerryShift.linear n (p*s) ((1-p)*s) (p*t) ((1-p)*t) (by positivity)
    (by positivity) (by positivity) (by positivity)
  · rwa [BerryShift.mass,BerryShift.mass]
  · rw [BerryShift.mass,BerryShift.mass,mul_div_cancel_right₀ _ ht'.ne',
      mul_div_cancel_right₀ _ hs.ne']
  · rw [BerryShift.mass,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h ht'.le).trans (by simp)
  rwa [BerryShift.mass]

/-- Same horizon, common prior mean, ordered concentrations and two
identical aggregate moment bounds. After the same first optimal action
and a failure of positive probability the unique optimal actions differ. -/
theorem separation (n : ℕ) (p : ℝ) (hn : 8 ≤ n) (hp : 0 < p) (hl : (n:ℝ)*p ≤ 1) :
    ∃ r T a : ℝ, 0 < r ∧ r < a ∧ a+1 < T ∧ 3*(n:ℝ) ≤ a+1+24 ∧
      3*(n:ℝ) ≤ T+24 ∧ 0 < 1-p ∧
      SameData (prior p r) (prior p T) (prior p a) (prior p (a+1)) ∧
      0 ≤ gap n (prior p r) (prior p T) ∧
      0 ≤ gap n (prior p a) (prior p (a+1)) ∧
      0 < gap (n-1) (fail (prior p r)) (prior p T) ∧
      gap (n-1) (fail (prior p a)) (prior p (a+1)) < 0 := by
  let a : ℝ := 4*n
  let T := 12*(n:ℝ)*(a+1)/p
  let r := a*(T+1)/(2*T-a)
  have n8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have p8 : p ≤ 1/8 := by
    linarith only [hl,mul_le_mul_of_nonneg_right n8 hp.le]
  have hp1 : p < 1 := by linarith
  have ha : 0 < a := by unfold a; positivity
  have ht : a+1 < T := by
    apply (lt_div_iff₀ hp).mpr
    rw [mul_comm (a+1)]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have ht0 : 0 < T := by linarith
  have ha1 : 0 < a+1 := by linarith
  obtain ⟨hr,half,lt,eq⟩ := equal_products a T ha ht
  have r0 : 0 < r := hr
  have r16 : 16 ≤ r := by
    change a/2 ≤ r at half
    unfold a at half
    linarith
  have ra : r < a := lt
  have q : 3*(n:ℝ) ≤ a+1+24 := by unfold a; linarith
  have q' : 3*(n:ℝ) ≤ T+24 := by linarith
  have result := aggregate p r0 ht0 ha ha1 eq
  have large : 12*(n:ℝ)*(r+1) ≤ p*T := by
    unfold T
    rw [mul_div_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨r,T,a,r0,ra,ht,q,q',sub_pos.mpr hp1,result,
    root n p r T hp hp1 r0 (by linarith) hl q',
    root n p a (a+1) hp hp1 ha (by linarith) hl q,
    BerryRecovery.retry n p r T (by omega) hp p8 r16 ht0 large,
    BerryRecovery.switch (n-1) p a hp hp1 ha⟩

/-- A predictor depending only on this summary cannot always answer
whether to repeat the first arm immediately after its first failure. -/
theorem no_sign_rule (n : ℕ) (p : ℝ) (hn : 8 ≤ n) (hp : 0 < p) (hl : (n:ℝ)*p ≤ 1) :
    ¬ ∀ s t u v : ℝ, 0 < s → s < t → 0 < u → u < v →
      3*(n:ℝ) ≤ t+24 → 3*(n:ℝ) ≤ v+24 →
      SameData (prior p s) (prior p t) (prior p u) (prior p v) →
      0 ≤ gap n (prior p s) (prior p t) → 0 ≤ gap n (prior p u) (prior p v) →
      (0 ≤ gap (n-1) (fail (prior p s)) (prior p t) ↔
       0 ≤ gap (n-1) (fail (prior p u)) (prior p v)) := by
  intro rule
  obtain ⟨r,T,a,r0,ra,ht,q,q',_,summary,h₁,h₂,yes,no⟩ := separation n p hn hp hl
  exact no.not_ge ((rule r T a (a+1) r0 (by linarith) (by linarith) (by linarith)
    q' q summary h₁ h₂).mp yes.le)

end
end BerryProbe
#print axioms BerryProbe.separation
#print axioms BerryProbe.no_sign_rule
