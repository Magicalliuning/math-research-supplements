import RivalCount
import Frontier

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap)

/-- Uniform over *all* lower means up to 1/n, including cases where the
larger mean is also less than 1/n. n counts trials after the first. -/
theorem low_uniform (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (hl : (n:ℝ)*c ≤ c+d)
    (size : n ≤ 9 ∨ (3*(n:ℝ)-7)^2 ≤ 32*(c+d+n-1)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let p := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hf := sub_pos.mpr hp1
  have hnp : (n:ℝ)*p ≤ 1 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h0 := sampled n p (a+b) (c+d) hp hp1 (by positivity) hm hnp size n le_rfl
  have u := (le_div_iff₀ (by positivity : 0 < a+b)).mp he
  have v : p*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  unfold fresh gap at h0
  rw [v,show (1-p)*(c+d)=d by linarith] at h0
  exact sub_nonneg.mp (h0.trans (monotone_gap n (p*(a+b)) ((1-p)*(a+b)) a b c d
    (by positivity) hb hc hd u (by unfold p; linarith)))

theorem lower_example :
    let a : ℝ := 2599/200
    let b : ℝ := 199*2599/200
    let c : ℝ := 13
    let d : ℝ := 2587
    c+d-(a+b) = 1 ∧ a/(a+b) = c/(c+d) ∧
      100*(a/(a+b)) < 1 ∧ 5+(2*(c+d)+1)*(a/(a+b)) < 100 ∧
      2*(c+d) < 100^2-5*100-1 ∧ c+d < 4*(100-1)^3/27 ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,low_uniform 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr ?_)⟩ <;>
    norm_num

theorem low_residual {k : ℕ} {a b c d : ℝ} (bad : BadStep k a b c d)
    (hp : ((k:ℝ)+1)*(c/(c+d)) ≤ 1) :
    10 ≤ k+1 ∧ 32*(c+d+(k+1:ℝ)-1) < (3*((k:ℝ)+1)-7)^2 := by
  obtain ⟨ha,hb,hc,hd,hs,he,_,prev,drop⟩ := bad
  have g := (flip k a b c d ha hb hc hd he prev).mpr drop
  have low : ((k+1:ℕ):ℝ)*c ≤ c+d := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hp
    push_cast
    linarith
  have h : ¬ (k+1 ≤ 9 ∨ (3*((k+1:ℕ):ℝ)-7)^2 ≤ 32*(c+d+((k+1:ℕ):ℝ)-1)) :=
    fun size => (sub_neg.mp g).not_ge (low_uniform (k+1) a b c d ha hb hc hd hs.le he.ge low size)
  push Not at h
  push_cast at h
  exact h

end BerryShift
#print axioms BerryShift.low_uniform
#print axioms BerryShift.lower_example
#print axioms BerryShift.low_residual
