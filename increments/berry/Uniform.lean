import Slice
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap)

theorem between (n : ℕ) (a b c d p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (hl : c/(c+d) ≤ p) (hu : p ≤ a/(a+b))
    (h : (n:ℝ)*p ≤ 1)
    (large : (n:ℝ) ≤ 5+p*(c+d)+min p (1/7)*(c+d+1)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hp := lt_of_lt_of_le (show 0 < c/(c+d) by positivity) hl
  have hp1 := lt_of_le_of_lt hu ((div_lt_one (by positivity)).mpr (show a < a+b by linarith))
  have hf := sub_pos.mpr hp1
  have eh := low_mass n p (a+b) (c+d) hp hp1 (by positivity) hm h large
  have he := weak_other n p (a+b) c d hp hp1 (by positivity) hc hd hl eh
  have hpa := (le_div_iff₀ (by positivity : 0 < a+b)).mp hu
  exact sub_nonneg.mp (he.trans (monotone_gap n (p*(a+b)) ((1-p)*(a+b)) a b c d
    (by positivity) hb hc hd hpa (by linarith)))

theorem uniform (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (h : c/(c+d) ≤ a/(a+b))
    (hl : (n:ℝ)*(c/(c+d)) ≤ 1) (hn : 7 ≤ n)
    (large : (n:ℝ) ≤ 5+(2*(c+d)+1)*min (a/(a+b)) (1/n)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let p := min (a/(a+b)) (1/n)
  have hp : c/(c+d) ≤ p := le_min h ((le_div_iff₀ hn0).mpr (by linarith))
  have hu : p ≤ 1/n := min_le_right _ _
  have hf : p ≤ 1/7 := hu.trans (one_div_le_one_div_of_le (by norm_num) hn')
  have hnp := (le_div_iff₀ hn0).mp hu
  apply between n a b c d p ha hb hc hd hm hp (min_le_left _ _) (by linarith)
  rw [min_eq_left hf]
  change (n:ℝ) ≤ 5+(2*(c+d)+1)*p at large
  linarith

theorem quadratic (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (hn : 7 ≤ n)
    (hl : (n:ℝ)*c ≤ c+d) (hu : a+b ≤ (n:ℝ)*a)
    (large : (n:ℝ)^2 ≤ 5*n+2*(c+d)+1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl' : c/(c+d) ≤ (1:ℝ)/n := by
    rw [div_le_div_iff₀ (by positivity) hn0]; linarith
  have hu' : (1:ℝ)/n ≤ a/(a+b) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]; linarith
  apply uniform n a b c d ha hb hc hd hm (hl'.trans hu') _ hn
  · rw [min_eq_right hu', ← sub_le_iff_le_add', ← mul_div_assoc,le_div_iff₀ hn0]
    linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith

theorem near_equal :
    let a : ℝ := 50
    let b : ℝ := 4950
    let c : ℝ := 5001/100
    let d : ℝ := 99*5001/100
    c+d-(a+b) = 1 ∧ a/(a+b) = c/(c+d) ∧ c+d+4 < a+b+100 ∧
      (c+d)/(c+d+100) < 100*(a+b)/(a+b+1) ∧
      (c+d)/(c+d+1) < (1+99*(c/(c+d)))*((a+b)/(a+b+1)) ∧
      c+d < 4*(100-1)^3/27 ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,quadratic 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end BerryShift
#print axioms BerryShift.between
#print axioms BerryShift.uniform
#print axioms BerryShift.quadratic
#print axioms BerryShift.near_equal
