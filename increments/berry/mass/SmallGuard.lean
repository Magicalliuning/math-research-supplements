import SmallAll
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryRuns
open OMA.S_finance_berry_two_armed_bandit
theorem thin (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (bad : pullFirst n a b c d < pullSecond n a b c d) :
    1 < 7*(n:ℝ)*(a+b) := by
  by_contra! small
  exact bad.not_ge (small_first_mass n a b c d ha hb hc hd hm he small)

theorem extreme_example :
    let a : ℝ := 1/1400
    let b : ℝ := 1/1400
    let c : ℝ := 11/14000
    let d : ℝ := 11/14000
    a/(a+b)=1/2 ∧ c/(c+d)=1/2 ∧ 7*100*(a+b) = 1 ∧
      a+b<c+d ∧ c+d+4<a+b+100 ∧ (c+d)/(c+d+100)<100*(a+b)/(a+b+1) ∧
      (1/2*(c+d+100)/(d+99))*((c+d)/(c+d+1)) <
        (1+99*(c/(c+d)))*((a+b)/(a+b+1)) ∧
      pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,small_first_mass 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end BerryRuns
#print axioms BerryRuns.thin
#print axioms BerryRuns.extreme_example
