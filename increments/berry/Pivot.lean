import Solo

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryAllowance (run Earlier earlier_of_minimal)
open BerryShift (BadStep frontier_iff)
open OMA.S_finance_berry_two_armed_bandit

/-- One run of i successes followed by one failure. The other arm has
no observations. The two continuation lengths coincide. -/
def Test : Prop :=
  ∀ (h i : ℕ) (p s t : ℝ), 0 < p → p < 1 → 0 < s → s < t → ¬ Shortage h i p s t

theorem exact_remaining :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a+b ≤ c+d →
      c/(c+d) ≤ a/(a+b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔
    ¬ ∃ (k : ℕ) (a b c d : ℝ), BadStep k a b c d ∧
      3 < ((k:ℝ)+1)*(1-c/(c+d)) ∧ BerryLattice.Resonant (k+1) (1-c/(c+d)) (c+d) ∧
      ∃ h i : ℕ, h+i=k+1 ∧ Shortage h i (c/(c+d)) (a+b) (c+d) := by
  classical
  rw [frontier_iff]
  constructor
  · rintro all ⟨k,a,b,c,d,bad,_⟩
    exact all ⟨k,a,b,c,d,bad⟩
  intro none someBad
  let k := Nat.find someBad
  have early : Earlier (k+1) := earlier_of_minimal (fun _ h => Nat.find_min someBad h)
  obtain ⟨a,b,c,d,r⟩ := Nat.find_spec someBad
  have bad : BadStep k a b c d := r
  have R := BerryLattice.restriction bad
  obtain ⟨ha,hb,hc,hd,hs,he,_,prev,drop⟩ := r
  have x : valid (a,b) := ⟨ha,hb⟩
  have y : valid (c,d) := ⟨hc,hd⟩
  have gn : gap (k+1) (prior (mean (c,d)) (mass (a,b))) (prior (mean (c,d)) (mass (c,d))) < 0 := by
    rw [prior_self y,show mean (c,d)=mean (a,b) from he.symm,prior_self x]
    exact (BerryShift.flip k a b c d ha hb hc hd he prev).mpr drop
  exact none ⟨k,a,b,c,d,bad,R.1,R.2,solo (k+1) _ _ _ y.mean_pos y.mean_lt x.mass_pos hs.le early gn⟩

theorem sufficient (test : Test) :
    ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a+b ≤ c+d →
      c/(c+d) ≤ a/(a+b) → pullSecond N a b c d ≤ pullFirst N a b c d := by
  apply exact_remaining.mpr
  rintro ⟨k,a,b,c,d,bad,_,_,h,i,_,short⟩
  obtain ⟨ha,hb,hc,hd,hst,_⟩ := bad
  exact test h i (c/(c+d)) (a+b) (c+d) (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity) hst short

/-- Useful to test the update at equal means in the original input coordinates. -/
theorem score_original (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    score (n+1) (c,d) (a,b) ≤ score (n+1) (a,b) (c,d) ↔
      pullSecond n a b c d ≤ pullFirst n a b c d :=
  (score_order n (show valid (a,b) from ⟨ha,hb⟩) (show valid (c,d) from ⟨hc,hd⟩)).trans
    sub_nonneg

end BerryRuns
#print axioms BerryRuns.exact_remaining
#print axioms BerryRuns.sufficient
#print axioms BerryRuns.score_original
