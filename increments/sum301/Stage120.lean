import Seed
open OMA.S_oeis_a301743
namespace Sum301.Trace

def summaryOK (s : State) (chosen L W : ℕ) (used407 : Bool) : Bool :=
  ready s chosen &&
  (s.total == L) &&
  (s.lag.length == W) &&
  (s.lag.take 6 == [4,0,7,5,1,4]) &&
  (s.stock.contains 407 == used407) &&
  !(s.stock.contains 53) &&
  (List.range 53).all (fun i => i == 0 || s.stock.contains i)

def AtCut (a : ℕ → ℕ) (n chosen L W : ℕ) (used407 : Bool) : Prop :=
  a n = chosen ∧ (digitStr a n).length = L ∧
  (∃ lag, digitStr (Crossings.sums a) (n-1) = digitStr a n ++ lag ∧
    lag.length = W ∧ lag.take 6 = [4,0,7,5,1,4]) ∧
  ((∃ i < n, a i = 407) ↔ used407 = true) ∧
  (∀ i < n, a i ≠ 53) ∧ ∀ x, 0 < x → x < 53 → ∃ i < n, a i = x

theorem at_state {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {s : State} {k x L W : ℕ} {b : Bool}
    (ht : TrueAt a k s) (hc : summaryOK s x L W b = true) : AtCut a (k+1) x L W b := by
  simp only [summaryOK,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨ready,hlen⟩,hw⟩,head⟩,seen⟩,miss⟩,cover⟩ := hc
  refine ⟨(correct ha ht ready).1,ht.2.2.2.2.trans hlen,
    ⟨s.lag,ht.2.2.2.1,hw,head⟩,?_,?_,?_⟩
  · rw [←seen,List.contains_iff_mem,ht.2.2.1]
    simp only [Nat.lt_succ_iff]
  · have hm : 53 ∉ s.stock := by simpa using miss
    exact fun i hi he => hm ((ht.2.2.1 _).mpr ⟨i,Nat.le_of_lt_succ hi,he⟩)
  · intro m hp hm
    have hmem : m ∈ s.stock := by
      have ok := cover m (List.mem_range.mpr hm)
      simpa [hp.ne'] using ok
    obtain ⟨i,hi,he⟩ := (ht.2.2.1 _).mp hmem
    exact ⟨i,Nat.lt_succ_of_le hi,he⟩

deriving instance DecidableEq for State

def state12 := seedState
theorem at12 {a : ℕ → ℕ} (ha : IsLexEarliest a) : TrueAt a 11 state12 := seed_correct ha

/- Each candidate row comes from the first 607 entries of
https://oeis.org/A301743/b301743.txt by Lars Blomberg. The checkpoints
are recomputed and kernel checked. Liuning Peng (@Magicalliuning),
with OpenAI Codex (GPT-6). -/

def batch120 : List ℕ := [9,100,7,210,910,72,17,11,209,82,89,28,220,29,117,111,724,824,91,46,22,88,35,15,48,915,13,76,
    81,10,12,350,639,6392,889,157,912,23,62,98,970,31,728,110,4610,69,93,5,85,160,106,8100,175,983,84,720,
    467,916,298,90,24,52,66,820,68,27,51,158,1067,80,41,18,71,38,312,143,881,147,61,188,86,888,95,78,
    2091,225,114,712,159,8910,9350,45,510,2410,2820,8249,274,97,49,83,173,21,692,316,33,982,687,190]
def state120 : State :=
  ⟨batch120.reverse ++ state12.stock, 190,
   [6,9,1,8,2,6,0,9,3,9,5,5,5,5,2,9,2,0,5,2,3,0,1,1,0,6,9,8,
    5,2,3,3,7,1,1,4,6,1,3,2,2,5,6,1,9,4,7,1,3,1,0,0,8,3,4,9,
    1,0,1,5,1,6,6,9,8,7,7], 299⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem at120 {a : ℕ → ℕ} (ha : IsLexEarliest a) : TrueAt a 119 state120 := by
  have step : follow state12 batch120 = some state120 := by decide +kernel
  exact run_correct ha (at12 ha) step

#print axioms at120
end Sum301.Trace
