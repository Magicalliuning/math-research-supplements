import TerminalRanks

/-!
# Concrete obstruction certificates for terminal digit alphabets
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The ten assignments below are checked with kernel reduction.
-/
namespace Sum301.Transport
open OMA.S_oeis_a301743

def rows : List (List ℕ × List ℕ) := [
  ([1, 2, 3, 4],[0, 0, 1, 2, 3, 0, 0, 0, 0, 0]),
  ([2, 3, 4, 5],[0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
  ([1, 4, 7],[0, 2, 0, 0, 1, 0, 0, 0, 0, 0]),
  ([1, 2, 6, 7],[0, 0, 1, 0, 0, 0, 0, 1, 0, 0]),
  ([4, 5, 6, 7],[0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
  ([1, 4, 8],[0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  ([1, 5, 8],[0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([2, 5, 8],[0, 0, 0, 0, 0, 1, 0, 0, 2, 0]),
  ([2, 3, 7, 8],[0, 0, 1, 0, 0, 0, 0, 1, 0, 0]),
  ([5, 6, 7, 8],[0, 0, 0, 0, 0, 3, 2, 1, 0, 0])]

def score (r : List ℕ) (x : ℕ) : ℕ := r.getD x 0

def validRank (s : List ℕ × List ℕ) : Bool :=
  !(s.1.contains 0) && s.1.all (fun x => s.1.all (fun y =>
    [0,1].all (fun c =>
      let z := (x+y+c)%10
      !(s.1.contains z) || decide (score s.2 x < score s.2 z))))

theorem checked : rows.all validRank = true := by decide +kernel

theorem leave_row {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {S : List ℕ} (h : S ∈ rows.map Prod.fst) (N : ℕ) :
    ∃ i ≥ N, a i % 10 ∉ S := by
  obtain ⟨⟨S,r⟩,hr,rfl⟩ := List.mem_map.mp h
  have hv := List.all_eq_true.mp checked _ hr
  change ∃ i ≥ N, a i%10 ∉ S
  simp only [validRank,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hv
  apply greedy_escape ha (fun d => d ∈ S) _ (score r) _ N
  · intro x hx e
    have h0 : 0 ∉ S := by simpa using hv.1
    exact h0 (e ▸ hx)
  · intro x y c hx hy hc hz
    have mem : c ∈ [0,1] := by simp;omega
    have ht := hv.2 x hx y hy c mem
    change (x+y+c)%10 ∈ S at hz
    simpa [hz] using ht

end Sum301.Transport

#print axioms Sum301.Transport.checked
#print axioms Sum301.Transport.leave_row
