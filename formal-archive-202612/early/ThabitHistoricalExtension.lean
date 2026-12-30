import ThabitCandidates262144

/-! The published `n ≤ 191600` search bound of García, Pedersen and te Riele,
§4, and the independently replayable interval above it. The historical premise
is explicit in `extend_bound`. -/
namespace ThabitHistoricalExtension
open ThabitIntervalSieve (Triple)

private theorem list_gap : ThabitCandidates262144.remaining.all
    (fun n => decide (n≤179860 ∨ 198019≤n))=true := by decide +kernel

theorem gap {n : ℕ} (lo : 179860<n) (hi : n<198019) : ¬Triple n := by
  intro hp
  have mem := ThabitCandidates262144.candidates (by omega) (by omega) hp
  have disj := List.all_eq_true.mp list_gap n mem
  simp only [decide_eq_true_eq] at disj; omega

theorem extend_bound (historical : ∀ n, 7<n → n≤191600 → ¬Triple n)
    {n : ℕ} (hn : 7<n) (hp : Triple n) : 198019≤n := by
  by_contra! h
  by_cases old : n≤191600
  · exact historical n hn old hp
  · exact gap (by omega) h hp

#print axioms gap
#print axioms extend_bound
end ThabitHistoricalExtension
