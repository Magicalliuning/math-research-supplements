import ThabitHistoricalExtension
import ThabitVerified55Through262144
import ThabitCheckpoint198018

/-! Extend the independently verified interval by ruling out its first remaining exponent. -/
namespace ThabitHistorical198139
open ThabitIntervalSieve (Triple)

private theorem gap_list : ThabitVerified55Through262144.remaining.all
    (fun n => decide (n≤179860 ∨ n=198019 ∨ 198139≤n))=true := by decide +kernel

theorem gap {n : ℕ} (lo : 179860<n) (hi : n<198139) : ¬Triple n := by
  intro full
  have mem := ThabitVerified55Through262144.candidates (by omega) (by omega) full
  have cases := List.all_eq_true.mp gap_list n mem
  simp only [decide_eq_true_eq] at cases
  obtain rfl : n=198019 := by omega
  exact ThabitCheckpoint198018.first_composite full.1

theorem extend_bound (historical : ∀ n, 7<n → n≤191600 → ¬Triple n)
    {n : ℕ} (hn : 7<n) (hp : Triple n) : 198139≤n := by
  have := ThabitHistoricalExtension.extend_bound historical hn hp
  by_contra! h
  exact gap (by omega) h hp

#print axioms gap
#print axioms extend_bound
end ThabitHistorical198139
