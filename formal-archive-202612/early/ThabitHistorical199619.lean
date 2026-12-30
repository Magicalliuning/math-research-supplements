import ThabitCertified35Through262144
import ThabitCheckpoint198138

/-! A factor- or Fermat-certified interval spanning the published 191600 boundary. -/
namespace ThabitHistorical199619
open ThabitIntervalSieve (Triple)

private theorem gap_list : ThabitCertified35Through262144.remaining.all
    (fun n => decide (n≤179860 ∨ n=198139 ∨ 199619≤n))=true := by decide +kernel

theorem gap {n : ℕ} (lo : 179860 < n) (hi : n < 199619) : ¬Triple n := by
  intro triple
  have mem := ThabitCertified35Through262144.candidates (by omega) (by omega) triple
  have cases := of_decide_eq_true (List.all_eq_true.mp gap_list n mem)
  obtain rfl : n=198139 := by omega
  exact ThabitCheckpoint198138.first_composite triple.1

theorem extend_bound (historical : ∀ n, 7 < n → n ≤ 191600 → ¬Triple n)
    {n : ℕ} (hn : 7 < n) (hp : Triple n) : 199619 ≤ n := by
  by_contra! h
  by_cases prev : n ≤ 191600
  · exact historical n hn prev hp
  · exact gap (by omega) h hp

#print axioms gap
#print axioms extend_bound
end ThabitHistorical199619
