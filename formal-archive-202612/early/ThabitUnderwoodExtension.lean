import ThabitUnderwoodBoundary
import ThabitHistoricalExtension

/-! Join García–Pedersen–te Riele's published initial interval to the original
321 Search LLR records and the independently verified endpoint certificates.
The historical assumptions are explicit and have disjoint ranges. The five dated
ledgers are transcribed with their original URLs in ThabitUnderwoodHistory.json. -/
namespace ThabitUnderwoodExtension
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [5002948]
private def divisors : List (ℕ × ℕ) := [(5001388, 221514611), (5002271, 187091147), (5003099, 781782427), (5003548, 114539171), (5004088, 16172599)]
private theorem factors_ok : divisors.all (fun (n,d) => ThabitArchivedSieve.test n d) = true := by decide +kernel
private theorem covered : ThabitUnderwoodBoundary.remaining.all (fun n => remaining.contains n || (divisors.map Prod.fst).contains n)=true := by decide +kernel
private theorem catalogue_subset : ThabitUnderwoodBoundary.recorded.all ThabitKnownCandidates.thabitExponents.contains = true := by decide +kernel

theorem endpoint {n : ℕ} (lo : 5000000 ≤ n) (hi : n ≤ 5004095) (hp : Triple n) : n ∈ remaining := by
  have h := List.all_eq_true.mp covered n (ThabitUnderwoodBoundary.boundary lo hi hp)
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with ok|factor
  · exact ok
  obtain ⟨⟨m,d⟩,mem,rfl⟩ := List.mem_map.mp factor
  exact False.elim (ThabitArchivedSieve.sound (List.all_eq_true.mp factors_ok _ mem) hp)

theorem conditional_lower
    (initial : ∀ n, 7<n → n≤191600 → ¬Triple n)
    (table : ∀ e, 191600<e → e<5000000 → (ThabitNumber.thabitNumber e).Prime → e∈ThabitUnderwoodBoundary.recorded)
    {n : ℕ} (lo : 7<n) (hp : Triple n) : 5002948≤n := by
  by_contra! small
  by_cases early : n≤191600
  · exact initial n lo early hp
  by_cases old : n<5000000
  · have h := List.all_eq_true.mp catalogue_subset n (table n (by omega) old hp.2.1)
    exact ThabitKnownCandidates.excluded lo (Or.inl (List.contains_iff_mem.mp h)) hp
  have h := endpoint (by omega) (by omega) hp
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

#print axioms endpoint
#print axioms conditional_lower
end ThabitUnderwoodExtension
