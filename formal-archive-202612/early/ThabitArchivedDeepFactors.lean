import ThabitArchivedNegativePairs
import ThabitAdditional30
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! Additional proper divisors found among previously unresolved positions of
PrimeGrid's March 2019 negative-sign input. The two trial batches used 48 and
128 exponents and primes between 96,000,001 and 4,294,967,295. -/
namespace ThabitArchivedDeepFactors
open ThabitIntervalSieve (Triple)

set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

private def oldIds := ThabitArchivedNegativePairs.rows.map Prod.fst
private def newIds := ThabitAdditional30.extra.map Prod.fst

def indices := oldIds ++ newIds

theorem excluded {n : ℕ} (h : n∈indices) : ¬Triple n := by
  rcases List.mem_append.mp h with ho|hn
  · obtain ⟨⟨a,d⟩,mem,eq⟩ := List.mem_map.mp ho
    subst n
    exact ThabitArchivedNegativePairs.excluded mem
  · obtain ⟨⟨a,d⟩,mem,eq⟩ := List.mem_map.mp hn
    subst n
    exact ThabitAdditional30.excluded mem

theorem count : indices.length=14534 := by
  simp [indices,oldIds,newIds,ThabitArchivedNegativePairs.rows_length,ThabitAdditional30.count]

theorem distinct : indices.Nodup := by
  have sorted : oldIds.IsChain (· < ·) := by decide +kernel
  have old := List.isChain_iff_pairwise.mp sorted
  have fresh : newIds.all (fun n => !oldIds.contains n) = true := by decide +kernel
  apply List.Nodup.append (old.imp (fun h => ne_of_lt h)) ThabitAdditional30.distinct
  intro n ho hn
  have h := List.all_eq_true.mp fresh n hn
  simp at h
  exact h ho

#print axioms excluded
#print axioms count
#print axioms distinct
end ThabitArchivedDeepFactors
