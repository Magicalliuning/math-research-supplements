import ThabitInterval5012287

/-! Proper factors above 2^32 remove further exponents from the audited boundary interval. -/
namespace ThabitBoundary3Through5012287
open ThabitIntervalSieve (Triple)

def remaining : List ℕ := [5007491, 5010191, 5011204]
private def excluded : List ℕ := [5008591, 5012047]
private theorem partition : ThabitInterval5012287.remaining.all (fun n => remaining.contains n || excluded.contains n)=true := by decide +kernel

theorem candidates {n : ℕ} (lo : 5000000 ≤ n) (hi : n ≤ 5012287) (full : Triple n) : n ∈ remaining := by
  have mem := List.all_eq_true.mp partition n (ThabitInterval5012287.candidates lo hi full)
  simp only [Bool.or_eq_true,List.contains_iff_mem] at mem
  rcases mem with h|h
  · exact h
  exfalso
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ThabitArchivedSieve.sound (d:=11026224721) (by decide +kernel) full
  · exact ThabitArchivedSieve.sound (d:=13347686617) (by decide +kernel) full

#print axioms candidates
end ThabitBoundary3Through5012287
