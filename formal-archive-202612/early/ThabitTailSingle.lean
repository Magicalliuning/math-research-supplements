import ThabitRange191601
import ThabitCheckpoint195795

/-! A single possible index in the specified high tail of the prefix calculation. -/
namespace ThabitTailSingle
open ThabitIntervalSieve (Triple)

theorem only_195904 {n : ℕ} (lo : 191601≤n) (hi : n≤196608) (h : Triple n) : n=195904 := by
  have hm := ThabitRange191601.candidates lo hi h
  simp only [ThabitRange191601.remaining,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|e
  · exact (ThabitCheckpoint195795.first_composite h.1).elim
  · exact e

#print axioms only_195904
end ThabitTailSingle
