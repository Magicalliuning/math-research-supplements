import ThabitRange191601
import ThabitCheckpoint195795
import ThabitCheckpoint195903

/-! Exclusion of the complete interval immediately above the 191,600 bound in Keller's table. -/
namespace ThabitTail196608
open ThabitIntervalSieve

theorem no_triple {n : ℕ} (lo : 191601 ≤ n) (hi : n ≤ 196608) : ¬ Triple n := by
  intro hp
  have h := ThabitRange191601.candidates lo hi hp
  simp only [ThabitRange191601.remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ThabitCheckpoint195795.first_composite hp.1
  · exact ThabitCheckpoint195903.first_composite hp.1

#print axioms no_triple
end ThabitTail196608
