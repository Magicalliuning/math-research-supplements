import ThabitPrefix196Refined
import ThabitPrefix66346
import ThabitCheckpoint66346
import ThabitCheckpoint66598
import ThabitCheckpoint66994
import ThabitCheckpoint68974
import ThabitCheckpoint69807
import ThabitCheckpoint93006
import ThabitCheckpoint94446
import ThabitCheckpoint94714
import ThabitCheckpoint95370

/-! Continuous exclusion obtained by combining individual Fermat certificates
with the interval divisor table. -/
namespace ThabitPrefix104823
open ThabitIntervalSieve

private def resolved : List ℕ := [66347, 66599, 66995, 68975, 69808, 93007, 94447, 94715, 95371]

private theorem cover : ThabitPrefix196Refined.remaining.all
    (fun n => decide (104823 < n) || resolved.contains n) = true := by decide +kernel

theorem witness_gt_104823 {n : ℕ} (hn : 7 < n) (hp : Triple n) : 104823 < n := by
  by_contra! upper
  have first := ThabitPrefix66346.witness_gt_66346 hn hp
  have mem := ThabitPrefix196Refined.candidates (by omega) (by omega) hp
  have h := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with big|small
  · omega
  · simp only [resolved,List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ThabitCheckpoint66346.first_composite hp.1
    · exact ThabitCheckpoint66598.first_composite hp.1
    · exact ThabitCheckpoint66994.first_composite hp.1
    · exact ThabitCheckpoint68974.first_composite hp.1
    · exact ThabitCheckpoint69807.first_composite hp.1
    · exact ThabitCheckpoint93006.first_composite hp.1
    · exact ThabitCheckpoint94446.first_composite hp.1
    · exact ThabitCheckpoint94714.first_composite hp.1
    · exact ThabitCheckpoint95370.first_composite hp.1

#print axioms witness_gt_104823
end ThabitPrefix104823
