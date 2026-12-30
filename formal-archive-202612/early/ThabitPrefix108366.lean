import ThabitPrefix104823
import ThabitCheckpoint106359
import ThabitCheckpoint107886

/-! A continuous exclusion using newly certified proper divisors and Fermat residues. -/
namespace ThabitPrefix108366
open ThabitIntervalSieve

private def additional : List ℕ := [104824, 106360, 107887]

private theorem cover : ThabitPrefix196Refined.remaining.all (fun n => decide (n≤104823 ∨ 108366<n) || additional.contains n) = true := by decide +kernel

private theorem at104824 : ¬ Triple 104824 := by
  intro hp
  exact List.not_mem_nil (row_sound (data:=(14271646927,[])) (base:=104824) (width:=1) (by decide +kernel) (by decide) (n:=104824) le_rfl (by decide) hp)

theorem witness_gt_108366 {n : ℕ} (hn : 7<n) (hp : Triple n) : 108366<n := by
  by_contra! upper
  have low := ThabitPrefix104823.witness_gt_104823 hn hp
  have mem := ThabitPrefix196Refined.candidates (by omega) (by omega) hp
  have h := List.all_eq_true.mp cover n mem
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  have pr := h.resolve_left (by omega)
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at pr
  rcases pr with rfl|rfl|rfl
  · exact at104824 hp
  · exact ThabitCheckpoint106359.first_composite hp.1
  · exact ThabitCheckpoint107886.first_composite hp.1

#print axioms witness_gt_108366
end ThabitPrefix108366
