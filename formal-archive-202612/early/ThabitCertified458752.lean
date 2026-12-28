import ThabitCombined458752
import ThabitCheckpoint162399
import ThabitCheckpoint199618

/-! Two independently checked Fermat failures remove the exponents 162400 and
199619 from the combined certificate table. -/
namespace ThabitCertified458752
open ThabitIntervalSieve (Triple)

def remaining := (ThabitCombined458752.remaining.erase 162400).erase 199619

theorem candidates {n : ℕ} (lo : 7 < n) (hi : n ≤ 458752) (hp : Triple n) : n ∈ remaining := by
  have a : n ≠ 162400 := by rintro rfl; exact ThabitCheckpoint162399.first_composite hp.1
  have b : n ≠ 199619 := by rintro rfl; exact ThabitCheckpoint199618.first_composite hp.1
  exact (List.mem_erase_of_ne b).mpr ((List.mem_erase_of_ne a).mpr (ThabitCombined458752.candidates lo hi hp))

theorem census : remaining.length = 140 ∧ remaining.Nodup ∧
    (remaining.filter fun n => decide (n ≤ 196608)) = [169588,177871,179207,179860] := by decide +kernel

theorem lower_bound {n : ℕ} (lo : 7 < n) (hp : Triple n) : 169588 ≤ n := by
  by_cases hi : n ≤ 458752
  · have cover : remaining.all (fun m => decide (169588 ≤ m)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp cover n (candidates lo hi hp))
  · omega

#print axioms candidates
#print axioms census
#print axioms lower_bound
end ThabitCertified458752
