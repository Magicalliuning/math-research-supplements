import ThabitFactor385480
import ThabitRange458752
import ThabitRemaining5Within196608

/-! Combine divisor and Fermat certificates into one list through exponent 458752. -/
namespace ThabitCombined458752
open ThabitIntervalSieve (Triple)

/-- Prune the first interval using the independent certificate at 172540,
then append the disjoint interval beginning at 393217. -/
def remaining : List ℕ := ThabitFactor385480.remaining.erase 172540 ++ ThabitRange458752.remaining

theorem candidates {n : ℕ} (lo : 7 < n) (hi : n ≤ 458752) (hp : Triple n) : n ∈ remaining := by
  apply List.mem_append.mpr
  by_cases left : n ≤ 393216
  · left
    have ne : n ≠ 172540 := by
      rintro rfl
      have h := ThabitRemaining5Within196608.candidates lo (by decide) hp
      exact (by decide : 172540 ∉ ThabitRemaining5Within196608.remaining) h
    exact (List.mem_erase_of_ne ne).mpr (ThabitFactor385480.candidates lo left hp)
  · exact Or.inr (ThabitRange458752.candidates (by omega) hi hp)

theorem census : remaining.length = 142 ∧ remaining.Nodup ∧
    (remaining.filter fun n => decide (n ≤ 196608)) = [162400,169588,177871,179207,179860] := by
  decide +kernel

#print axioms candidates
#print axioms census
end ThabitCombined458752
