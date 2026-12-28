import ThabitFactor337987
import ThabitRemaining3Within196608

/-! Removes exponent 177871 from the certified list through 458752. -/
namespace ThabitMerged177871
open ThabitIntervalSieve (Triple)

def remaining := ThabitFactor337987.remaining.erase 177871

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤458752) (hp : Triple n) : n∈remaining := by
  have ne : n≠177871 := by
    rintro rfl
    have h := ThabitRemaining3Within196608.candidates (by decide) (by decide) hp
    exact (by decide : 177871 ∉ ThabitRemaining3Within196608.remaining) h
  exact (List.mem_erase_of_ne ne).mpr (ThabitFactor337987.candidates lo hi hp)

theorem count : remaining.length=138 ∧ remaining.Nodup := by decide +kernel

#print axioms candidates
#print axioms count
end ThabitMerged177871
