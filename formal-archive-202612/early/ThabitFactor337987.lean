import ThabitCertified458752

/-! A 35-bit proper divisor of the middle entry at exponent 337987. -/
namespace ThabitFactor337987
open ThabitIntervalSieve (Triple)
open ThabitNumber (thabitNumber)

theorem middle : 28315832591 ∣ thabitNumber 337987 := by
  have r := (ThabitThirdFactor.pow2Mod_spec 28315832591 19 337987 (by decide)).symm.mul_left 3
  have t := r.trans (show 3*ThabitArchivedSieve.pow2Mod 28315832591 19 337987 ≡ 1 [MOD 28315832591] by decide +kernel)
  exact t.symm.dvd'

theorem excluded : ¬Triple 337987 := ThabitArchivedSieve.sound (d:=28315832591) (by decide +kernel)

def remaining := ThabitCertified458752.remaining.erase 337987

theorem candidates {n : ℕ} (lo : 7<n) (hi : n≤458752) (hp : Triple n) : n∈remaining :=
  (List.mem_erase_of_ne (show n≠337987 by rintro rfl; exact excluded hp)).mpr (ThabitCertified458752.candidates lo hi hp)

theorem count : remaining.length=139 ∧ remaining.Nodup := by decide +kernel

#print axioms middle
#print axioms candidates
#print axioms count
end ThabitFactor337987
