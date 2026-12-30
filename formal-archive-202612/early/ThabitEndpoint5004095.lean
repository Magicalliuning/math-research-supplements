import ThabitUnderwoodExtension
import ThabitThirdFactor

/-! A stage-two P−1 factor of the first entry at the last remaining exponent in
[5000000,5004095]. All claims in `interval` are independent of historical tables. -/
namespace ThabitEndpoint5004095
open ThabitIntervalSieve (Triple)
open ThabitNumber (thabitNumber)

theorem residue : 2^5002947 ≡ 422310017361 [MOD 633465026041] := by
  have h := ThabitThirdFactor.pow2Mod_spec 633465026041 23 5002947 (by decide)
  have v : ThabitArchivedSieve.pow2Mod 633465026041 23 5002947=422310017361 := by decide +kernel
  rw [v] at h; exact h.symm

theorem divisor : 633465026041 ∣ thabitNumber 5002947 := by
  have z := (residue.mul_left 3).trans (by decide +kernel : 3*422310017361 ≡ 1 [MOD 633465026041])
  exact z.symm.dvd'

theorem excluded : ¬Triple 5002948 :=
  ThabitArchivedSieve.sound (d:=633465026041) (by decide +kernel)

theorem interval {n : ℕ} (lo : 5000000≤n) (hi : n≤5004095) : ¬Triple n := by
  intro hp
  have h := ThabitUnderwoodExtension.endpoint lo hi hp
  simp only [ThabitUnderwoodExtension.remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  exact excluded (h ▸ hp)

theorem conditional_lower
    (initial : ∀ n, 7<n → n≤191600 → ¬Triple n)
    (table : ∀ e, 191600<e → e<5000000 → (thabitNumber e).Prime → e∈ThabitUnderwoodBoundary.recorded)
    {n : ℕ} (lo : 7<n) (hp : Triple n) : 5004096≤n := by
  have h := ThabitUnderwoodExtension.conditional_lower initial table lo hp
  by_contra! small
  exact interval (by omega) (by omega) hp

#print axioms residue
#print axioms divisor
#print axioms excluded
#print axioms interval
#print axioms conditional_lower
end ThabitEndpoint5004095
