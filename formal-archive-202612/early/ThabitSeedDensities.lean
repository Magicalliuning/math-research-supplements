import ThabitWholeSeedFailures

/-! Arbitrarily close rational lower bounds for the lower densities of the
whole-seed survivors and of their nonsmooth divisor-sum subfamily. -/
namespace ThabitSeedDensities
open ThabitMixedSeedAllCutoffs (survivors)
open ThabitOverlapConsequences (failures)

private theorem relative_error (a b t : ℕ) : ∃ M, ∀ N ≥ M, t*(a*N.sqrt+b) ≤ N := by
  let H := t*(a+b)+1
  refine ⟨H^2,fun N hn => ?_⟩
  have hk : H ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using hn)
  have one : 1 ≤ N.sqrt := by dsimp [H] at hk; omega
  have bsmall := Nat.mul_le_mul_left b one
  have coeff : t*(a+b) ≤ N.sqrt := by dsimp [H] at hk; omega
  calc t*(a*N.sqrt+b) ≤ t*((a+b)*N.sqrt) := by apply Nat.mul_le_mul_left; rw [Nat.add_mul]; omega
       _ = (t*(a+b))*N.sqrt := (Nat.mul_assoc ..).symm
       _ ≤ N.sqrt*N.sqrt := Nat.mul_le_mul_right _ coeff
       _ ≤ N := Nat.sqrt_le N

/-- In epsilon form the two lower densities are at least 11/200 and 1/100. -/
theorem lower_densities (t : ℕ) (pos : 0<t) : ∃ M, ∀ N ≥ M,
    (11*t-1)*N ≤ 200*t*(survivors N).card ∧ (2*t-1)*N ≤ 200*t*(failures N).card := by
  obtain ⟨M,df⟩ := ThabitWholeSeedFailures.density
  obtain ⟨K,err⟩ := relative_error 3222 2952200 t
  refine ⟨max M K,fun N hn => ?_⟩
  have er := err N ((le_max_right ..).trans hn)
  have ser := Nat.mul_le_mul_left t (ThabitWholeSeedFailures.survivors N)
  have fer := Nat.mul_le_mul_left t (df N ((le_max_left ..).trans hn))
  have l : 11*t-1+1=11*t := by omega
  have r : 2*t-1+1=2*t := by omega
  have lm := congrArg (fun x : ℕ => x*N) l
  have rm := congrArg (fun x : ℕ => x*N) r
  have small := Nat.mul_le_mul_left t (show 2939400 ≤ 2952200 by decide)
  constructor <;> nlinarith only [er,ser,fer,lm,rm,small]

#print axioms lower_densities
end ThabitSeedDensities
