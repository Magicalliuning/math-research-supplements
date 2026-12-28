import ThabitSmallSmoothFactors

/-! Throughout the window, a fixed finite list replaces all varying earlier-seed
checks in the smooth divisor-sum criterion. -/
namespace ThabitWindowSmoothSieve
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ThabitSmallSmoothFactors (small)
open ThabitIntervalSieve (Triple)

def Avoid (n : ℕ) := ∀ p∈small, ¬p∣product n

private theorem one {c e : ℕ} (coef : c=3 ∨ c=9) (lo : 5 ≤ e) (hi : e ≤ 800000)
    (avoid : ∀ p∈small, ¬p∣c*2^e-1) : (c*2^e-1).Prime ↔ Smooth (sigma 1 (c*2^e-1)) := by
  constructor
  · intro pr; rw [ThabitDyadicProducts.sigma_prime pr,Nat.sub_add_cancel (Nat.mul_pos (by omega : 0<c) (Nat.two_pow_pos _))]
    rcases coef with rfl|rfl
    · exact ⟨e,1,by simp [Nat.mul_comm]⟩
    · exact ⟨e,2,by norm_num [Nat.mul_comm]⟩
  · intro sm
    apply (ThabitRoughSmoothWindow.single coef lo hi ?_).mpr sm
    have ev := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) c
    have pos := Nat.mul_pos (by omega : 0<c) (Nat.two_pow_pos e)
    have odd : Odd (c*2^e-1) := Nat.odd_iff.mpr (by omega)
    intro p pr dv; by_contra! bound
    exact avoid p (ThabitSmallSmoothFactors.covers pr bound ((ThabitSmoothDivisorSums.factors odd sm).2 p pr dv)) dv

theorem pointwise {n : ℕ} (lo : 7<n) (hi : n ≤ 400000) (ok : Avoid n) : Triple n ↔ Smooth (sigma 1 (product n)) := by
  have lift {x : ℕ} (dvd : x∣product n) : ∀ p∈small, ¬p∣x := fun p mem h => ok p mem (h.trans dvd)
  apply ThabitProductSmooth.at_exponents lo rfl rfl
  · exact one (Or.inl rfl) (by omega) (by omega) (lift (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  · exact one (Or.inl rfl) (by omega) (by omega) (lift (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  · exact one (Or.inr rfl) (by omega) (by omega) (lift (dvd_mul_left ..))

theorem criterion {n : ℕ} (lo : 35 ≤ n) (hi : n ≤ 400000) : Triple n ↔ Avoid n ∧ Smooth (sigma 1 (product n)) := by
  constructor
  · intro triple
    have large (c e : ℕ) (ce : 3 ≤ c) (he : 33 ≤ e) : 2^33<c*2^e-1 := by
      have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he
      have m := Nat.mul_le_mul_right (2^e) ce
      omega
    have ok : Avoid n := by
      intro d mem hit
      have sd := ThabitSmallSmoothFactors.sizes mem
      have pr := Nat.minFac_prime (show d≠1 by omega)
      have dv := (Nat.minFac_dvd d).trans hit
      have bound := (Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)).trans sd.2
      change d.minFac∣((3*2^(n-1)-1)*(3*2^n-1))*(9*2^(2*n-1)-1) at dv
      rcases pr.dvd_mul.mp dv with h|h
      · rcases pr.dvd_mul.mp h with a|a
        · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.1).mp a
          change d.minFac=3*2^(n-1)-1 at eq
          have := large 3 (n-1) (by decide) (by omega); omega
        · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.2.1).mp a
          change d.minFac=3*2^n-1 at eq
          have := large 3 n (by decide) (by omega); omega
      · have eq := (Nat.prime_dvd_prime_iff_eq pr triple.2.2).mp h
        have := large 9 (2*n-1) (by decide) (by omega); omega
    exact ⟨ok,(pointwise (by omega) hi ok).mp triple⟩
  · rintro ⟨ok,sm⟩; exact (pointwise (by omega) hi ok).mpr sm

#print axioms pointwise
#print axioms criterion
end ThabitWindowSmoothSieve
