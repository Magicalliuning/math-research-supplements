import ThabitUnboundedSmoothGap
import ThabitPrefix162399

/-! For all remaining exponents, the same fixed sieve and a bound on the
three-part of a smooth divisor sum give an exact form of the existence question. -/
namespace ThabitUnboundedSmoothCriterion
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ThabitSmallSmoothFactors (small)
open ThabitWindowSmoothSieve (Avoid)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)

def Limited (x : ℕ) := ∃ u : ℕ, x ∣ 2^u*3^53715833

private theorem bounded_power (u j V : ℕ) (le : j ≤ V) : 2^u*3^j ∣ 2^u*3^V :=
  Nat.mul_dvd_mul_left (2^u) (Nat.pow_dvd_pow 3 le)

private theorem cap {x v u t V : ℕ} (eq : x=2^u*3^v) (hit : x ∣ 2^t*3^V) : v ≤ V := by
  have dv := (show 3^v ∣ x from eq ▸ dvd_mul_left ..).trans hit
  have cp : Nat.Coprime 3 2 := by decide
  have right := ((cp.pow_left v).pow_right t).dvd_of_dvd_mul_left dv
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp right

private theorem single {a e : ℕ} (coef : a=3 ∨ a=9) (he : 5 ≤ e)
    (avoid : ∀ p∈small, ¬p∣a*2^e-1) (s : Limited (sigma 1 (a*2^e-1))) : (a*2^e-1).Prime := by
  obtain ⟨t,dv⟩ := s
  have sm : Smooth (sigma 1 (a*2^e-1)) := ⟨t,53715833,dv⟩
  have pos : 0 < a*2^e-1 := by rcases coef with rfl|rfl <;> have := Nat.two_pow_pos e <;> omega
  have sx : 0 < sigma 1 (a*2^e-1) := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  obtain ⟨u,v,eq⟩ := ThabitRoughSmoothWindow.shape sx sm
  by_contra comp
  have H := (ThabitUnboundedSmoothGap.loss coef he avoid comp eq).2
  have bound := cap eq dv
  rcases coef with rfl|rfl <;> simp at H <;> omega

private theorem mult {n : ℕ} (lo : 7<n) : sigma 1 (product n)=sigma 1 (tripleAt n 0)*sigma 1 (tripleAt n 1)*sigma 1 (tripleAt n 2) := by
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime lo
  change sigma 1 ((tripleAt n 0*tripleAt n 1)*tripleAt n 2)=_
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq]

theorem criterion {n : ℕ} (lo : 35 ≤ n) : Triple n ↔ Avoid n ∧ Limited (sigma 1 (product n)) := by
  have hn : 7<n := by omega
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
    refine ⟨ok,4*n-2,?_⟩
    rw [mult hn,ThabitDyadicProducts.sigma_prime (p:=tripleAt n 0) triple.1,ThabitDyadicProducts.sigma_prime (p:=tripleAt n 1) triple.2.1,ThabitDyadicProducts.sigma_prime (p:=tripleAt n 2) triple.2.2]
    change (3*2^(n-1)-1+1)*(3*2^n-1+1)*(9*2^(2*n-1)-1+1) ∣ _
    rw [Nat.sub_add_cancel (by positivity : 0<3*2^(n-1)),Nat.sub_add_cancel (by positivity : 0<3*2^n),Nat.sub_add_cancel (by positivity : 0<9*2^(2*n-1))]
    have eq : (3*2^(n-1))*(3*2^n)*(9*2^(2*n-1))=2^(4*n-2)*3^4 := by
      rw [show 4*n-2=(n-1+n)+(2*n-1) by omega,pow_add,pow_add]; ring
    rw [eq]; exact bounded_power _ 4 53715833 (by decide)
  · rintro ⟨ok,t,dv⟩
    rw [mult hn] at dv
    have restrict {x : ℕ} (d : x ∣ product n) : ∀ p∈small, ¬p∣x := fun p mp h => ok p mp (h.trans d)
    have part {x : ℕ} (d : x ∣ sigma 1 (tripleAt n 0)*sigma 1 (tripleAt n 1)*sigma 1 (tripleAt n 2)) : Limited x := ⟨t,d.trans dv⟩
    exact ⟨single (Or.inl rfl) (by omega) (restrict (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) (part (dvd_mul_of_dvd_left (dvd_mul_right ..) _)),
      single (Or.inl rfl) (by omega) (restrict (dvd_mul_of_dvd_left (dvd_mul_left ..) _)) (part (dvd_mul_of_dvd_left (dvd_mul_left ..) _)),
      single (Or.inr rfl) (by omega) (restrict (dvd_mul_left ..)) (part (dvd_mul_left ..))⟩

theorem existence_iff : (∃ n>7, Triple n) ↔ ∃ n≥162400, Avoid n ∧ Limited (sigma 1 (product n)) := by
  constructor
  · rintro ⟨n,hn,hp⟩
    have bound := ThabitPrefix162399.witness_gt_162399 hn hp
    exact ⟨n,bound,(criterion (by omega)).mp hp⟩
  · rintro ⟨n,lo,h⟩; exact ⟨n,by omega,(criterion (by omega)).mpr h⟩

#print axioms criterion
#print axioms existence_iff
end ThabitUnboundedSmoothCriterion
