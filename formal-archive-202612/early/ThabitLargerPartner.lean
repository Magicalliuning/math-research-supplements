import ThabitAmicableConverse

/-! A Thābit third entry is prime exactly when its scaled multiple is deficient.
A smaller amicable partner for that multiple is consequently unique and has the prescribed form. -/
namespace ThabitLargerPartner
open ArithmeticFunction
open ThabitAmicableConverse (left right)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)

private theorem proper_sum_bound {r : ℕ} (hr : 1<r) (comp : ¬ r.Prime)
    (nonsquare : ∀ x : ℕ, x*x≠r) : ∃ d u, d*u=r ∧ r+d+u ≤ sigma 1 r := by
  obtain ⟨d,u,dr,ur,eq⟩ := (Nat.not_prime_iff_exists_mul_eq hr).mp comp
  have ne : d≠u := by rintro rfl; exact nonsquare d eq
  have ds := Nat.mem_properDivisors.mpr ⟨eq ▸ dvd_mul_right d u,dr⟩
  have us := Nat.mem_properDivisors.mpr ⟨eq ▸ dvd_mul_left u d,ur⟩
  have subset : ({d,u} : Finset ℕ) ⊆ r.properDivisors := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ds
    · exact us
  have le := Finset.sum_le_sum_of_subset (f:=id) subset
  simp [ne] at le
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨d,u,eq,by omega⟩

private theorem gap {d u S r : ℕ} (pos : 0<r) (eq : d*u=r) (bound : r<4*S^2) : r<S*(d+u) := by
  have arith : 4*(d*u)≤(d+u)^2 := by
    zify; nlinarith [sq_nonneg ((d:ℤ)-u)]
  rw [eq] at arith
  have strict := Nat.mul_lt_mul_of_pos_right bound pos
  have weak := Nat.mul_le_mul_left (S^2) arith
  by_contra! no
  have rev := Nat.pow_le_pow_left no 2
  nlinarith only [strict,weak,rev]

theorem abundant_of_composite {n : ℕ} (hn : 2≤n) (comp : ¬(tripleAt n 2).Prime) :
    2*right n<sigma 1 (right n) := by
  let r := tripleAt n 2
  let M := (2:ℕ)^n
  let S := sigma 1 M
  have lo : 4≤M := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
  have pos := Nat.two_pow_pos (2*n-1)
  have big : 1<r := by change 1<9*2^(2*n-1)-1; omega
  have d4 : 4∣9*2^(2*n-1) := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 2≤2*n-1)) _
  have rem : r%4=3 := by change (9*2^(2*n-1)-1)%4=3; omega
  have nonsq (x : ℕ) : x*x≠r := by
    intro eq; have h := (Nat.mod_modEq x 4).mul (Nat.mod_modEq x 4)
    change (x%4*(x%4))%4=(x*x)%4 at h; rw [eq,rem] at h
    have limit := Nat.mod_lt x (by decide : 0<4)
    generalize x%4=t at h limit; interval_cases t <;> norm_num at h
  have odd : Odd r := Nat.odd_iff.mpr (by omega)
  have sp : S+1=2*M := by
    dsimp [S,M]; rw [sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq le_rfl,pow_succ]
    have := Nat.two_pow_pos n; omega
  have shape : 2*(r+1)=9*M^2 := by
    change 2*(9*2^(2*n-1)-1+1)=9*(2^n)^2
    rw [Nat.sub_add_cancel (by omega),←pow_mul,show n*2=(2*n-1)+1 by omega,pow_succ];ring
  have sq := Nat.pow_le_pow_left (by omega : 3*M≤2*S) 2
  have bound : r<4*S^2 := by nlinarith only [shape,sq]
  obtain ⟨d,u,eq,le⟩ := proper_sum_bound big comp nonsq
  have excess := gap (by omega : 0<r) eq bound
  have scaled := Nat.mul_le_mul_left S le
  have ident : S*r+r=2*M*r := by rw [←sp,add_mul,one_mul]
  change 2*(M*r)<sigma 1 (M*r)
  rw [isMultiplicative_sigma.map_mul_of_coprime (odd.coprime_two_left.pow_left n)]
  change 2*(M*r)<S*sigma 1 r
  nlinarith only [scaled,excess,ident]

theorem third_prime_iff_deficient {n : ℕ} (hn : 2≤n) :
    (tripleAt n 2).Prime ↔ sigma 1 (right n)<2*right n := by
  obtain ⟨_,b,lt⟩ := ThabitAmicableConverse.directional hn
  constructor
  · intro hp; rw [b.mpr hp]; omega
  · intro h; by_contra hp; have := abundant_of_composite hn hp; omega

/-- A search of the larger entries alone suffices, even without a factorization of the partner. -/
theorem smaller_partner_iff {n : ℕ} (hn : 2≤n) :
    (∃ a<right n, IsAmicable a (right n)) ↔ Triple n := by
  obtain ⟨_,b,lt⟩ := ThabitAmicableConverse.directional hn
  constructor
  · rintro ⟨a,small,am⟩
    have h := am
    rw [isAmicable_iff] at h
    have hr := (third_prime_iff_deficient hn).mpr (by omega)
    have id := b.mpr hr
    have same : a=left n := by omega
    exact (ThabitAmicableConverse.amicable_iff hn).mp (same ▸ am)
  · intro hp; exact ⟨_,lt,(ThabitAmicableConverse.amicable_iff hn).mpr hp⟩

#print axioms abundant_of_composite
#print axioms third_prime_iff_deficient
#print axioms smaller_partner_iff
end ThabitLargerPartner
