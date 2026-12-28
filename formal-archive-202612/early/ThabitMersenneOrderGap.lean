import ThabitSmoothCompleteEscape
import ThabitThirdPeriodGrowth

/-! When the divisor sum has only primes 2 and 3, the first shared Mersenne
factor occurs either by index 2n or at a quadratic distance. -/
namespace ThabitMersenneOrderGap
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)
open ThabitSmoothCompleteEscape (Clear)
open ThabitSmoothDivisorSums (Smooth)
open ArithmeticFunction

def collision (n j : ℕ) : Prop := ∃ p, p.Prime ∧ p ∣ product n ∧ 2^j ≡ 1 [MOD p]

private theorem from_divisor {n j M : ℕ} (large : 1 < M) (d : M ∣ product n) (ret : 2^j ≡ 1 [MOD M]) : collision n j :=
  ⟨M.minFac,Nat.minFac_prime large.ne',(Nat.minFac_dvd M).trans d,ret.of_dvd (Nat.minFac_dvd M)⟩

private theorem linear_return {m j : ℕ} (per : ThabitEarlierDivisors.period m ∣ j) : 2^j≡1 [MOD thabitNumber m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (orderOf_dvd_iff_pow_eq_one.mp per : (2:ZMod (thabitNumber m))^j=1)

private theorem short_of_unclear {n : ℕ} (hn : 7 < n) (miss : ¬ Clear n) : ∃ j, 0 < j ∧ j ≤ 2*n ∧ collision n j := by
  by_cases lin : ∃ m, ThabitSieveCount.DivisorHit m n
  · obtain ⟨m,pos,less,hit⟩ := lin
    let t := n-m
    have idx : m+t=n := by dsimp [t]; omega
    have c := ThabitEarlierDivisors.collisions m (t:=t) (by dsimp [t]; omega)
    dsimp only at c
    rw [idx] at c
    have big : 1 < thabitNumber m := by unfold thabitNumber; have := Nat.two_pow_pos m; omega
    have bound : 2 ≤ t ∧ t ≤ n := by dsimp [t]; omega
    rcases hit with h|h|h
    · exact ⟨t-1,by omega,by omega,from_divisor big (ThabitPrimeIndexTransport.product_dvd 0 h) (linear_return (c.1.mp h))⟩
    · exact ⟨t,by omega,by omega,from_divisor big (ThabitPrimeIndexTransport.product_dvd 1 h) (linear_return (c.2.1.mp h))⟩
    · exact ⟨2*t-1,by omega,by omega,from_divisor big (ThabitPrimeIndexTransport.product_dvd 2 h) (linear_return (c.2.2.mp h))⟩
  by_cases sev : 7 ∣ third n
  · exact ⟨3,by decide,by omega,from_divisor (by decide : 1 < 7) (ThabitPrimeIndexTransport.product_dvd 2 sev) (by decide)⟩
  by_cases tri : ∃ m, 0 < m ∧ m < n ∧ third m ∣ third n
  · obtain ⟨m,pos,lt,h⟩ := tri
    have eq := (ThabitThirdSeedPeriods.class_iff pos (by omega)).mp h
    have per := (Nat.modEq_iff_dvd' lt.le).mp eq.symm
    have z : (4:ZMod (third m))^(n-m)=1 := orderOf_dvd_iff_pow_eq_one.mp per
    have ret : 2^(2*(n-m)) ≡ 1 [MOD third m] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,show (2:ZMod (third m))^2=4 by norm_num] using z
    exact ⟨2*(n-m),by omega,by omega,from_divisor (by unfold third; have := Nat.two_pow_pos (2*m-1); omega) (ThabitPrimeIndexTransport.product_dvd 2 h) ret⟩
  exact (miss ⟨fun m h => lin ⟨m,h⟩,sev,fun m h l d => tri ⟨m,h,l,d⟩⟩).elim

theorem large_of_triple {n j : ℕ} (hn : 73 ≤ n) (hp : Triple n) (pos : 0 < j) (c : collision n j) : (n-1)^2 ≤ 2*j := by
  obtain ⟨p,prime,dv,ret⟩ := c
  change p ∣ (thabitNumber (n-1)*thabitNumber n)*third n at dv
  have bound {e : ℕ} (ep : 0 < e) (le : n-1 ≤ e) (r : 2^j≡1 [MOD thabitNumber e]) : (n-1)^2 ≤ 2*j := by
    have per := ThabitPeriodBound.period_lower_bound ep pos r
    have x := Nat.mul_le_mul_left e (show e ≤ 2*(e/2+1) by omega)
    have y := Nat.mul_le_mul le le
    nlinarith only [per,x,y]
  rcases prime.dvd_mul.mp dv with a|b
  · rcases prime.dvd_mul.mp a with a|a
    · rw [(Nat.prime_dvd_prime_iff_eq prime hp.1).mp a] at ret
      exact bound (by omega) le_rfl ret
    · rw [(Nat.prime_dvd_prime_iff_eq prime hp.2.1).mp a] at ret
      exact bound (by omega) (by omega) ret
  · rw [(Nat.prime_dvd_prime_iff_eq prime hp.2.2).mp b] at ret
    have high := ThabitThirdPeriodGrowth.period_two hn pos ret
    have sq := Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 1)
    nlinarith only [high,sq,Nat.zero_le n,Nat.zero_le (n*n)]

theorem short_of_smooth_composite {n : ℕ} (hn : 73 ≤ n) (smooth : Smooth (sigma 1 (product n))) (miss : ¬Triple n) :
    ∃ j, 0 < j ∧ j ≤ 2*n ∧ collision n j :=
  short_of_unclear (by omega) (fun c => miss ((ThabitSmoothCompleteEscape.pointwise (by omega) c).mpr smooth))

theorem criterion {n : ℕ} (hn : 73 ≤ n) : Triple n ↔ Smooth (sigma 1 (product n)) ∧ ∀ j, 0 < j → j ≤ 2*n → ¬collision n j := by
  constructor
  · intro h
    have clear := ThabitSmoothCompleteEscape.clear_of_triple (by omega) h
    refine ⟨(ThabitSmoothCompleteEscape.pointwise (by omega) clear).mp h,?_⟩
    intro j pos small collision
    have b := large_of_triple hn h pos collision
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 73+k-1=72+k by omega] at b
    nlinarith only [b,small,Nat.zero_le k,Nat.zero_le (k*k)]
  · rintro ⟨s,h⟩; by_contra miss
    obtain ⟨j,pos,le,c⟩ := short_of_smooth_composite hn s miss
    exact h j pos le c

#print axioms large_of_triple
#print axioms short_of_smooth_composite
#print axioms criterion
end ThabitMersenneOrderGap
