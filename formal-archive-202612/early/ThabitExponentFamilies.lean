import ThabitDeterministicLucas

/-! Periodic divisor obstructions when the exponent plus one is a multiple of a power of two. -/
namespace ThabitExponentFamilies
open ThabitNumber (thabitNumber)

private abbrev Triple (n : ℕ) := (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
    (9*2^(2*n-1)-1).Prime

private theorem scaled {c d t b r : ℕ} (hbase : c*2^b ≡ r [MOD d])
    (hstep : r*2^t ≡ r [MOD d]) (k : ℕ) : c*2^(t*k+b) ≡ r [MOD d] := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [show t*(k+1)+b=(t*k+b)+t by ring,pow_add,←Nat.mul_assoc]
    exact (ih.mul_right (2^t)).trans hstep

private theorem member_composite {e L b d : ℕ} (he : 7≤e) (hd : 1<d) (hsmall : d≤61)
    (hper : 2^L ≡ 1 [MOD d]) (hkey : 3*2^b ≡ 1 [MOD d]) (hres : e%L=b) :
    ¬(thabitNumber e).Prime := by
  have hpow : 2^e ≡ 2^(e%L) [MOD d] := by
    conv_lhs => rw [←Nat.mod_add_div e L,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using ((hper.pow (e/L)).mul_left (2^(e%L)))
  rw [hres] at hpow
  have hlt : 2^7 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) he
  apply Nat.not_prime_of_dvd_of_lt (((hpow.mul_left 3).trans hkey).symm.dvd') hd
  omega

/-- If `c ≡ 3 mod 9` and `m > 0`, the candidate exponent `c*2^m-1` is
excluded by 19 for odd `m` and 37 for even `m`. -/
theorem three_mod_nine {n c m : ℕ} (hn : 7<n) (hm : 0 < m) (hc : c%9=3)
    (hshape : n+1=c*2^m) : ¬ Triple n := by
  intro hp
  by_cases ho : m%2=1
  · have hbase : c*2^1 ≡ 6 [MOD 18] := by change (c*2)%18=6; omega
    have h := scaled (t:=2) hbase (by decide) (m/2)
    rw [show 2*(m/2)+1=m by omega,←hshape] at h
    change (n+1)%18=6 at h
    exact member_composite (d:=19) (L:=18) (b:=5) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by omega) hp.2.1
  · have hbase : c*2^2 ≡ 12 [MOD 36] := by change (c*4)%36=12; omega
    have h := scaled (t:=2) hbase (by decide) ((m-2)/2)
    rw [show 2*((m-2)/2)+2=m by omega,←hshape] at h
    change (n+1)%36=12 at h
    exact member_composite (d:=37) (L:=36) (b:=10) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by omega) hp.1

/-- If `c ≡ 7 mod 15`, all candidate exponents `c*2^m-1` above seven
are covered by the three divisors 7, 11 and 61. -/
theorem seven_mod_fifteen {n c m : ℕ} (hn : 7<n) (hc : c%15=7)
    (hshape : n+1=c*2^m) : ¬ Triple n := by
  intro hp
  by_cases he : m%2=0
  · have hbase : c*2^0 ≡ 1 [MOD 3] := by change (c*1)%3=1; omega
    have h := scaled (t:=2) hbase (by decide) (m/2)
    rw [show 2*(m/2)+0=m by omega,←hshape] at h
    change (n+1)%3=1 at h
    have d := ThabitLucas.seven_dvd (n:=n) (by omega) (by omega)
    have hlt : 2^1 ≤ (2:ℕ)^(2*n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.not_prime_of_dvd_of_lt d (by decide) (by unfold ThabitLucas.third; omega) hp.2.2
  · by_cases h1 : m%4=1
    · have hbase : c*2^1 ≡ 4 [MOD 10] := by change (c*2)%10=4; omega
      have h := scaled (t:=4) hbase (by decide) (m/4)
      rw [show 4*(m/4)+1=m by omega,←hshape] at h
      change (n+1)%10=4 at h
      exact member_composite (d:=11) (L:=10) (b:=2) (by omega) (by decide) (by decide)
        (by decide) (by decide) (by omega) hp.1
    · have hbase : c*2^3 ≡ 56 [MOD 60] := by change (c*8)%60=56; omega
      have h := scaled (t:=4) hbase (by decide) (m/4)
      rw [show 4*(m/4)+3=m by omega,←hshape] at h
      change (n+1)%60=56 at h
      exact member_composite (d:=61) (L:=60) (b:=54) (by omega) (by decide) (by decide)
        (by decide) (by decide) (by omega) hp.1

/-- A candidate with `12 ∣ n+1` must in fact have `36 ∣ n+1`. -/
theorem thirtysix_dvd {n : ℕ} (hn : 7<n) (hp : Triple n) (h : 12 ∣ n+1) : 36 ∣ n+1 := by
  by_contra hn36
  by_cases ho : (n+1)%36=12
  · exact member_composite (d:=37) (L:=36) (b:=10) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by omega) hp.1
  · exact member_composite (d:=19) (L:=18) (b:=5) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by omega) hp.2.1

/-- If `4 ∣ n+1` and its odd part is coprime to 15, only two residues
for `n+1` remain modulo 15. -/
theorem unit_residues {n : ℕ} (hn : 7<n) (hp : Triple n) (h4 : 4 ∣ n+1)
    (h3 : ¬3 ∣ n+1) (h5 : ¬5 ∣ n+1) : (n+1)%15=2 ∨ (n+1)%15=8 := by
  by_contra! h
  by_cases h0 : n%3=0
  · have d := ThabitLucas.seven_dvd (n:=n) (by omega) h0
    have hlt : 2^1 ≤ (2:ℕ)^(2*n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.not_prime_of_dvd_of_lt d (by decide) (by unfold ThabitLucas.third; omega) hp.2.2
  · by_cases h1 : (n-1)%10=2
    · exact member_composite (d:=11) (L:=10) (b:=2) (by omega) (by decide) (by decide)
        (by decide) (by decide) h1 hp.1
    · have hm : (n-1)%60=54 := by
        have t := Nat.mod_lt n (by decide : 0<60)
        generalize he : n%60=u at t
        interval_cases u <;> omega
      exact member_composite (d:=61) (L:=60) (b:=54) (by omega) (by decide) (by decide)
        (by decide) (by decide) hm hp.1

/-- In particular, the exponent of a new triple cannot itself be a Thabit number. -/
theorem exponent_not_thabit {n : ℕ} (hn : 7<n) (hp : Triple n) (m : ℕ) : n≠thabitNumber m := by
  intro eq
  by_cases hm : m=0
  · simp [hm,thabitNumber] at eq; omega
  · apply three_mod_nine hn (c:=3) (m:=m) (by omega) (by decide) _ hp
    rw [eq]; unfold thabitNumber; have := Nat.two_pow_pos m; omega

#print axioms thirtysix_dvd
#print axioms unit_residues
#print axioms three_mod_nine
#print axioms seven_mod_fifteen
#print axioms exponent_not_thabit
end ThabitExponentFamilies
