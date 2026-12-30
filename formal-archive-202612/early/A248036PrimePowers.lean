import OMAReductions.R_oeis_a248036_R1

/-! On unit witnesses and prime powers for Sun's OEIS A248036, with σ equal
to the sum of divisors as in the upstream Lean statement and OEIS examples. -/

namespace A248036PrimePowers

private abbrev σ := ArithmeticFunction.sigma 1

def Witness (n m : ℕ) : Prop := 0 < m ∧ m+n ∣ σ m ^ 2 + σ n ^ 2

private theorem sigma_square {p : ℕ} (hp : p.Prime) :
    σ (p^2) = 1 + p + p^2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

theorem prime_square {p : ℕ} (hp : p.Prime) : Witness (p^2) 1 := by
  refine ⟨by decide, p^2+2*p+2, ?_⟩
  rw [sigma_square hp,ArithmeticFunction.sigma_one]
  ring

private theorem integer_bound (p x s m v : ℤ) (hg : (p-1)*s = p*x-1)
    (h : m+x ∣ v^2+s^2) : m+x ∣ (p*m+1)^2+((p-1)*v)^2 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨(p-1)^2*k - (p^2*(x-m)-2*p), ?_⟩
  calc
    _ = ((p-1)*v)^2 + ((p-1)*s)^2 - (m+x)*(p^2*(x-m)-2*p) := by rw [hg]; ring
    _ = (p-1)^2*(v^2+s^2) - (m+x)*(p^2*(x-m)-2*p) := by ring
    _ = _ := by rw [hk]; ring

/-- For fixed m and p, the right side does not depend on the exponent. -/
theorem prime_power_obstruction {p a m : ℕ} (hp : p.Prime) (h : Witness (p^a) m) :
    m+p^a ∣ (p*m+1)^2+((p-1)*σ m)^2 := by
  have hg : ((p:ℤ)-1)*(σ (p^a):ℤ) = (p:ℤ)*(p:ℤ)^a-1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    rw [mul_comm,geom_sum_mul,pow_succ']
  have hd : (m:ℤ)+(p:ℤ)^a ∣ (σ m:ℤ)^2+(σ (p^a):ℤ)^2 := by exact_mod_cast h.2
  have z := integer_bound (p:ℤ) ((p:ℤ)^a) (σ (p^a)) m (σ m) hg hd
  have hp1 : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show (m:ℤ)+(p:ℤ)^a ∣ ((p:ℤ)*m+1)^2+(((p-1:ℕ):ℤ)*(σ m:ℤ))^2 by
    simpa [Nat.cast_sub hp1] using z)

theorem prime_power_unit_iff {p a : ℕ} (hp : p.Prime) :
    Witness (p^a) 1 ↔ a=0 ∨ a=2 := by
  constructor
  · intro h
    by_cases h0 : a=0
    · exact Or.inl h0
    by_cases h2 : a=2
    · exact Or.inr h2
    exfalso
    have hp2 := hp.two_le
    by_cases h1 : a=1
    · subst a
      have hs : σ (p^1) = 1+p := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
        simp [Finset.sum_range_succ]
      have hd := h.2
      rw [hs,ArithmeticFunction.sigma_one,pow_one] at hd
      have hr : 1+p ∣ (1+p)^2 := dvd_pow_self _ (by decide)
      have hone : 1+p ∣ 1 := (Nat.dvd_add_left hr).mp (by simpa using hd)
      have := Nat.le_of_dvd (by decide : 0 < 1) hone
      omega
    have h3 : 3 ≤ a := by omega
    have hdiv := prime_power_obstruction hp h
    rw [ArithmeticFunction.sigma_one,mul_one,mul_one] at hdiv
    have hiden : (p+1)^2+(p-1)^2 = 2*(p^2+1) := by
      have hsucc : p-1+1=p := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) hsucc, congrArg (fun z : ℕ => z*p) hsucc]
    rw [hiden] at hdiv
    have bound := Nat.le_of_dvd (by positivity : 0 < 2*(p^2+1)) hdiv
    by_cases hp' : p=2
    · subst p
      by_cases ha : a=3
      · subst a
        norm_num at hdiv
      · have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ a by omega)
        norm_num at h4 bound
        omega
    · have p3 : 3 ≤ p := by omega
      have pow3 := Nat.pow_le_pow_right (by omega : 0 < p) h3
      nlinarith [Nat.mul_le_mul_right (p^2) p3, Nat.mul_le_mul p3 p3]
  · rintro (rfl|rfl)
    · norm_num [Witness,σ]
    · exact prime_square hp

/-- Coprime dilation of a witness. In particular d witnesses d*p² whenever
d divides σ(d)^2, d is positive and p does not divide d. -/
theorem scale {n m d : ℕ} (h : Witness n m) (hd : 0<d) (hs : d ∣ σ d^2)
    (hn : d.Coprime n) (hm : d.Coprime m) : Witness (d*n) (d*m) := by
  refine ⟨Nat.mul_pos hd h.1, ?_⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hn,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm,←Nat.mul_add]
  convert! Nat.mul_dvd_mul hs h.2 using 1
  ring

theorem scaled_square {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (hs : d ∣ σ d^2) (hc : d.Coprime p) : Witness (d*p^2) d := by
  simpa using scale (prime_square hp) hd hs (hc.pow_right 2) (Nat.coprime_one_right d)

/-- A computable exclusion using only p, the exponent and an upper bound
on the proposed witness. -/
theorem bounded_witness {p a m M : ℕ} (hp : p.Prime) (h : Witness (p^a) m)
    (hm : m ≤ M) : p^a ≤ (p*M+1)^2 + ((p-1)*M^2)^2 := by
  have hs : σ m ≤ M^2 :=
    (ArithmeticFunction.sigma_le_pow_succ 1 m).trans (Nat.pow_le_pow_left hm 2)
  have hd := prime_power_obstruction hp h
  calc
    p^a ≤ m+p^a := by omega
    _ ≤ (p*m+1)^2+((p-1)*σ m)^2 := Nat.le_of_dvd (by positivity) hd
    _ ≤ _ := by gcongr

/-- A bounded collection of possible witnesses eventually misses all powers
of any fixed prime, independently of whether the global conjecture holds. -/
theorem witnesses_escape {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∃ A : ℕ, ∀ a ≥ A, ∀ m ≤ M, ¬Witness (p^a) m := by
  have grows (k : ℕ) : k ≤ p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hdouble := Nat.mul_le_mul_left (p^k) hp.two_le
      have hpos := pow_pos hp.pos k
      omega
  refine ⟨(p*M+1)^2+((p-1)*M^2)^2+1,fun a ha m hm h => ?_⟩
  have hb := bounded_witness hp h hm
  have hg := grows a
  omega

theorem tail_unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 900 < n ∧ (∃ m : ℕ, Witness n m) := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max (B+1) 901)
  have hB := (Nat.le_max_left (B+1) 901).trans hl
  have h900 := (Nat.le_max_right (B+1) 901).trans hl
  have hpow : p ≤ p^2 := by nlinarith [hp.two_le,Nat.mul_le_mul_left p hp.one_lt.le]
  exact ⟨p^2,by omega,by omega,1,prime_square hp⟩

end A248036PrimePowers

#print axioms A248036PrimePowers.prime_square
#print axioms A248036PrimePowers.prime_power_obstruction
#print axioms A248036PrimePowers.prime_power_unit_iff
#print axioms A248036PrimePowers.scale
#print axioms A248036PrimePowers.scaled_square
#print axioms A248036PrimePowers.bounded_witness
#print axioms A248036PrimePowers.witnesses_escape
#print axioms A248036PrimePowers.tail_unbounded
