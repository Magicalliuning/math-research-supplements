import ThabitPrimeSieve

/-! Simultaneous escape from the divisors of `2^(j*(n+1)) - 1` for bounded `j`. -/

namespace ThabitCyclotomicEscape

open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

/-- Eliminate `x` after raising a congruence to a multiple of its order. -/
private theorem eliminate_power {d a b x j : ℕ}
    (hab : a * x ≡ b [MOD d]) (hx : x ^ j ≡ 1 [MOD d]) : a ^ j ≡ b ^ j [MOD d] := by
  calc
    a ^ j ≡ a ^ j * x ^ j [MOD d] := by simpa only [mul_one] using hx.symm.mul_left (a ^ j)
    _ = (a * x) ^ j := (mul_pow ..).symm
    _ ≡ b ^ j [MOD d] := hab.pow j

/-- A common prime divides one of three explicit differences depending only on `j`. -/
private theorem common_prime_dvd_difference {n j ℓ : ℕ} (hn : 2 ≤ n) (hℓ : ℓ.Prime)
    (ht : ℓ ∣ thabitNumber (n - 1) * thabitNumber n * third n)
    (hc : ℓ ∣ 2 ^ (j * (n + 1)) - 1) :
    ℓ ∣ 4 ^ j - 3 ^ j ∨ ℓ ∣ 3 ^ j - 2 ^ j ∨ ℓ ∣ 9 ^ j - 8 ^ j := by
  let x : ℕ := 2 ^ (n + 1)
  have hx : x ^ j ≡ 1 [MOD ℓ] := by
    have h := (Nat.modEq_iff_dvd' (Nat.two_pow_pos (j * (n + 1)))).2 hc
    simpa only [x, ← pow_mul, Nat.mul_comm (n + 1) j] using h.symm
  have base {a : ℕ} (ha : 0 < a) (hd : ℓ ∣ a - 1) : a ≡ 1 [MOD ℓ] :=
    ((Nat.modEq_iff_dvd' ha).2 hd).symm
  rcases (hℓ.dvd_mul.mp ht) with hpq | hr
  · rcases (hℓ.dvd_mul.mp hpq) with hp | hq
    · have hx4 : x = 2 ^ (n - 1) * 4 := by
        dsimp [x]; rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; rfl
      have h : 3 * x ≡ 4 [MOD ℓ] := by
        rw [hx4, ← Nat.mul_assoc]
        simpa only [one_mul] using
          (base (a := 3 * 2 ^ (n - 1)) (by positivity) hp).mul_right 4
      exact Or.inl (eliminate_power h hx).dvd'
    · have h : 3 * x ≡ 2 [MOD ℓ] := by
        change 3 * 2 ^ (n + 1) ≡ 2 [MOD ℓ]
        rw [pow_succ, ← Nat.mul_assoc]
        simpa only [one_mul] using (base (a := 3 * 2 ^ n) (by positivity) hq).mul_right 2
      exact Or.inr (Or.inl (eliminate_power h hx).symm.dvd')
  · have hx8 : x ^ 2 = 2 ^ (2 * n - 1) * 8 := by
      dsimp [x]; rw [← pow_mul, show (n + 1) * 2 = (2 * n - 1) + 3 by omega, pow_add]; rfl
    have h : 9 * x ^ 2 ≡ 8 [MOD ℓ] := by
      rw [hx8, ← Nat.mul_assoc]
      simpa only [one_mul] using
        (base (a := 9 * 2 ^ (2 * n - 1)) (by positivity) hr).mul_right 8
    have hx2 : (x ^ 2) ^ j ≡ 1 [MOD ℓ] := by
      simpa only [← pow_mul, Nat.mul_comm 2 j, one_pow] using hx.pow 2
    exact Or.inr (Or.inr (eliminate_power h hx2).symm.dvd')

/-- For `j = 1` all three differences are one, at every index `n ≥ 2`. -/
theorem coprime_first_multiplier {n : ℕ} (hn : 2 ≤ n) :
    Nat.Coprime (thabitNumber (n - 1) * thabitNumber n * third n) (2 ^ (n + 1) - 1) := by
  apply Nat.coprime_of_dvd
  intro ℓ hℓ ht hc
  have h := common_prime_dvd_difference (j := 1) hn hℓ ht (by simpa only [one_mul] using hc)
  have hd : ℓ ∣ 1 := by rcases h with h | h | h <;> exact h
  exact hℓ.not_dvd_one hd

/-- One index above both lower bounds escapes every multiplier in `[1,J]` simultaneously. -/
theorem bounded_multiplier_escape (J N : ℕ) :
    ∃ n > N, 7 < n ∧ ∀ j ∈ Finset.Icc 1 J,
      Nat.Coprime (thabitNumber (n - 1) * thabitNumber n * third n)
        (2 ^ (j * (n + 1)) - 1) := by
  obtain ⟨n, hnN, hn, havoid⟩ := ThabitPrimeSieve.escape (9 ^ J) N
  refine ⟨n, hnN, hn, ?_⟩
  intro j hj
  obtain ⟨hjpos, hjJ⟩ := Finset.mem_Icc.mp hj
  apply Nat.coprime_of_dvd
  intro ℓ hℓ ht hc
  have bound {a b : ℕ} (hab : b < a) (ha : a ≤ 9) (hd : ℓ ∣ a ^ j - b ^ j) : ℓ ≤ 9 ^ J :=
    calc
      ℓ ≤ a ^ j - b ^ j := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by omega))) hd
      _ ≤ a ^ j := Nat.sub_le _ _
      _ ≤ 9 ^ j := Nat.pow_le_pow_left ha j
      _ ≤ 9 ^ J := Nat.pow_le_pow_right (by decide) hjJ
  have hcut : ℓ ≤ 9 ^ J := by
    rcases common_prime_dvd_difference (by omega) hℓ ht hc with hd | hd | hd
    all_goals exact bound (by decide) (by decide) hd
  obtain ⟨hp, hq, hr⟩ := havoid ℓ hcut hℓ
  rcases hℓ.dvd_mul.mp ht with hpq | hrd
  · exact (hℓ.dvd_mul.mp hpq).elim hp hq
  · exact hr hrd

#print axioms bounded_multiplier_escape
#print axioms coprime_first_multiplier

end ThabitCyclotomicEscape
