import ThabitDeterministicLucas

/-! Continuous exclusion through 2048 and exact primality at five two-prime exponents. -/

namespace ThabitLucas
open ThabitNumber (thabitNumber)

/-- Group trial divisors so that one gcd tests several at once. The last group includes
the factor `12694590781` of the first member at `n = 391`. -/
private def divisorPools : List ℕ := [
  5 * 23 * 13 * 11 * 29 * 47 * 37 * 19,
  61 * 53 * 71 * 67 * 431 * 577 * 59 * 101,
  167 * 193 * 313 * 1153 * 83 * 107 * 131 * 181,
  79 * 103 * 163 * 179 * 307 * 359 * 383 * 421,
  479 * 25309 * 137 * 197 * 211 * 263 * 419 * 439,
  463 * 499 * 547 * 701 * 827 * 859 * 887 * 947,
  983 * 1019 * 1031 * 1123 * 1697 * 1747 * 2131 * 2141,
  2179 * 2477 * 2957 * 3001 * 3607 * 12694590781]

private def passesGcd (v d : ℕ) : Bool :=
  let g := v.gcd d
  g == 1 || g == v

private theorem passesGcd_of_prime {v : ℕ} (hv : v.Prime) (d : ℕ) : passesGcd v d := by
  rcases (Nat.dvd_prime hv).mp (Nat.gcd_dvd_left v d) with h | h <;> simp [passesGcd, h]

/-- Compute each doubling on natural representatives, reducing after every square. -/
private def doubleResidue (d u : ℕ) : ℕ → ℕ
  | 0 => u
  | j + 1 => ((doubleResidue d u j) ^ 2 + (d - 2)) % d

private theorem cast_doubleResidue {d : ℕ} (hd : 2 ≤ d) (u j : ℕ) :
    (doubleResidue d u j : ZMod d) = doubleTrace j (u : ZMod d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [doubleResidue, doubleTrace, ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow,
      Nat.cast_sub hd, ZMod.natCast_self, Nat.cast_ofNat, ih]
    ring

private def residue (n : ℕ) : ℕ :=
  let u := tripleTrace (tripleTrace (seed n : ZMod (third n)))
  doubleResidue (third n) u.val (2 * n - 1 - 2)

private def possible (n : ℕ) : Bool :=
  let p := thabitNumber (n - 1)
  let q := thabitNumber n
  let r := third n
  decide (n % 3 ≠ 0) &&
    (divisorPools.all fun d => passesGcd p d && passesGcd q d && passesGcd r d) &&
    decide (residue n % r = 0)

private theorem possible_of_primes {n : ℕ} (hn : 7 < n) (hp : (thabitNumber (n - 1)).Prime)
    (hq : (thabitNumber n).Prime) (hr : (third n).Prime) : possible n := by
  have hlt : 7 < third n := by
    have hpow := Nat.two_pow_pos (2 * n - 1)
    unfold third
    omega
  have h3 : n % 3 ≠ 0 := fun h =>
    Nat.not_prime_of_dvd_of_lt (seven_dvd (by omega) h) (by decide) hlt hr
  obtain ⟨ha, hb⟩ := seed_characters hn h3
  have htrace := zero_of_prime hr rfl (by omega : 2 ≤ 2 * n - 1) ha hb
  let : NeZero (third n) := ⟨hr.ne_zero⟩
  have hres : (residue n : ZMod (third n)) = 0 := by
    unfold residue
    rw [cast_doubleResidue (by omega), ZMod.natCast_zmod_val]
    exact htrace
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨h3, fun d _ => ⟨⟨passesGcd_of_prime hp d, passesGcd_of_prime hq d⟩,
    passesGcd_of_prime hr d⟩⟩, Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hres)⟩

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 32000 in
private theorem prefix_checked :
    ((List.range 2041).all fun i => !(possible (i + 8))) = true := by decide +kernel

/-- Every witness to the original three-prime question above seven exceeds `2048`. -/
theorem witness_gt_2048 {n : ℕ} (hn : 7 < n)
    (h : (thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) : 2048 < n := by
  by_contra! hmax
  have hc := List.all_eq_true.mp prefix_checked (n - 8) (List.mem_range.mpr (by omega))
  simp [show n - 8 + 8 = n by omega, possible_of_primes hn h.1 h.2.1 h.2.2] at hc

end ThabitLucas

namespace ThabitLucas
open ThabitNumber (thabitNumber)

private def firstZero (e : ℕ) : Bool := decide (traceTest e (firstSeed e : ZMod (thabitNumber e)) = 0)
private def thirdZero (n : ℕ) : Bool := decide (traceTest (2*n-1) (seed n : ZMod (third n)) = 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    (firstZero 7 && !firstZero 8 && thirdZero 8) = true ∧
    ([11,55,391,470].all fun n => !firstZero (n-1) && firstZero n && thirdZero n && decide (n%3≠0)) = true := by
  decide +kernel

/-- At eight, the first and third numbers are prime. For the other four listed overlaps,
the second and third numbers are prime. In each case the remaining number is composite. -/
theorem five_two_prime_cases :
    ((thabitNumber 7).Prime ∧ ¬ (thabitNumber 8).Prime ∧ (third 8).Prime) ∧
    ∀ n ∈ [11,55,391,470], ¬ (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (third n).Prime := by
  have hc := checked.1
  simp only [firstZero, thirdZero, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hc
  refine ⟨⟨(first_prime_iff (by decide : 7≤7)).2 hc.1.1, fun hp => hc.1.2 ((first_prime_iff (by decide : 7≤8)).1 hp),
    (third_prime_iff (by decide : 7<8)).2 ⟨by decide,hc.2⟩⟩, ?_⟩
  intro n hn
  have he : 7<n := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; omega
  have h := (List.all_eq_true.mp checked.2) n hn
  simp only [firstZero, thirdZero, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  exact ⟨fun hp => h.1.1.1 ((first_prime_iff (by omega : 7≤n-1)).1 hp),
    (first_prime_iff (by omega : 7≤n)).2 h.1.1.2, (third_prime_iff he).2 ⟨h.2,h.1.2⟩⟩

end ThabitLucas

namespace ThabitLucas
open ThabitNumber (thabitNumber)

/-- After the checked prefix, the exact upstream question reduces to one explicit
exponent greater than 2048 passing the three Lucas tests. -/
theorem exists_iff_passes_after_2048 :
    (∃ n > 7, (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
        (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 2048, passesAll n := by
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨n, witness_gt_2048 hn h, (triple_iff hn).1 h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, by omega, (triple_iff (by omega : 7<n)).2 h⟩

#print axioms exists_iff_passes_after_2048
#print axioms five_two_prime_cases
end ThabitLucas
