import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded order-`p` primality certificate

A witness has order `p` modulo every prime divisor `d` of `M`. For odd `M` and odd
prime `p`, this gives `2 * p ∣ d - 1`. A composite `M` must therefore be at least
`(2 * p + 1) ^ 2`. Conversely, a prime `M` admits a witness exactly when `p ∣ M - 1`.
-/

namespace ThabitOrderCriterion

/-- The gcd condition ensures that the witness stays nontrivial at every prime divisor. -/
def HasOrderPCertificate (M p : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ (a ^ p ≡ 1 [MOD M]) ∧ Nat.gcd (a - 1) M = 1

/-- Lift an order-`p` element of the prime field to a positive natural witness. -/
theorem certificate_of_prime {M p : ℕ} (hM : M.Prime) (hp : p.Prime) (hdiv : p ∣ M - 1) :
    HasOrderPCertificate M p := by
  let : Fact M.Prime := ⟨hM⟩
  obtain ⟨g, hg, hg'⟩ := reverse_lucas_primality M hM
  let b := g ^ ((M - 1) / p)
  have hbpow : b ^ p = 1 := by
    simpa only [b, ← pow_mul, Nat.div_mul_cancel hdiv] using hg
  have hbone : b ≠ 1 := hg' p hp hdiv
  have hbpos : 0 < b.val := by
    apply ZMod.val_pos.mpr
    intro hz
    simp [hz, zero_pow hp.ne_zero] at hbpow
  refine ⟨b.val, hbpos, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] using hbpow
  · apply Nat.Coprime.gcd_eq_one
    apply Nat.Coprime.symm
    apply hM.coprime_iff_not_dvd.mpr
    intro hd
    have hmod : 1 ≡ b.val [MOD M] := (Nat.modEq_iff_dvd' hbpos).mpr hd
    apply hbone
    simpa only [Nat.cast_one, ZMod.natCast_zmod_val] using
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod).symm

/-- Every prime divisor of a certified number has an element of order `p`, so is `1 mod p`. -/
theorem dvd_prime_factor_sub_one {M p d : ℕ} (hp : p.Prime) (hc : HasOrderPCertificate M p)
    (hd : d.Prime) (hdM : d ∣ M) : p ∣ d - 1 := by
  let : Fact d.Prime := ⟨hd⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, _, hpow, hgcd⟩ := hc
  have hapow : (a : ZMod d) ^ p = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hpow.of_dvd hdM)
  have haone : (a : ZMod d) ≠ 1 := by
    intro ha
    have hmod : a ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff a 1 d).mp (by simpa using ha)
    have hdg := Nat.dvd_gcd hmod.symm.dvd' hdM
    rw [hgcd] at hdg
    exact hd.not_dvd_one hdg
  have hazero : (a : ZMod d) ≠ 0 := by
    intro hz
    simp [hz, zero_pow hp.ne_zero] at hapow
  rw [← orderOf_eq_prime hapow haone]
  exact ZMod.orderOf_dvd_card_sub_one hazero

/-- The strict size bound rules out two prime factors, counting multiplicity. -/
theorem prime_of_certificate {M p : ℕ} (hM : 1 < M) (hModd : Odd M) (hp : p.Prime)
    (hpodd : Odd p) (hbound : M < (2 * p + 1) ^ 2) (hc : HasOrderPCertificate M p) :
    M.Prime := by
  by_contra hcomp
  let d := M.minFac
  have hd : d.Prime := Nat.minFac_prime hM.ne'
  have hdM : d ∣ M := Nat.minFac_dvd M
  have hdodd : Odd d := Nat.coprime_two_left.mp (hModd.coprime_two_left.of_dvd_right hdM)
  obtain ⟨k, hk⟩ := hdodd
  have htwo : 2 ∣ d - 1 := ⟨k, by omega⟩
  have hdiv : 2 * p ∣ d - 1 := hpodd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo
    (dvd_prime_factor_sub_one hp hc hd hdM)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) hdiv
  have hdmin : 2 * p + 1 ≤ d := by omega
  have hsq : d ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hcomp
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hdmin 2).trans hsq)) hbound

/-- Under the size bound, a witness characterizes primality together with the necessary divisibility. -/
theorem certificate_iff {M p : ℕ} (hM : 1 < M) (hModd : Odd M) (hp : p.Prime) (hpodd : Odd p)
    (hbound : M < (2 * p + 1) ^ 2) : HasOrderPCertificate M p ↔ M.Prime ∧ p ∣ M - 1 := by
  constructor
  · intro hc
    have hprime := prime_of_certificate hM hModd hp hpodd hbound hc
    exact ⟨hprime, dvd_prime_factor_sub_one hp hc hprime dvd_rfl⟩
  · rintro ⟨hprime, hdiv⟩
    exact certificate_of_prime hprime hp hdiv

/-- The primality test when the order `p` divides `M - 1`. -/
theorem prime_iff_certificate {M p : ℕ} (hM : 1 < M) (hModd : Odd M) (hp : p.Prime)
    (hpodd : Odd p) (hbound : M < (2 * p + 1) ^ 2) (hdiv : p ∣ M - 1) :
    M.Prime ↔ HasOrderPCertificate M p := by
  rw [certificate_iff hM hModd hp hpodd hbound, and_iff_left hdiv]

/-- Specialization to `q = 2 * p + 1`. -/
theorem q_prime_iff {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    (2 * p + 1).Prime ↔ HasOrderPCertificate (2 * p + 1) p := by
  have hp0 := hp.pos
  apply prime_iff_certificate (by omega) ⟨p, by omega⟩ hp hpodd
  · nlinarith
  · exact ⟨2, by omega⟩

/-- Specialization to `r = 2 * (p + 1) ^ 2 - 1`, where `r - 1 = 2 * p * (p + 2)`. -/
theorem r_prime_iff {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    (2 * (p + 1) ^ 2 - 1).Prime ↔ HasOrderPCertificate (2 * (p + 1) ^ 2 - 1) p := by
  have hr : 2 * (p + 1) ^ 2 = 2 * (p * (p + 2)) + 2 := by ring
  rw [show 2 * (p + 1) ^ 2 - 1 = 2 * (p * (p + 2)) + 1 by omega]
  have hp0 := hp.pos
  apply prime_iff_certificate (by nlinarith) ⟨p * (p + 2), by omega⟩ hp hpodd
  · nlinarith [Nat.mul_pos hp0 hp0]
  · refine ⟨2 * (p + 2), ?_⟩
    rw [Nat.add_sub_cancel]
    ring

open ThabitNumber (thabitNumber)

/-- The open exponent question in `ThabitNumber.exists_thabit_amicable_exponent_gt_seven`
is equivalent to finding an exponent with prime `p = K_{n-1}` and certificates for `q` and `r`. -/
theorem exists_thabit_amicable_exponent_gt_seven_iff_certificates :
    (∃ n > 7, (thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) ↔
    ∃ n > 7, let p := thabitNumber (n - 1)
      p.Prime ∧ HasOrderPCertificate (2 * p + 1) p ∧
        HasOrderPCertificate (2 * (p + 1) ^ 2 - 1) p := by
  refine exists_congr fun n => and_congr_right fun hn => ?_
  let p := thabitNumber (n - 1)
  have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : p + 1 = 3 * 2 ^ (n - 1) := by
    dsimp [p, thabitNumber]
    omega
  have hq : thabitNumber n = 2 * p + 1 := by
    unfold thabitNumber
    rw [show n = n - 1 + 1 by omega, pow_succ]
    omega
  have hr : 9 * 2 ^ (2 * n - 1) - 1 = 2 * (p + 1) ^ 2 - 1 := by
    rw [hp1, show 2 * n - 1 = (n - 1) * 2 + 1 by omega, pow_succ, pow_mul]
    apply congrArg (fun t : ℕ => t - 1)
    ring
  rw [hq, hr]
  refine and_congr_right fun hp => ?_
  have hpodd : Odd p := hp.odd_iff.mpr (by omega)
  exact and_congr (q_prime_iff hp hpodd) (r_prime_iff hp hpodd)

#print axioms certificate_of_prime
#print axioms dvd_prime_factor_sub_one
#print axioms prime_of_certificate
#print axioms certificate_iff
#print axioms prime_iff_certificate
#print axioms q_prime_iff
#print axioms r_prime_iff
#print axioms exists_thabit_amicable_exponent_gt_seven_iff_certificates

end ThabitOrderCriterion
