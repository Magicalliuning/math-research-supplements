import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Exact freeze families and carry-valuation locks for OEIS A402459 R3.H1

Liuning Peng (@Magicalliuning), 29 December 2026.

Unifies the `R3.H1` digit-and-carry freeze obstructions discovered across
`c = 3^v * k` (including `k = 3`, `k = 99`, the positive infinite family
`s = 3^m + 2, k = 3^(2m) + 2*3^m`, and the negative infinite family
`s = -(2*3^m + 1), k = 4*3^(2m) + 8*3^m + 3`), as well as the high-valuation
carry lock `3^(v+j) ∣ c → u / 3^v ≡ 2 (mod 3^j)`.

Pure Mathlib, Lean 4.33.1, zero ABC.
-/

namespace R3H1Freeze

/-- Exact R3.H1 witness predicate matching `OMA.R_oeis_a402459_R3.H1`. -/
def Witness (n u c b y : ℕ) : Prop :=
  0 < n ∧ 4 * u < 3 ^ n ∧ u % 2 = 1 ∧ 3 ∣ u ∧
  (∀ k : ℕ, 3 ^ k ∣ u → 3 ^ k ≤ c) ∧
  2 * b < 3 ^ n ∧ 2 * (2 * u + c) < 3 ^ n ∧ u ^ 2 = b + 3 ^ n * c ∧
  (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) ∧
  (∀ i : ℕ, (2 * u + c) / 3 ^ i % 3 ≤ 1) ∧
  2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c))

private theorem mod3_lock {d w : ℤ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h1 : (d + 2 * w) % 3 ≤ 1) (h2 : (d + w) % 3 ≤ 1) : w % 3 = 0 := by
  have h0 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases h0 with h | h | h
  · exact h
  · exfalso; omega
  · exfalso; omega

/-- Digit extraction under an integer shift by `3^r * t`. -/
private theorem digit_add_shift {z m r : ℕ} {t : ℤ}
    (he : (z : ℤ) = (m : ℤ) + (3 : ℤ) ^ r * t) :
    ((z / 3 ^ r % 3 : ℕ) : ℤ) = ((m / 3 ^ r % 3 : ℕ) + t) % 3 := by
  have hp : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
  have hdiv : ((z / 3 ^ r : ℕ) : ℤ) = ((m / 3 ^ r : ℕ) : ℤ) + t := by
    have h1 : (z : ℤ) / (3 : ℤ) ^ r = ((z / 3 ^ r : ℕ) : ℤ) := by
      exact_mod_cast rfl
    have h2 : (m : ℤ) / (3 : ℤ) ^ r = ((m / 3 ^ r : ℕ) : ℤ) := by
      exact_mod_cast rfl
    rw [← h1, ← h2, he, Int.add_mul_ediv_left _ _ hp.ne']
  have hmod : ((z / 3 ^ r % 3 : ℕ) : ℤ) = ((z / 3 ^ r : ℕ) : ℤ) % 3 := by
    exact_mod_cast rfl
  rw [hmod, hdiv]
  have hmod_m : ((m / 3 ^ r % 3 : ℕ) : ℤ) = ((m / 3 ^ r : ℕ) : ℤ) % 3 := by
    exact_mod_cast rfl
  rw [hmod_m]
  omega

/-- Unified exact-freeze theorem for `R3.H1`:
for any integer seed `s` with `s % 3 = 2` whose square has all ternary digits
below `n` in `{0, 1}`, and `k = s^2 - 2*s` (as a natural number), any `u0`
with `3 ∤ u0`, `2 * u0 + k ∈ {0, 1}*`, and `u0^2` having digits `< n` in `{0, 1}`
must satisfy `3^n ∣ (u0 - s)` in `ℤ`.

Subsumes `rigidity` (`s = 2, k = 0`), `k = 3` (`s = -1`), `k = 99` (`s = 11`),
the infinite positive family `s = 3^m + 2`, and the infinite negative family
`s = -(2*3^m + 1)`. -/
theorem freeze_general {s : ℤ} {k u0 n : ℕ}
    (hs : s % 3 = 2) (hk : (k : ℤ) = s ^ 2 - 2 * s)
    (hu0 : u0 % 3 ≠ 0)
    (hsq_s : ∀ i < n, s.natAbs ^ 2 / 3 ^ i % 3 ≤ 1)
    (hd : ∀ i : ℕ, (2 * u0 + k) / 3 ^ i % 3 ≤ 1)
    (hb : ∀ i < n, u0 ^ 2 / 3 ^ i % 3 ≤ 1) :
    (3 : ℤ) ^ n ∣ ((u0 : ℤ) - s) := by
  have hs_sq_eq : (s.natAbs ^ 2 : ℕ) = s ^ 2 := by exact_mod_cast Int.natAbs_sq s
  suffices aux : ∀ r ≤ n, (3 : ℤ) ^ r ∣ ((u0 : ℤ) - s) from aux n le_rfl
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hrn
    by_cases hr0 : r = 0
    · rw [hr0, pow_one]
      have h0 := hd 0
      simp only [pow_zero, Nat.div_one] at h0
      have hmod : ((2 * u0 + k : ℕ) : ℤ) % 3 = (2 * (u0 : ℤ)) % 3 := by
        have : s ^ 2 % 3 = 1 := by
          rw [pow_two, Int.mul_emod, hs]; decide
        have hk3 : (k : ℤ) % 3 = 0 := by omega
        omega
      have hu1 : u0 % 3 ≠ 1 := by omega
      have hu2 : u0 % 3 = 2 := by omega
      omega
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨w, hw⟩ := ih (by omega)
      have hu_eq : (u0 : ℤ) = s + (3 : ℤ) ^ r * w := by linarith only [hw]
      have hlin : ((2 * u0 + k : ℕ) : ℤ) = (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * w) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hs_sq_eq, hu_eq, hk]; ring
      have hquad : ((u0 ^ 2 : ℕ) : ℤ) =
          (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * s * w + (3 : ℤ) ^ r * w ^ 2) := by
        rw [Nat.cast_pow, hs_sq_eq, hu_eq]; ring
      have hd_lin := digit_add_shift hlin
      have hd_quad := digit_add_shift hquad
      have h1 : (2 * u0 + k) / 3 ^ r % 3 ≤ 1 := hd r
      have h2 : u0 ^ 2 / 3 ^ r % 3 ≤ 1 := hb r (by omega)
      have hds : s.natAbs ^ 2 / 3 ^ r % 3 ≤ 1 := hsq_s r (by omega)
      have h3r : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
      have hquad_simp : (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + (2 * s * w + (3 : ℤ) ^ r * w ^ 2)) % 3 =
          (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + w) % 3 := by
        obtain ⟨q, hq⟩ := h3r
        have h2s : (2 * s) % 3 = 1 := by omega
        have hmw : (2 * s * w) % 3 = w % 3 := by
          rw [Int.mul_emod, h2s, one_mul, Int.emod_emod]
        have hrew : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + (2 * s * w + (3 : ℤ) ^ r * w ^ 2) =
            (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * s * w) + 3 * (q * w ^ 2) := by
          rw [hq]; ring
        rw [hrew, Int.add_mul_emod_self_left]
        omega
      rw [hquad_simp] at hd_quad
      have h1z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + 2 * w) % 3 ≤ 1 := by
        rw [← hd_lin]; exact_mod_cast h1
      have h2z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + w) % 3 ≤ 1 := by
        rw [← hd_quad]; exact_mod_cast h2
      have hdz : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hds
      have hw3 : w % 3 = 0 := mod3_lock (by positivity) hdz h1z h2z
      obtain ⟨w', hw'⟩ : (3 : ℤ) ∣ w := Int.dvd_of_emod_eq_zero hw3
      exact ⟨w', by rw [hw, hw', pow_succ]; ring⟩

/-- Same freeze theorem with congruence-only hypothesis `k ≡ s^2 - 2*s (mod 3^n)`
(covers `c = 3^v * (3 + 3^s * q)` and any residue-class perturbation of `k`). -/
theorem freeze_mod {s : ℤ} {k u0 n : ℕ}
    (hs : s % 3 = 2) (hk : (3 : ℤ) ^ n ∣ ((k : ℤ) - (s ^ 2 - 2 * s)))
    (hu0 : u0 % 3 ≠ 0)
    (hsq_s : ∀ i < n, s.natAbs ^ 2 / 3 ^ i % 3 ≤ 1)
    (hd : ∀ i : ℕ, (2 * u0 + k) / 3 ^ i % 3 ≤ 1)
    (hb : ∀ i < n, u0 ^ 2 / 3 ^ i % 3 ≤ 1) :
    (3 : ℤ) ^ n ∣ ((u0 : ℤ) - s) := by
  obtain ⟨t, ht⟩ := hk
  have hs_sq_eq : (s.natAbs ^ 2 : ℕ) = s ^ 2 := by exact_mod_cast Int.natAbs_sq s
  suffices aux : ∀ r ≤ n, (3 : ℤ) ^ r ∣ ((u0 : ℤ) - s) from aux n le_rfl
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hrn
    by_cases hr0 : r = 0
    · rw [hr0, pow_one]
      have h0 := hd 0
      simp only [pow_zero, Nat.div_one] at h0
      have h3n : (3 : ℤ) ∣ (3 : ℤ) ^ n := dvd_pow_self 3 (by omega)
      have hk3 : (k : ℤ) % 3 = 0 := by
        have hs2 : (s ^ 2 - 2 * s) % 3 = 0 := by
          rw [Int.sub_emod, pow_two, Int.mul_emod, Int.mul_emod 2 s, hs]; decide
        obtain ⟨q, hq⟩ := h3n
        have hdiff : ((k : ℤ) - (s ^ 2 - 2 * s)) % 3 = 0 := by
          rw [ht, hq, mul_assoc, Int.mul_emod_right]
        omega
      have hk3n : k % 3 = 0 := by exact_mod_cast hk3
      have hu2 : u0 % 3 = 2 := by omega
      omega
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨w, hw⟩ := ih (by omega)
      have hu_eq : (u0 : ℤ) = s + (3 : ℤ) ^ r * w := by linarith only [hw]
      have hpow_n : (3 : ℤ) ^ n = (3 : ℤ) ^ r * (3 * (3 : ℤ) ^ (n - r - 1)) := by
        have h1' : (3 : ℤ) ^ n = (3 : ℤ) ^ r * (3 : ℤ) ^ (n - r) := by
          rw [← pow_add, show r + (n - r) = n by omega]
        set m := n - r - 1
        have h2' : (3 : ℤ) ^ (n - r) = 3 * (3 : ℤ) ^ m := by
          rw [show n - r = m + 1 by omega, pow_succ']
        rw [h1', h2']
      have hlin : ((2 * u0 + k : ℕ) : ℤ) =
          (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hs_sq_eq, hu_eq]
        have hk_eq : (k : ℤ) = s ^ 2 - 2 * s + (3 : ℤ) ^ n * t := by linarith only [ht]
        rw [hk_eq, hpow_n]; ring
      have hquad : ((u0 ^ 2 : ℕ) : ℤ) =
          (s.natAbs ^ 2 : ℕ) + (3 : ℤ) ^ r * (2 * s * w + (3 : ℤ) ^ r * w ^ 2) := by
        rw [Nat.cast_pow, hs_sq_eq, hu_eq]; ring
      have hd_lin := digit_add_shift hlin
      have hd_quad := digit_add_shift hquad
      have h1 : (2 * u0 + k) / 3 ^ r % 3 ≤ 1 := hd r
      have h2 : u0 ^ 2 / 3 ^ r % 3 ≤ 1 := hb r (by omega)
      have hds : s.natAbs ^ 2 / 3 ^ r % 3 ≤ 1 := hsq_s r (by omega)
      have hlin_simp : (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
            (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t))) % 3 =
          (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * w) % 3 := by
        rw [show ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
              (2 * w + 3 * ((3 : ℤ) ^ (n - r - 1) * t)) =
            (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * w) +
              3 * ((3 : ℤ) ^ (n - r - 1) * t) by ring,
          Int.add_mul_emod_self_left]
      have h3r : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
      have hquad_simp : (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) +
            (2 * s * w + (3 : ℤ) ^ r * w ^ 2)) % 3 =
          (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + w) % 3 := by
        obtain ⟨q, hq⟩ := h3r
        have h2s : (2 * s) % 3 = 1 := by omega
        have hmw : (2 * s * w) % 3 = w % 3 := by
          rw [Int.mul_emod, h2s, one_mul, Int.emod_emod]
        have hrew : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + (2 * s * w + (3 : ℤ) ^ r * w ^ 2) =
            (((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) + 2 * s * w) + 3 * (q * w ^ 2) := by
          rw [hq]; ring
        rw [hrew, Int.add_mul_emod_self_left]
        omega
      rw [hlin_simp] at hd_lin
      rw [hquad_simp] at hd_quad
      have h1z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + 2 * w) % 3 ≤ 1 := by
        rw [← hd_lin]; exact_mod_cast h1
      have h2z : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) + w) % 3 ≤ 1 := by
        rw [← hd_quad]; exact_mod_cast h2
      have hdz : ((s.natAbs ^ 2 / 3 ^ r % 3 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hds
      have hw3 : w % 3 = 0 := mod3_lock (by positivity) hdz h1z h2z
      obtain ⟨w', hw'⟩ : (3 : ℤ) ∣ w := Int.dvd_of_emod_eq_zero hw3
      exact ⟨w', by rw [hw, hw', pow_succ]; ring⟩

/-- Scaling helper: extract the `u0` digit hypotheses from an `R3.H1` witness with
`u = 3^v * u0`, `c = 3^v * k`, and `2 * v < n` (in fact works for any `v, k` with
`3^v ∣ u` and `3^v ∣ c`). -/
theorem witness_extract_scaled {n u c b y v k u0 : ℕ}
    (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hc : c = 3 ^ v * k)
    (h2vn : 2 * v ≤ n) :
    (∀ i : ℕ, (2 * u0 + k) / 3 ^ i % 3 ≤ 1) ∧
    (∀ i < n - 2 * v, u0 ^ 2 / 3 ^ i % 3 ≤ 1) := by
  obtain ⟨_, _, _, _, _, _, _, heq, hb, hd, _⟩ := hw
  constructor
  · intro i
    have h := hd (v + i)
    rw [hu, hc, show 2 * (3 ^ v * u0) + 3 ^ v * k = 3 ^ v * (2 * u0 + k) by ring,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ v)] at h
    exact h
  · intro i hi
    have h := hb (2 * v + i)
    have hb_div : u0 ^ 2 = b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c := by
      have hp : 3 ^ n = 3 ^ (2 * v) * 3 ^ (n - 2 * v) := by
        rw [← pow_add, show 2 * v + (n - 2 * v) = n by omega]
      have hdvd : 3 ^ (2 * v) ∣ b := by
        have h1 : 3 ^ (2 * v) ∣ u ^ 2 := by rw [hu, mul_pow, ← pow_mul, mul_comm v 2]; exact dvd_mul_right _ _
        have h2 : 3 ^ (2 * v) ∣ 3 ^ n * c := by rw [hp, mul_assoc]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_left h2).mp (heq ▸ h1)
      have hmul : 3 ^ (2 * v) * u0 ^ 2 = 3 ^ (2 * v) * (b / 3 ^ (2 * v) + 3 ^ (n - 2 * v) * c) := by
        calc 3 ^ (2 * v) * u0 ^ 2 = u ^ 2 := by rw [hu, mul_pow, ← pow_mul, mul_comm v 2]
          _ = b + 3 ^ n * c := heq
          _ = 3 ^ (2 * v) * (b / 3 ^ (2 * v)) + 3 ^ (2 * v) * (3 ^ (n - 2 * v) * c) := by
                rw [Nat.mul_div_cancel' hdvd, hp, mul_assoc]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (2 * v)) hmul
    have hd_eq : u0 ^ 2 / 3 ^ i % 3 = (b / 3 ^ (2 * v)) / 3 ^ i % 3 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n - 2 * v by omega)
      rw [hb_div, hj, show i + 1 + j = i + (1 + j) by omega, pow_add, mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i),
        show 3 ^ (1 + j) = 3 * 3 ^ j by rw [pow_add, pow_one], mul_assoc,
        Nat.add_mul_mod_self_left]
    rw [hd_eq, Nat.div_div_eq_div_mul, ← pow_add]
    exact h

end R3H1Freeze
