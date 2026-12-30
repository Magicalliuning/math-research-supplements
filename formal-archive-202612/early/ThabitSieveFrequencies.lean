import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Simproc.Factors
import Mathlib.NumberTheory.LucasPrimality

import Mathlib.Tactic.IntervalCases

/-!
# Finite frequencies for the earlier whole Thabit numbers

The order certificates work modulo the full `3 * 2^m - 1`, including composite moduli.
The sieve counts residue representatives in `[0, 5060)` using the first four orders.
-/

namespace ThabitSieveFrequencies

open ThabitNumber (thabitNumber)

/-- Multiplicative orders of two for `1 ≤ m ≤ 35`. The default value is unused. -/
def orderTable : ℕ → ℕ
  | 1 => 4
  | 2 => 10
  | 3 => 11
  | 4 => 23
  | 5 => 36
  | 6 => 95
  | 7 => 191
  | 8 => 348
  | 9 => 204
  | 10 => 1476
  | 11 => 3071
  | 12 => 5580
  | 13 => 9820
  | 14 => 11748
  | 15 => 16268
  | 16 => 97860
  | 17 => 52428
  | 18 => 393215
  | 19 => 387660
  | 20 => 1451868
  | 21 => 2516580
  | 22 => 1143890
  | 23 => 479556
  | 24 => 1479924
  | 25 => 9628652
  | 26 => 8381698
  | 27 => 32350098
  | 28 => 12200596
  | 29 => 3979920
  | 30 => 160687560
  | 31 => 1063110700
  | 32 => 1347737820
  | 33 => 2061584300
  | 34 => 25769803775
  | 35 => 965985540
  | _ => 0

private theorem primeFactorsTest {d : ℕ} {k : ℕ} (a : ZMod k) (hd : d ≠ 0)
    (h : ∀ p ∈ d.primeFactorsList, a^(d/p) ≠ 1) : ∀ p, p.Prime → p ∣ d → a^(d/p) ≠ 1 :=
  fun p hp hpd => h p ((Nat.mem_primeFactorsList hd).2 ⟨hp, hpd⟩)

local macro "factorTests" : tactic => `(tactic| (
  simp only [Nat.primeFactorsList_ofNat, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Nat.reduceDiv]
  repeat' apply And.intro
  all_goals (reduce_mod_char; decide)))

/-- A Lucas certificate avoids trial division up to the square root of the large factor at `m = 34`. -/
private theorem largePrime : Nat.Prime 1030792151 := by
  apply lucas_primality _ (7 : ZMod 1030792151)
  · change (7 : ZMod 1030792151)^1030792150 = 1
    reduce_mod_char
  · refine primeFactorsTest _ (by decide) ?_
    change ∀ p ∈ (1030792150 : ℕ).primeFactorsList, (7 : ZMod 1030792151)^(1030792150/p) ≠ 1
    factorTests

private theorem factors34 : Nat.primeFactorsList 25769803775 = [5, 5, 1030792151] := by
  have hp : ∀ p ∈ [5, 5, 1030792151], Nat.Prime p := by
    simp [largePrime, show Nat.Prime 5 by decide]
  exact ((Nat.primeFactorsList_unique (by decide) hp).eq_of_pairwise'
    (by decide) (Nat.primeFactorsList_sorted _).pairwise).symm

local macro "orderCertificate" : tactic => `(tactic| (
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · refine primeFactorsTest _ (by decide) ?_
    first | (rw [factors34]; factorTests) | factorTests))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- Each candidate passes the power test and every prime-divisor minimality test. -/
theorem order_eq_table_to_35 (m : ℕ) (h₁ : 1 ≤ m) (h₂ : m ≤ 35) :
    orderOf (2 : ZMod (thabitNumber m)) = orderTable m := by
  -- Give the modular-power tactic literal moduli. Each `change` checks the entry
  -- against both `thabitNumber m` and `orderTable m` by definitional equality.
  interval_cases m
  · change orderOf (2 : ZMod 5) = 4
    orderCertificate
  · change orderOf (2 : ZMod 11) = 10
    orderCertificate
  · change orderOf (2 : ZMod 23) = 11
    orderCertificate
  · change orderOf (2 : ZMod 47) = 23
    orderCertificate
  · change orderOf (2 : ZMod 95) = 36
    orderCertificate
  · change orderOf (2 : ZMod 191) = 95
    orderCertificate
  · change orderOf (2 : ZMod 383) = 191
    orderCertificate
  · change orderOf (2 : ZMod 767) = 348
    orderCertificate
  · change orderOf (2 : ZMod 1535) = 204
    orderCertificate
  · change orderOf (2 : ZMod 3071) = 1476
    orderCertificate
  · change orderOf (2 : ZMod 6143) = 3071
    orderCertificate
  · change orderOf (2 : ZMod 12287) = 5580
    orderCertificate
  · change orderOf (2 : ZMod 24575) = 9820
    orderCertificate
  · change orderOf (2 : ZMod 49151) = 11748
    orderCertificate
  · change orderOf (2 : ZMod 98303) = 16268
    orderCertificate
  · change orderOf (2 : ZMod 196607) = 97860
    orderCertificate
  · change orderOf (2 : ZMod 393215) = 52428
    orderCertificate
  · change orderOf (2 : ZMod 786431) = 393215
    orderCertificate
  · change orderOf (2 : ZMod 1572863) = 387660
    orderCertificate
  · change orderOf (2 : ZMod 3145727) = 1451868
    orderCertificate
  · change orderOf (2 : ZMod 6291455) = 2516580
    orderCertificate
  · change orderOf (2 : ZMod 12582911) = 1143890
    orderCertificate
  · change orderOf (2 : ZMod 25165823) = 479556
    orderCertificate
  · change orderOf (2 : ZMod 50331647) = 1479924
    orderCertificate
  · change orderOf (2 : ZMod 100663295) = 9628652
    orderCertificate
  · change orderOf (2 : ZMod 201326591) = 8381698
    orderCertificate
  · change orderOf (2 : ZMod 402653183) = 32350098
    orderCertificate
  · change orderOf (2 : ZMod 805306367) = 12200596
    orderCertificate
  · change orderOf (2 : ZMod 1610612735) = 3979920
    orderCertificate
  · change orderOf (2 : ZMod 3221225471) = 160687560
    orderCertificate
  · change orderOf (2 : ZMod 6442450943) = 1063110700
    orderCertificate
  · change orderOf (2 : ZMod 12884901887) = 1347737820
    orderCertificate
  · change orderOf (2 : ZMod 25769803775) = 2061584300
    orderCertificate
  · change orderOf (2 : ZMod 51539607551) = 25769803775
    orderCertificate
  · change orderOf (2 : ZMod 103079215103) = 965985540
    orderCertificate

/-- The exact orders used in the initial segment of the density bound. -/
theorem order_eq_table (m : ℕ) (h₁ : 1 ≤ m) (h₂ : m ≤ 14) :
    orderOf (2 : ZMod (thabitNumber m)) = orderTable m :=
  order_eq_table_to_35 m h₁ (by omega)

/-- Every order in the next finite segment is at least 10000. -/
theorem order_ge_10000 (m : ℕ) (h₁ : 15 ≤ m) (h₂ : m ≤ 35) :
    10000 ≤ orderOf (2 : ZMod (thabitNumber m)) := by
  rw [order_eq_table_to_35 m (by omega) h₂]
  interval_cases m <;> decide

/-- The three exclusion tests for exponent `m` with period `d`. -/
abbrev Hit (m d n : ℕ) : Prop :=
  n ≡ m [MOD d] ∨ n ≡ m + 1 [MOD d] ∨ 2*n ≡ 2*m+1 [MOD d]

/-- The four earlier tests at their certified periods. -/
abbrev EscapesFour (n : ℕ) : Prop :=
  ¬ Hit 1 4 n ∧ ¬ Hit 2 10 n ∧ ¬ Hit 3 11 n ∧ ¬ Hit 4 23 n

private theorem hit_mod {d m n T : ℕ} (hd : d ∣ T) : Hit m d (n % T) ↔ Hit m d n := by
  have h : n % T ≡ n [MOD d] := Nat.mod_mod_of_dvd _ hd
  have h₂ := h.mul_left 2
  unfold Hit Nat.ModEq at *
  rw [h, h₂]

/-- Reducing an exponent modulo 5060 preserves all four tests. -/
theorem escapesFour_mod (n : ℕ) : EscapesFour (n % 5060) ↔ EscapesFour n := by
  unfold EscapesFour
  rw [hit_mod (by decide : 4 ∣ 5060), hit_mod (by decide : 10 ∣ 5060),
      hit_mod (by decide : 11 ∣ 5060), hit_mod (by decide : 23 ∣ 5060)]

/-- The two possible hits modulo 36 are already hits modulo 4. -/
theorem fifth_hit_implies_first (n : ℕ) : Hit 5 36 n → Hit 1 4 n := by
  rintro (h | h | h)
  · exact Or.inl ((h.of_dvd (by decide : 4 ∣ 36)).trans (by decide))
  · exact Or.inr (Or.inl ((h.of_dvd (by decide : 4 ∣ 36)).trans (by decide)))
  · have he := h.of_dvd (by decide : 2 ∣ 36)
    unfold Nat.ModEq at he
    omega

set_option maxRecDepth 20000 in
/-- A full period contains exactly 1280 surviving residues. -/
theorem escapesFour_card : ((Finset.range 5060).filter EscapesFour).card = 1280 := by
  rw [← List.toFinset_range, List.nodup_range.card_eq_countP]
  decide +kernel

/-- The computed four tests also characterize escape from all five actual orders. -/
theorem escapes_first_five_iff (n : ℕ) :
    (∀ m, 1 ≤ m → m ≤ 5 → ¬ Hit m (orderOf (2 : ZMod (thabitNumber m))) n) ↔ EscapesFour n := by
  constructor
  · intro h
    have he (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 5) : ¬ Hit m (orderTable m) n :=
      order_eq_table m hl (by omega) ▸ h m hl hu
    exact ⟨he 1 (by decide) (by decide), he 2 (by decide) (by decide),
      he 3 (by decide) (by decide), he 4 (by decide) (by decide)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ m hl hu
    rw [order_eq_table m hl (by omega)]
    interval_cases m
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact fun h => h₁ (fifth_hit_implies_first n h)

#print axioms order_eq_table_to_35
#print axioms order_eq_table
#print axioms order_ge_10000
#print axioms escapesFour_mod
#print axioms fifth_hit_implies_first
#print axioms escapesFour_card
#print axioms escapes_first_five_iff

end ThabitSieveFrequencies
