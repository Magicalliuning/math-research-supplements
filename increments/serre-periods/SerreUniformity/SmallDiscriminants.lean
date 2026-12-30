import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small discriminant and conductor classification for imaginary quadratic orders

This file handles the purely elementary arithmetic side of classifying imaginary quadratic orders
of class number one, with zero `native_decide` and instant kernel checking:

1. Among integers `d ≤ 324` with `d ≡ 3 (mod 8)`, every `d ∉ {3, 11, 19, 43, 67, 163}` admits an
   odd prime `p ∈ {3, 5, 7}` with `4 * p < d` and `∃ t < p, p ∣ t^2 + t + (d + 1) / 4`.
2. For each of the 13 class-number-one discriminants
   `{-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163}`,
   every reduced primitive positive-definite binary quadratic form `(a, b, c)` of
   discriminant `D` has `a = 1`.
-/

namespace SerreUniformity

/-- The thirteen discriminants of imaginary quadratic orders of class number one. -/
def cmDiscriminants : Finset ℤ :=
  {-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163}

/-- The nine Heegner fundamental discriminants. -/
def heegnerDiscriminants : Finset ℤ :=
  {-3, -4, -7, -8, -11, -19, -43, -67, -163}

/-- Every `d ≤ 324` with `d ≡ 3 (mod 8)` outside `{3, 11, 19, 43, 67, 163}` admits a prime
`p ∈ {3, 5, 7}` with `4 * p < d` and `t ∈ {0, 1, 2}` such that `p ∣ t^2 + t + (d + 1) / 4`. -/
theorem exists_small_split_witness_of_le_324 {d : ℕ} (hd : d ≤ 324) (h8 : d % 8 = 3)
    (hnot : d ∉ ({3, 11, 19, 43, 67, 163} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ 4 * p < d ∧ ∃ t : ℕ, p ∣ t * t + t + (d + 1) / 4 := by
  have hne : d ≠ 3 ∧ d ≠ 11 ∧ d ≠ 19 ∧ d ≠ 43 ∧ d ≠ 67 ∧ d ≠ 163 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    tauto
  have h3_prime : Nat.Prime 3 := by decide
  have h5_prime : Nat.Prime 5 := by decide
  have h7_prime : Nat.Prime 7 := by decide
  by_cases hmod3 : d % 3 = 0
  · refine ⟨3, h3_prime, by omega, 1, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · by_cases hmod3_2 : d % 3 = 2
    · refine ⟨3, h3_prime, by omega, 0, ?_⟩
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · have hdk : d = 24 * (d / 24) + 19 := by omega
      have hk_lt : d / 24 < 13 := by omega
      generalize hk_eq : d / 24 = k at hdk hk_lt
      subst hdk
      match k, hk_lt with
      | 0, _ => exfalso; exact hne.2.2.1 (by omega)
      | 1, _ => exfalso; exact hne.2.2.2.1 (by omega)
      | 2, _ => exfalso; exact hne.2.2.2.2.1 (by omega)
      | 3, _ => exact ⟨5, h5_prime, by norm_num, 1, by norm_num⟩
      | 4, _ => exact ⟨5, h5_prime, by norm_num, 2, by norm_num⟩
      | 5, _ => exact ⟨5, h5_prime, by norm_num, 0, by norm_num⟩
      | 6, _ => exfalso; exact hne.2.2.2.2.2 (by omega)
      | 7, _ => exact ⟨7, h7_prime, by norm_num, 1, by norm_num⟩
      | 8, _ => exact ⟨5, h5_prime, by norm_num, 1, by norm_num⟩
      | 9, _ => exact ⟨5, h5_prime, by norm_num, 2, by norm_num⟩
      | 10, _ => exact ⟨5, h5_prime, by norm_num, 0, by norm_num⟩
      | 11, _ => exact ⟨7, h7_prime, by norm_num, 2, by norm_num⟩
      | 12, _ => exact ⟨7, h7_prime, by norm_num, 0, by norm_num⟩

/-- Pure-`Nat.mod` check (no `Nat.gcd` / `WellFounded.fix`) that for `d = -D`, no triple
`(a, b_abs, c)` with `2 ≤ a ≤ 7`, `0 ≤ b_abs ≤ a`, `a ≤ c`, `b_abs^2 + d = 4 * a * c`
avoids all common prime divisors `p ∈ {2, 3, 5, 7}`. -/
def isReducedFormDisqualifiedNat (d a b_abs : ℕ) : Bool :=
  if a ≤ 1 then true
  else
    let num : ℕ := b_abs * b_abs + d
    if num % (4 * a) != 0 then true
    else
      let c : ℕ := num / (4 * a)
      if c < a then true
      else ([2, 3, 5, 7] : List ℕ).any fun p => a % p == 0 && b_abs % p == 0 && c % p == 0

def checkUniqueReducedFormNat (d : ℕ) : Bool :=
  (List.range 8).all fun a =>
    (List.range (a + 1)).all fun b_abs =>
      isReducedFormDisqualifiedNat d a b_abs

theorem unique_reduced_form_thirteen_nat :
    ([3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] : List ℕ).all
      checkUniqueReducedFormNat = true := by
  decide

theorem reduced_form_a_eq_one_of_mem_cmDiscriminants {D a b c : ℤ}
    (hD : D ∈ cmDiscriminants) (ha : 0 < a) (hac : a ≤ c) (hba : |b| ≤ a)
    (_hbd : (|b| = a ∨ a = c) → 0 ≤ b) (hdisc : b ^ 2 - 4 * a * c = D)
    (hprim : Int.gcd a (Int.gcd b c) = 1) : a = 1 := by
  by_contra ha1
  have ha2 : 2 ≤ a := by omega
  have hD_nat : (-D).toNat ∈ ([3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] : List ℕ) ∧
      -163 ≤ D ∧ D < 0 := by
    simp only [cmDiscriminants, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by omega, by omega⟩
  have hba_le : -a ≤ b ∧ b ≤ a := abs_le.1 hba
  have hb2_le : b ^ 2 ≤ a ^ 2 := by nlinarith
  have h3a2 : 3 * a ^ 2 ≤ -D := by nlinarith
  have ha_le7 : a ≤ 7 := by nlinarith [hD_nat.2.1]
  set d : ℕ := (-D).toNat
  set an : ℕ := a.toNat
  set bn : ℕ := b.natAbs
  set cn : ℕ := c.toNat
  have hd_eq : (d : ℤ) = -D := Int.toNat_of_nonneg (by omega)
  have han_eq : (an : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hcn_eq : (cn : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have han_lt8 : an < 8 := by omega
  have han_notle1 : ¬ (an ≤ 1) := by omega
  have hbn_le : bn ≤ an := by
    have : (bn : ℤ) = |b| := (Int.abs_eq_natAbs b).symm
    omega
  have hchk := List.all_eq_true.1 unique_reduced_form_thirteen_nat d hD_nat.1
  have ha_all := List.all_eq_true.1 hchk an (List.mem_range.2 han_lt8)
  have hb_all := List.all_eq_true.1 ha_all bn (List.mem_range.2 (Nat.lt_succ_of_le hbn_le))
  unfold isReducedFormDisqualifiedNat at hb_all
  have hnum_nat : bn * bn + d = 4 * an * cn := by
    have hZ : ((bn * bn + d : ℕ) : ℤ) = ((4 * an * cn : ℕ) : ℤ) := by
      push_cast
      rw [hd_eq, han_eq, hcn_eq]
      have hbsq : (bn : ℤ) * (bn : ℤ) = b ^ 2 := by
        have h : (bn : ℤ) = |b| := (Int.abs_eq_natAbs b).symm
        rcases le_or_gt 0 b with hb | hb
        · rw [h, abs_of_nonneg hb]; nlinarith
        · rw [h, abs_of_neg hb]; nlinarith
      linarith
    exact_mod_cast hZ
  have hmod : (bn * bn + d) % (4 * an) = 0 := by
    rw [hnum_nat, Nat.mul_mod_right]
  have hdiv : (bn * bn + d) / (4 * an) = cn := by
    rw [hnum_nat, Nat.mul_div_cancel_left cn (by omega)]
  have hnotc : ¬ (cn < an) := by omega
  have hgcd_nat : Nat.gcd an (Nat.gcd bn cn) = 1 := by
    have ha_abs : a.natAbs = an := by omega
    have hc_abs : c.natAbs = cn := by omega
    have h1 : Int.gcd b c = Nat.gcd bn cn := by
      simp [Int.gcd, bn, hc_abs]
    have h2 : Int.gcd a (Int.gcd b c) = Nat.gcd an (Int.gcd b c) := by
      simp [Int.gcd, ha_abs]
    rw [← h1, ← h2, hprim]
  have hne_mod : ((bn * bn + d) % (4 * an) != 0) = false := by simp [hmod]
  dsimp only at hb_all
  simp only [han_notle1, ↓reduceIte, hne_mod, Bool.false_eq_true, hdiv, hnotc,
    List.any_eq_true] at hb_all
  rcases hb_all with ⟨p, hp_mem, hp_cond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hp_cond
  rcases hp_cond with ⟨⟨hpa, hpb⟩, hpc⟩
  have hp_gt1 : 1 < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl <;> omega
  have hdvd : p ∣ Nat.gcd an (Nat.gcd bn cn) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpa)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpb) (Nat.dvd_of_mod_eq_zero hpc))
  rw [hgcd_nat] at hdvd
  have hp1 : p ≤ 1 := Nat.le_of_dvd one_pos hdvd
  omega

/-- For a reduced primitive form with `a = 1`, we have `(b, c) = (0, -D/4)` when `D` is even
and `(b, c) = (1, (1 - D)/4)` when `D` is odd. -/
theorem reduced_form_of_a_eq_one {D b c : ℤ} (hba : |b| ≤ 1)
    (hbd : |b| = 1 → 0 ≤ b) (hdisc : b ^ 2 - 4 * 1 * c = D) :
    (b = 0 ∧ D = -4 * c) ∨ (b = 1 ∧ D = 1 - 4 * c) := by
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by
    have := abs_le.1 hba
    omega
  rcases hb_cases with rfl | rfl | rfl
  · exfalso; have := hbd (by norm_num); omega
  · left; exact ⟨rfl, by linarith⟩
  · right; exact ⟨rfl, by linarith⟩

end SerreUniformity
