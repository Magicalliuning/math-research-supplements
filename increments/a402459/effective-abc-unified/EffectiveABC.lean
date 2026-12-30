import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Explicit effective ABC interface and power-form radical cuts

Liuning Peng (@Magicalliuning), 29 December 2026.

Pure Mathlib on Lean 4.33.1 with zero external ABC dependencies and zero custom axioms.

The definitions `natRadical`, `NatAt`, `AbcQEff`, `tower`, and `AbcQTower` match
`AbcVojtaHyperbolicity.{natRadical, NatAt, AbcQEff, tower, AbcQTower}` from
`constantterm/gln` verbatim, so every theorem here is an unconditional Lean 4.33.1
implication from effective ABC that specializes immediately to a closed-form
explicit threshold whenever `NatAt`, `AbcQEff`, or `AbcQTower` is supplied.
-/

namespace EffectiveABC

/-- Product of distinct prime factors of `m` (matches `AbcVojtaHyperbolicity.natRadical`). -/
def natRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Explicit `abc` bound at exponent `1 + ε` and constant `K`
(matches `AbcVojtaHyperbolicity.NatAt`). -/
def NatAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Effective `abc` over `ℚ` with a computable constant function `K`
(matches `AbcVojtaHyperbolicity.AbcQEff`). -/
def AbcQEff : Prop :=
  ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NatAt (1 / (n + 1)) (K n)

/-- Base-2 power tower of height `h` starting from `x`
(matches `AbcVojtaHyperbolicity.tower`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Explicit tower-bounded effective `abc` over `ℚ`
(matches `AbcVojtaHyperbolicity.AbcQTower`). -/
def AbcQTower : Prop :=
  ∀ n : ℕ, NatAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

/-- Explicit `AbcQTower` constant at `ε = 1 / (2 * m)`. -/
def towerK (m : ℕ) : ℕ := tower 10 (2 ^ 15 * (2 * m + 1))

theorem towerK_pos (m : ℕ) : 1 ≤ towerK m := by
  dsimp [towerK, tower]
  exact Nat.one_le_two_pow

theorem natAt_of_tower (ht : AbcQTower) {m : ℕ} (hm : 1 ≤ m) :
    NatAt (1 / (2 * (m : ℝ))) (towerK m : ℝ) := by
  have h := ht (2 * m - 1)
  have h1 : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2m]
    push_cast
    ring
  have h2 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  rw [h1, h2] at h
  exact h

theorem natAt_of_eff {K : ℕ → ℕ} (hK : ∀ n : ℕ, NatAt (1 / (n + 1)) (K n))
    {m : ℕ} (hm : 1 ≤ m) :
    NatAt (1 / (2 * (m : ℝ))) (K (2 * m - 1) : ℝ) := by
  have h := hK (2 * m - 1)
  have h1 : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2m]
    push_cast
    ring
  rw [h1] at h
  exact h

/-! ### Basic properties of `natRadical` -/

theorem natRadical_pos (n : ℕ) : 0 < natRadical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem natRadical_one : natRadical 1 = 1 := by
  simp [natRadical]

theorem natRadical_prime {p : ℕ} (hp : p.Prime) : natRadical p = p := by
  simp [natRadical, hp.primeFactors]

theorem natRadical_dvd_self {n : ℕ} : natRadical n ∣ n := by
  unfold natRadical
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  · intro p hp
    exact Nat.dvd_of_mem_primeFactors hp

theorem natRadical_le_self {n : ℕ} (hn : 0 < n) : natRadical n ≤ n :=
  Nat.le_of_dvd hn natRadical_dvd_self

theorem natRadical_dvd_le {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    natRadical d ≤ natRadical n := by
  unfold natRadical
  exact Finset.prod_le_prod_of_subset_of_one_le'
    (Nat.primeFactors_mono hd hn)
    (fun p hp _ => Nat.succ_le_of_lt (Nat.prime_of_mem_primeFactors hp).pos)

theorem natRadical_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    natRadical (m * n) ≤ natRadical m * natRadical n := by
  unfold natRadical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hinter : 1 ≤ (m.primeFactors ∩ n.primeFactors).prod id :=
    Nat.succ_le_of_lt (Finset.prod_pos fun _ hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  exact (Nat.le_mul_of_pos_right _ hinter).trans_eq h

theorem natRadical_pow_le {n : ℕ} (e : ℕ) : natRadical (n ^ e) ≤ natRadical n := by
  cases e with
  | zero =>
    simpa [natRadical_one] using Nat.succ_le_of_lt (natRadical_pos n)
  | succ k =>
    unfold natRadical
    rw [Nat.primeFactors_pow n (Nat.succ_ne_zero k)]

theorem natRadical_two_mul_sq_le (u : ℕ) (hu : 0 < u) :
    natRadical (2 * u ^ 2) ≤ 2 * u := by
  have h1 := natRadical_mul_le (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero 2 hu.ne')
  have h2 : natRadical 2 = 2 := natRadical_prime Nat.prime_two
  have h3 : natRadical (u ^ 2) ≤ u := (natRadical_pow_le 2).trans (natRadical_le_self hu)
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_left 2 h3)

theorem mul_natRadical_le_of_sq_dvd {d n : ℕ} (hn : 0 < n) (hd : d ^ 2 ∣ n) :
    d * natRadical n ≤ n := by
  obtain ⟨q, rfl⟩ := hd
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    simp [hd0] at hn
  have hq_pos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    simp [hq0] at hn
  have h1 := natRadical_mul_le (pow_ne_zero 2 hd_pos.ne') hq_pos.ne'
  have h2 : natRadical (d ^ 2) ≤ d := (natRadical_pow_le 2).trans (natRadical_le_self hd_pos)
  have h3 : natRadical q ≤ q := natRadical_le_self hq_pos
  have h4 : natRadical (d ^ 2 * q) ≤ d * q := h1.trans (Nat.mul_le_mul h2 h3)
  calc d * natRadical (d ^ 2 * q)
      ≤ d * (d * q) := Nat.mul_le_mul_left d h4
    _ = d ^ 2 * q := by ring

theorem mul_natRadical_le_of_pow3_sq_dvd {k d n : ℕ} (hn : 0 < n) (h : 3 ^ k * d ^ 2 ∣ n) :
    3 ^ k * d * natRadical n ≤ 3 * n := by
  obtain ⟨q, rfl⟩ := h
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    simp [hd0] at hn
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    simp [hq0] at hn
  have hp3 : (3 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by decide)
  have h1 := natRadical_mul_le (mul_ne_zero hp3 (pow_ne_zero 2 hd_pos.ne')) hq_pos.ne'
  have h2 := natRadical_mul_le hp3 (pow_ne_zero 2 hd_pos.ne')
  have h3 : natRadical (3 ^ k) ≤ 3 :=
    (natRadical_pow_le k).trans_eq (natRadical_prime Nat.prime_three)
  have h4 : natRadical (d ^ 2) ≤ d := (natRadical_pow_le 2).trans (natRadical_le_self hd_pos)
  have h5 : natRadical q ≤ q := natRadical_le_self hq_pos
  have h6 : natRadical (3 ^ k * d ^ 2 * q) ≤ 3 * d * q := by
    calc natRadical (3 ^ k * d ^ 2 * q)
        ≤ natRadical (3 ^ k * d ^ 2) * natRadical q := h1
      _ ≤ (natRadical (3 ^ k) * natRadical (d ^ 2)) * natRadical q :=
            Nat.mul_le_mul_right _ h2
      _ ≤ (3 * d) * q := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
  calc 3 ^ k * d * natRadical (3 ^ k * d ^ 2 * q)
      ≤ 3 ^ k * d * (3 * d * q) := Nat.mul_le_mul_left _ h6
    _ = 3 * (3 ^ k * d ^ 2 * q) := by ring

/-! ### Explicit closed-form power bound from `NatAt` -/

/-- Explicit power-form effective `abc` deduction:
given `NatAt (1 / (2 * m)) K` (`m ≥ 1`, `K ≥ 1`), any coprime triple `a + b = c`
satisfying `natRadical (a * b * c) ^ (m + 1) ≤ A * c ^ m` obeys the closed-form bound
`c ≤ A ^ 3 * K ^ (3 * m + 1)`. -/
theorem effective_power_bound_nat {m K A a b c : ℕ}
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hNatAt : NatAt (1 / (2 * (m : ℝ))) (K : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (hab : a + b = c)
    (hrad : natRadical (a * b * c) ^ (m + 1) ≤ A * c ^ m) :
    c ≤ A ^ 3 * K ^ (3 * m + 1) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  let ε : ℝ := 1 / (2 * (m : ℝ))
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let R : ℝ := (natRadical (a * b * c) : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr (natRadical_pos (a * b * c))
  have hR_pos : (0 : ℝ) < R := zero_lt_one.trans_le hR_ge1
  have habc : (c : ℝ) ≤ (K : ℝ) * R ^ (1 + ε) := hNatAt a b c ha hb hcop hab
  have hcm : (c : ℝ) ^ m ≤ (K : ℝ) ^ m * R ^ ((m : ℝ) * (1 + ε)) := by
    calc (c : ℝ) ^ m
        ≤ ((K : ℝ) * R ^ (1 + ε)) ^ m := pow_le_pow_left₀ (by positivity) habc m
      _ = (K : ℝ) ^ m * (R ^ (1 + ε)) ^ m := mul_pow _ _ _
      _ = (K : ℝ) ^ m * R ^ ((1 + ε) * (m : ℝ)) := by
            rw [← Real.rpow_natCast (R ^ (1 + ε)) m, ← Real.rpow_mul hR_pos.le]
      _ = (K : ℝ) ^ m * R ^ ((m : ℝ) * (1 + ε)) := by ring_nf
  have hradR : R ^ (m + 1) ≤ (A : ℝ) * (c : ℝ) ^ m := by
    dsimp [R]; exact_mod_cast hrad
  have hexp : (m : ℝ) * (1 + ε) + (1 / 2 : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    simp only [ε, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hR_half_le : R ^ (1 / 2 : ℝ) ≤ (A : ℝ) * (K : ℝ) ^ m := by
    have h1 : R ^ ((m : ℝ) * (1 + ε)) * R ^ (1 / 2 : ℝ) ≤
        R ^ ((m : ℝ) * (1 + ε)) * ((A : ℝ) * (K : ℝ) ^ m) := by
      calc R ^ ((m : ℝ) * (1 + ε)) * R ^ (1 / 2 : ℝ)
          = R ^ ((m : ℝ) * (1 + ε) + (1 / 2 : ℝ)) := (Real.rpow_add hR_pos _ _).symm
        _ = R ^ ((m + 1 : ℕ) : ℝ) := by rw [hexp]
        _ = R ^ (m + 1) := Real.rpow_natCast R (m + 1)
        _ ≤ (A : ℝ) * (c : ℝ) ^ m := hradR
        _ ≤ (A : ℝ) * ((K : ℝ) ^ m * R ^ ((m : ℝ) * (1 + ε))) :=
              mul_le_mul_of_nonneg_left hcm (by positivity)
        _ = R ^ ((m : ℝ) * (1 + ε)) * ((A : ℝ) * (K : ℝ) ^ m) := by ring
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hR_pos _)
  have hR_32_eq : R ^ (3 / 2 : ℝ) = (R ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    norm_num
  have hR_rpow_le : R ^ (1 + ε) ≤ ((A : ℝ) * (K : ℝ) ^ m) ^ 3 := by
    calc R ^ (1 + ε)
        ≤ R ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
      _ = (R ^ (1 / 2 : ℝ)) ^ 3 := hR_32_eq
      _ ≤ ((A : ℝ) * (K : ℝ) ^ m) ^ 3 :=
            pow_le_pow_left₀ (Real.rpow_pos_of_pos hR_pos _).le hR_half_le 3
  have hc_le : (c : ℝ) ≤ ((A ^ 3 * K ^ (3 * m + 1) : ℕ) : ℝ) := by
    calc (c : ℝ)
        ≤ (K : ℝ) * R ^ (1 + ε) := habc
      _ ≤ (K : ℝ) * ((A : ℝ) * (K : ℝ) ^ m) ^ 3 :=
            mul_le_mul_of_nonneg_left hR_rpow_le (by positivity)
      _ = ((A ^ 3 * K ^ (3 * m + 1) : ℕ) : ℝ) := by
            push_cast; ring
  exact Nat.cast_le.mp hc_le

/-- Even-exponent specialization: if `D ^ 2 * natRadical (a * b * c) ^ 2 ≤ B * c ^ 3`
and `c ^ (m + 2) ≤ D ^ (2 * m + 2)`, then `NatAt (1 / (2 * (2 * m + 1))) K` forces
`c ≤ B ^ (3 * m + 3) * K ^ (6 * m + 4)`. -/
theorem effective_sq_radical_cut {m K B D a b c : ℕ}
    (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (hab : a + b = c)
    (hsq : D ^ 2 * natRadical (a * b * c) ^ 2 ≤ B * c ^ 3)
    (hdom : c ^ (m + 2) ≤ D ^ (2 * m + 2)) :
    c ≤ B ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  have hc_pos : 0 < c := by omega
  have hpow : (D ^ 2 * natRadical (a * b * c) ^ 2) ^ (m + 1) ≤ (B * c ^ 3) ^ (m + 1) :=
    Nat.pow_le_pow_left hsq (m + 1)
  have hlhs : (D ^ 2 * natRadical (a * b * c) ^ 2) ^ (m + 1) =
      D ^ (2 * m + 2) * natRadical (a * b * c) ^ (2 * m + 2) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
  have hrhs : (B * c ^ 3) ^ (m + 1) = c ^ (m + 2) * (B ^ (m + 1) * c ^ (2 * m + 1)) := by
    rw [mul_pow, ← pow_mul]
    have hexp : 3 * (m + 1) = (m + 2) + (2 * m + 1) := by omega
    rw [hexp, pow_add]; ring
  rw [hlhs, hrhs] at hpow
  have hstep : c ^ (m + 2) * natRadical (a * b * c) ^ (2 * m + 2) ≤
      c ^ (m + 2) * (B ^ (m + 1) * c ^ (2 * m + 1)) :=
    (Nat.mul_le_mul_right _ hdom).trans hpow
  have hrad : natRadical (a * b * c) ^ ((2 * m + 1) + 1) ≤ B ^ (m + 1) * c ^ (2 * m + 1) :=
    Nat.le_of_mul_le_mul_left hstep (pow_pos hc_pos (m + 2))
  have hres := effective_power_bound_nat (m := 2 * m + 1) (K := K) (A := B ^ (m + 1))
    (by omega) hK (Nat.one_le_pow (m + 1) B hB) hNatAt ha hb hcop hab hrad
  calc c ≤ (B ^ (m + 1)) ^ 3 * K ^ (3 * (2 * m + 1) + 1) := hres
    _ = B ^ (3 * m + 3) * K ^ (6 * m + 4) := by
          rw [← pow_mul, show (m + 1) * 3 = 3 * m + 3 by omega,
            show 3 * (2 * m + 1) + 1 = 6 * m + 4 by omega]

end EffectiveABC
