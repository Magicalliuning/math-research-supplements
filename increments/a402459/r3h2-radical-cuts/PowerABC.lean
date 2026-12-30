
import OAI.NumberTheory.ABC.FiniteObstruction
import OAI.NumberTheory.ABC.Rational.Reduction
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Numerical form of ABC from the bundled rational reduction.
Adapted by Liuning Peng from the author's A402459 ShortOrderABC Solution.lean.
OpenAI Codex assisted. OAI dependency and sources are identified in the README.
-/
namespace ChordABC
open OAI.NumberTheory.ABC

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_one : radical 1 = 1 := by
  simp [radical]

theorem radical_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  simp [radical, hp.primeFactors]

theorem radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  have hd : radical n ∣ n := by
    unfold radical
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hne)
    · intro p hp
      exact Nat.dvd_of_mem_primeFactors hp
  exact Nat.le_of_dvd hn hd

theorem radical_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m * n) ≤ radical m * radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hinter : 1 ≤ (m.primeFactors ∩ n.primeFactors).prod id :=
    Nat.succ_le_of_lt (Finset.prod_pos fun _ hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  exact (Nat.le_mul_of_pos_right _ hinter).trans_eq h

theorem radical_pow_le {n : ℕ} (e : ℕ) : radical (n ^ e) ≤ radical n := by
  cases e with
  | zero =>
    simpa [radical_one] using Nat.succ_le_of_lt (radical_pos n)
  | succ k =>
    unfold radical
    rw [Nat.primeFactors_pow n (Nat.succ_ne_zero k)]

theorem abc_conjecture : Conjecture :=
  OAI.NumberTheory.ABC.Rational.reduction finite_obstruction

/-- Power-form finiteness deduction from `OAI.NumberTheory.ABC.Conjecture`:
for any `m ≥ 1` and `K ≥ 1`, coprime triples `a + b = c` satisfying
`radical (a * b * c) ^ (m + 1) ≤ K * c ^ m` have uniformly bounded `c`. -/
theorem abc_power_bound {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∃ C0 : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      radical (a * b * c) ^ (m + 1) ≤ K * c ^ m → c ≤ C0 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le zero_lt_one hm)
  let ε : ℝ := 1 / (2 * (m : ℝ))
  have hε : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := by
    have h2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact div_le_one_of_le₀ h2m (by positivity)
  obtain ⟨Kabc, hKabc_pos, hKabc⟩ := abc_conjecture ε hε
  let Kr : ℝ := (K : ℝ)
  let B : ℝ := Kabc * (Kr * Kabc ^ m) ^ 4
  refine ⟨⌈B⌉₊, ?_⟩
  intro a b c ha hb hab hcop hrad
  have hc : 0 < c := by omega
  let R : ℝ := (radical (a * b * c) : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr (radical_pos (a * b * c))
  have hR_pos : (0 : ℝ) < R := zero_lt_one.trans_le hR_ge1
  have habc : (c : ℝ) ≤ Kabc * R ^ (1 + ε) := hKabc a b c ha hb hc hab hcop
  have hcm : (c : ℝ) ^ m ≤ Kabc ^ m * R ^ ((m : ℝ) * (1 + ε)) := by
    calc (c : ℝ) ^ m
        ≤ (Kabc * R ^ (1 + ε)) ^ m := pow_le_pow_left₀ (by positivity) habc m
      _ = Kabc ^ m * (R ^ (1 + ε)) ^ m := mul_pow _ _ _
      _ = Kabc ^ m * R ^ ((1 + ε) * (m : ℝ)) := by
            rw [← Real.rpow_natCast (R ^ (1 + ε)) m, ← Real.rpow_mul hR_pos.le]
      _ = Kabc ^ m * R ^ ((m : ℝ) * (1 + ε)) := by ring_nf
  have hradR : R ^ (m + 1) ≤ Kr * (c : ℝ) ^ m := by
    dsimp [R, Kr]; exact_mod_cast hrad
  have hexp : (m : ℝ) * (1 + ε) + (1 / 2 : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    simp only [ε, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hR_half_le : R ^ (1 / 2 : ℝ) ≤ Kr * Kabc ^ m := by
    have h1 : R ^ ((m : ℝ) * (1 + ε)) * R ^ (1 / 2 : ℝ) ≤
        R ^ ((m : ℝ) * (1 + ε)) * (Kr * Kabc ^ m) := by
      calc R ^ ((m : ℝ) * (1 + ε)) * R ^ (1 / 2 : ℝ)
          = R ^ ((m : ℝ) * (1 + ε) + (1 / 2 : ℝ)) := (Real.rpow_add hR_pos _ _).symm
        _ = R ^ ((m + 1 : ℕ) : ℝ) := by rw [hexp]
        _ = R ^ (m + 1) := Real.rpow_natCast R (m + 1)
        _ ≤ Kr * (c : ℝ) ^ m := hradR
        _ ≤ Kr * (Kabc ^ m * R ^ ((m : ℝ) * (1 + ε))) := by
              exact mul_le_mul_of_nonneg_left hcm (by positivity)
        _ = R ^ ((m : ℝ) * (1 + ε)) * (Kr * Kabc ^ m) := by ring
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hR_pos _)
  have hR_le : R ≤ (Kr * Kabc ^ m) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_pos_of_pos hR_pos _).le hR_half_le 2
    conv_lhs at hsq => rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    norm_num at hsq
    exact hsq
  have hR_rpow_le : R ^ (1 + ε) ≤ R ^ 2 := by
    calc R ^ (1 + ε)
        ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
      _ = R ^ 2 := by exact_mod_cast Real.rpow_natCast R 2
  have hc_le_B : (c : ℝ) ≤ B := by
    calc (c : ℝ)
        ≤ Kabc * R ^ (1 + ε) := habc
      _ ≤ Kabc * R ^ 2 := mul_le_mul_of_nonneg_left hR_rpow_le hKabc_pos.le
      _ ≤ Kabc * ((Kr * Kabc ^ m) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hR_le 2) hKabc_pos.le
      _ = B := by dsimp [B]; ring
  exact Nat.cast_le.mp (hc_le_B.trans (Nat.le_ceil B))

end ChordABC
