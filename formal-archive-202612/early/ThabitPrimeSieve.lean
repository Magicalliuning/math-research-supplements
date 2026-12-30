import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.FieldTheory.Finite.Basic

/-! Limitations of sieving the three numbers in Thābit ibn Qurra's rule. -/

namespace ThabitPrimeSieve

open ThabitNumber

def third (n : ℕ) : ℕ := 9 * 2 ^ (2 * n - 1) - 1

/-- The exact necessary residue classes left by the four primes 5, 7, 11, 13. -/
def residues60 : List ℕ := [4, 7, 11, 16, 19, 28, 31, 35, 40, 47, 55, 59]

set_option maxRecDepth 8192 in
theorem necessary_mod_sixty {n : ℕ} (hn : 7 < n)
    (hP : (thabitNumber (n-1)).Prime) (hQ : (thabitNumber n).Prime)
    (hR : (third n).Prime) : n % 60 ∈ residues60 := by
  let a : ℕ := 2 ^ (n-1)
  have ha : 128 ≤ a := by
    change 2^7 ≤ (2:ℕ)^(n-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^n = 2*a := by
    calc (2:ℕ)^n = 2 ^ ((n-1)+1) := by congr 1; omega
         _ = 2*a := by rw [pow_succ]; exact Nat.mul_comm _ _
  have hh : 2 ^ (2*n-1) = 2*a^2 := by
    calc (2:ℕ)^(2*n-1) = 2 ^ ((n-1)*2+1) := by congr 1; omega
         _ = 2*a^2 := by rw [pow_succ, pow_mul]; exact Nat.mul_comm _ _
  have hp1 : thabitNumber (n-1)+1 = 3*a := by unfold thabitNumber; change 3*a-1+1=3*a; omega
  have hq1 : thabitNumber n+1 = 6*a := by unfold thabitNumber; rw [he]; omega
  have hr1 : third n+1 = 18*a^2 := by
    unfold third; rw [hh]; have := Nat.pow_pos (by omega : 0<a) (n:=2); omega
  have har : 128 ≤ a^2 := ha.trans (by rw [pow_two]; exact Nat.le_mul_self a)
  have unit (u : ZMod 5005) (v : ℕ) (hv : v.Prime) (hlt : 13 < v)
      (hu : u = v) : IsUnit u := by
    rw [hu, ZMod.isUnit_iff_coprime]
    exact hv.coprime_iff_not_dvd.mpr (by
      intro hd
      have hfac : (5005:ℕ) = 5*7*11*13 := by decide
      rw [hfac] at hd
      simp only [hv.dvd_mul] at hd
      rcases hd with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega)
  let x : ZMod 5005 := (2 : ZMod 5005)^n
  have xeq : x = 2 * (a : ZMod 5005) := by
    simpa only [x, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod 5005)) he
  have hpz : (thabitNumber (n-1) : ZMod 5005) + 1 = 3 * (a : ZMod 5005) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun t : ℕ => (t : ZMod 5005)) hp1
  have hqz : (thabitNumber n : ZMod 5005) + 1 = 6 * (a : ZMod 5005) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun t : ℕ => (t : ZMod 5005)) hq1
  have hrz : (third n : ZMod 5005) + 1 = 18 * (a : ZMod 5005)^2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun t : ℕ => (t : ZMod 5005)) hr1
  have ht : IsUnit (2:ZMod 5005) := (ZMod.isUnit_iff_coprime 2 5005).2 (by decide)
  have uP : IsUnit (3*x-2) := by
    rw [show 3*x-2 = 2*(thabitNumber (n-1):ZMod 5005) by rw [xeq]; linear_combination -2*hpz]
    exact ht.mul (unit _ _ hP (by omega) rfl)
  have uQ : IsUnit (3*x-1) := by
    apply unit _ _ hQ (by omega); rw [xeq]; linear_combination -hqz
  have uR : IsUnit (9*x^2-2) := by
    rw [show 9*x^2-2 = 2*(third n:ZMod 5005) by rw [xeq]; linear_combination -2*hrz]
    exact ht.mul (unit _ _ hR (by omega) rfl)
  have periodic : x = (2 : ZMod 5005)^(n%60) := by
    dsimp [x]; conv_lhs => rw [← Nat.mod_add_div n 60, pow_add, pow_mul]
    rw [show (2:ZMod 5005)^60 = 1 by decide +kernel, one_pow, mul_one]
  have cop {z : ZMod 5005} (h : IsUnit z) : z.val.Coprime 5005 :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val])
  have table : ∀ j : Fin 60, let y := (2:ZMod 5005)^j.val
      (3*y-2).val.Coprime 5005 → (3*y-1).val.Coprime 5005 →
      (9*y^2-2).val.Coprime 5005 → j.val ∈ residues60 := by decide +kernel
  exact table ⟨n%60, Nat.mod_lt _ (by decide)⟩ (periodic ▸ cop uP)
    (periodic ▸ cop uQ) (periodic ▸ cop uR)

/-- A cutoff and a lower bound for the exponent may be chosen independently. -/
theorem escape (B N : ℕ) : ∃ n > N, 7 < n ∧ ∀ p ≤ B, p.Prime →
    ¬ p ∣ thabitNumber (n - 1) ∧ ¬ p ∣ thabitNumber n ∧ ¬ p ∣ third n := by
  let m := (N + 10) * B.factorial
  have hm : N + 10 ≤ m := by
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  let n := m - 1
  have hn : n + 1 = m := by dsimp [n]; omega
  have hn₂ : 2 ≤ n := by omega
  refine ⟨n, by omega, by omega, ?_⟩
  intro p hpB hp
  by_cases hp₂ : p = 2
  · subst p
    have he : n - 1 = (n - 2) + 1 := by omega
    have hf : n = (n - 1) + 1 := by omega
    have hg : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have odd_form (a k : ℕ) (ha : 0 < a) : ¬ 2 ∣ a * 2 ^ (k+1) - 1 := by
      rw [pow_succ, ← Nat.mul_assoc]
      have := Nat.mul_pos ha (Nat.two_pow_pos k)
      omega
    exact ⟨by unfold thabitNumber; rw [he]; exact odd_form 3 _ (by decide),
      by unfold thabitNumber; rw [hf]; exact odd_form 3 _ (by decide),
      by unfold third; rw [hg]; exact odd_form 9 _ (by decide)⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hd : p - 1 ∣ m := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)) _
  obtain ⟨k, hk⟩ := hd
  have hpow : (2 : ZMod p) ^ (n+1) = 1 := by
    rw [hn, hk, pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
  set a : ZMod p := 2 ^ (n-1) with ha
  have hfour : 4 * a = 1 := by
    have he : n+1 = (n-1)+2 := by omega
    rw [he, pow_add, pow_two] at hpow
    linear_combination hpow
  have hpform : (thabitNumber (n-1) : ZMod p) = 3*a-1 := by
    unfold thabitNumber
    rw [Nat.cast_sub (by have := Nat.two_pow_pos (n-1); omega)]
    push_cast
    rfl
  have hqform : (thabitNumber n : ZMod p) = 6*a-1 := by
    unfold thabitNumber
    rw [Nat.cast_sub (by have := Nat.two_pow_pos n; omega)]
    push_cast
    rw [show n = (n-1)+1 by omega, pow_succ, ← ha]
    ring
  have hrform : (third n : ZMod p) = 18*a^2-1 := by
    unfold third
    rw [Nat.cast_sub (by have := Nat.two_pow_pos (2*n-1); omega)]
    push_cast
    rw [show 2*n-1 = (n-1)*2+1 by omega, pow_succ, pow_mul, ← ha]
    ring
  have hP : 4 * (thabitNumber (n-1) : ZMod p) = -1 := by
    rw [hpform]; linear_combination 3 * hfour
  have hQ : 2 * (thabitNumber n : ZMod p) = 1 := by
    rw [hqform]; linear_combination 3 * hfour
  have hR : 8 * (third n : ZMod p) = 1 := by
    rw [hrform]; linear_combination (36*a+9) * hfour
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · simp [(ZMod.natCast_eq_zero_iff _ _).2 h] at hP
  · simp [(ZMod.natCast_eq_zero_iff _ _).2 h] at hQ
  · simp [(ZMod.natCast_eq_zero_iff _ _).2 h] at hR

#print axioms necessary_mod_sixty
#print axioms escape

end ThabitPrimeSieve
