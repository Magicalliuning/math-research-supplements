import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
# Avoiding finitely many primes in a primitive quadratic form

For a prime power A = p^k fix the second coordinate to be 1 if p=2
and 2 otherwise. This choice handles the prime 2 and stays prime to p.
Three local evaluations at the first coordinates 0,1,2 then suffice.
-/
namespace SerreUniformity

def formValue (a b c x y : ℕ) := a * x ^ 2 + b * x * y + c * y ^ 2

theorem avoid_one_prime {p k b c y : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hy : y = if p = 2 then 1 else 2) (hpy : ¬ p ∣ y)
    (hprim : ¬ (p ∣ b ∧ p ∣ c)) (l : ℕ) (hl : l.Prime) :
    ∃ x : ℕ, ¬ l ∣ formValue (p ^ k) b c x y := by
  by_contra! bad
  have h0 := bad 0
  have h1 := bad 1
  have h2 := bad 2
  simp only [formValue, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, one_pow,
    mul_one] at h0 h1 h2
  have htwice : l ∣ 2 * p ^ k := by
    have e : p ^ k * 2 ^ 2 + b * 2 * y + c * y ^ 2 + c * y ^ 2 =
        2 * p ^ k + 2 * (p ^ k + b * y + c * y ^ 2) := by ring
    have ht := dvd_add h2 h0
    rw [e] at ht
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h1 2)).mp ht
  by_cases hpl : l ∣ p ^ k
  · have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hpl)
    subst l
    have hc := (hp.dvd_mul.mp h0).resolve_right (fun h => hpy (hp.dvd_of_dvd_pow h))
    have hby := (Nat.dvd_add_right hpl).mp ((Nat.dvd_add_left h0).mp h1)
    exact hprim ⟨(hp.dvd_mul.mp hby).resolve_right hpy, hc⟩
  · have hl2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
      ((hl.dvd_mul.mp htwice).resolve_right hpl)
    subst l
    have hne : p ≠ 2 := by
      intro e
      exact hpl (dvd_pow (show 2 ∣ p by rw [e]) hk.ne')
    have hy2 : y = 2 := by simp [hy, hne]
    have hby : 2 ∣ b * y := by rw [hy2]; exact dvd_mul_left _ _
    exact hpl ((Nat.dvd_add_left hby).mp ((Nat.dvd_add_left h0).mp h1))

theorem avoid_small_primes {p k b c : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hprim : ¬ (p ∣ b ∧ p ∣ c)) (B : ℕ) :
    ∃ x y : ℕ, 0 < y ∧ y ≤ 2 ∧ ¬ p ∣ y ∧
      ∀ l : ℕ, l.Prime → l ≤ B → ¬ l ∣ formValue (p ^ k) b c x y := by
  let y := if p = 2 then 1 else 2
  have hpy : ¬ p ∣ y := by
    have := hp.two_le
    by_cases e : p = 2
    · simp [y, e]
    · have hy : y = 2 := ite_eq_right e
      rw [hy]
      exact fun h => e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have ex (l : ℕ) : ∃ x, l.Prime → ¬ l ∣ formValue (p ^ k) b c x y := by
    by_cases hl : l.Prime
    · obtain ⟨x, hx⟩ := avoid_one_prime hp hk rfl hpy hprim l hl
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => False.elim (hl h)⟩
  choose f hf using ex
  let S := (Finset.range (B + 1)).filter Nat.Prime
  have prime (l) (hl : l ∈ S) : Nat.Prime l := (Finset.mem_filter.mp hl).2
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset f id S
    (fun l hl => (prime l hl).ne_zero)
    (fun i hi j hj ne => (Nat.coprime_primes (prime i hi) (prime j hj)).mpr ne)
  refine ⟨x, y, by unfold y; split <;> decide, by unfold y; split <;> decide, hpy, ?_⟩
  intro l hl hB hdiv
  have h : x ≡ f l [MOD l] :=
    hx l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩)
  have he : formValue (p ^ k) b c x y ≡ formValue (p ^ k) b c (f l) y [MOD l] :=
    (((h.pow 2).mul_left _).add ((h.mul_left _).mul_right _)).add_right _
  exact hf l hl (Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))

#print axioms avoid_small_primes
end SerreUniformity
