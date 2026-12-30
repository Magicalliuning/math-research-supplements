import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An elementary sieve for order discriminants

For discriminant -d, if a form [p^k,b,c] is primitive and represents a
principal class, its leading coefficient is the principal norm of a
primitive pair. A nonreal pair gives a norm at least d/4, and a real
primitive pair gives 1. We isolate the resulting obstruction, using only
the exponents one, two and three. This file proves its consequences.
-/

namespace SerreUniformity

def SmallFormObstruction (d : ℕ) : Prop :=
  ∀ p k b c : ℕ, p.Prime → 1 ≤ k → k ≤ 3 → 4 * p ^ k < d →
    4 * p ^ k * c = b ^ 2 + d → p ∣ b ∧ p ∣ c

/-- Seven local tests cover the even discriminants. For d>28
the leading coefficients 2, 4 and 8 suffice to rule out every even d. -/
theorem even_small_forms {d : ℕ} (h : SmallFormObstruction d)
    (h4 : d % 4 = 0) (hd : 0 < d) :
    d = 4 ∨ d = 8 ∨ d = 12 ∨ d = 16 ∨ d = 28 := by
  have f := fun k b c => h 2 k b c (by decide)
  have h1 := f 1 0 (d / 8) (by decide) (by decide)
  have h2 := f 1 2 ((d + 4) / 8) (by decide) (by decide)
  have h3 := f 2 0 (d / 16) (by decide) (by decide)
  have h5 := f 2 4 ((d + 16) / 16) (by decide) (by decide)
  have h6 := f 2 2 ((d + 4) / 16) (by decide) (by decide)
  have h7 := f 3 2 ((d + 4) / 32) (by decide) (by decide)
  have h8 := f 3 6 ((d + 36) / 32) (by decide) (by decide)
  norm_num at h1 h2 h3 h5 h6 h7 h8
  omega

private theorem residue_three {p m : ℕ} (h : p * m % 4 = 3) :
    (p % 4 = 1 ∧ m % 4 = 3) ∨ (p % 4 = 3 ∧ m % 4 = 1) := by
  rw [Nat.mul_mod] at h
  have h1 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases h1 with e|e|e|e <;> rw [e] at h <;> omega

/-- For odd d > 28 the first two powers of the least prime divisor alone
rule out composite d. In the repeated-prime case two test forms have last
coefficients differing by 2. -/
theorem prime_of_small_forms {d : ℕ} (h : SmallFormObstruction d)
    (h4 : d % 4 = 3) (hd : 28 < d) : d.Prime := by
  by_contra hn
  let p := d.minFac
  let m := d / p
  have hp : p.Prime := Nat.minFac_prime (n := d) (by omega)
  have hp2 := hp.two_le
  have hpm : p ≤ m := Nat.minFac_le_div (n := d) (by omega) hn
  have eq : p * m = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have hres := residue_three (show p * m % 4 = 3 by rw [eq]; exact h4)
  have hp3 : 3 ≤ p := by omega
  have hm : 4 < m := by
    by_contra! hle
    have := Nat.mul_le_mul (hpm.trans hle) hle
    omega
  have hsmall : 4 * p ^ 1 < d := by
    rw [pow_one, ← eq, mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left hm hp.pos
  have hsum : 4 * ((p + m) / 4) = p + m := by omega
  have hdiv : p ∣ (p + m) / 4 := by
    refine (h p 1 p _ hp le_rfl (by decide) hsmall ?_).2
    rw [pow_one, ← eq]
    rw [mul_comm 4 p, mul_assoc, hsum, mul_add, sq]
  have hpm' : p ∣ m := by
    have hh : p ∣ p + m := by rw [← hsum]; exact dvd_mul_of_dvd_right hdiv 4
    exact (Nat.dvd_add_right (dvd_refl p)).mp hh
  obtain ⟨n, he⟩ := hpm'
  have hr : n % 4 = 3 := by
    have hsq : p * p % 4 = 1 := by
      rw [Nat.mul_mod]
      rcases hres with e|e <;> rw [e.1] <;> decide
    have e : (p * p * n) % 4 = 3 := by rw [mul_assoc, ← he, eq]; exact h4
    rw [Nat.mul_mod, hsq, one_mul, Nat.mod_mod] at e
    exact e
  have hd' : d = p ^ 2 * n := by rw [sq, mul_assoc, ← he, eq]
  have hn4 : 4 < n := by
    by_contra! hn4
    have hn3 : n = 3 := by omega
    have div : 3 ∣ d := by rw [hd', hn3]; exact dvd_mul_left _ _
    have hp_le : p ≤ 3 := Nat.minFac_le_of_dvd (by decide) div
    have hbound := Nat.mul_le_mul (Nat.mul_le_mul hp_le hp_le) hn3.le
    rw [← sq, ← hd'] at hbound
    omega
  have hs : 4 * p ^ 2 < d := by
    rw [hd', mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left hn4 (pow_pos hp.pos _)
  let c := (n + 1) / 4
  have hc : 4 * c = n + 1 := by unfold c; omega
  have h1 : p ∣ c := by
    refine (h p 2 p c hp (by decide) (by decide) hs ?_).2
    rw [hd']
    rw [mul_comm 4 (p ^ 2), mul_assoc, hc]; ring
  have h2 : p ∣ c + 2 := by
    refine (h p 2 (3 * p) (c + 2) hp (by decide) (by decide) hs ?_).2
    rw [hd']
    rw [mul_comm 4 (p ^ 2), mul_assoc, mul_add 4 c 2, hc]; ring
  have hh := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h1).mp h2)
  omega

theorem discriminant_shape {d : ℕ} (hd : 0 < d) (hm : d % 4 = 0 ∨ d % 4 = 3)
    (h : SmallFormObstruction d) :
    d ∈ ([3, 4, 7, 8, 11, 12, 16, 19, 27, 28] : List ℕ) ∨
      (28 < d ∧ d.Prime ∧ d % 8 = 3) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hm with hm | hm
  · have := even_small_forms h hm hd
    omega
  · have h2 := h 2 1 1 ((1 + d) / 8) (by decide) le_rfl (by decide)
    norm_num at h2
    by_cases hgt : 28 < d
    · exact Or.inr ⟨hgt, prime_of_small_forms h hm hgt, by omega⟩
    · left; omega

#print axioms discriminant_shape
end SerreUniformity
