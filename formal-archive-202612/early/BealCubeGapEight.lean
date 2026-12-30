import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fixed cube `8 = 2³` in the branch where `3 ∣ c`. -/

namespace BealCubeGapEight

/-- The positive-natural-number statement of Nagell used as a literature input. -/
def Nagell : Prop :=
  ∀ {t y n : ℕ}, 0 < t → 0 < y → 2 < n → 3*t^2 + 1 ≠ y^n

private theorem cube_mod_three (v : ℕ) : v^3 % 3 = v % 3 := by
  rw [Nat.pow_mod]
  rcases (show v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 by omega) with h | h | h <;>
    norm_num [h]

private theorem prime_eq_of_dvd_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q^2) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

/-- In both factorizations `a` is odd and `j² = a*b + 1`.
Thus `3j²+1` is coprime to three and any common prime with `a` divides four. -/
private theorem exclude_product (nagell : Nagell) {j a b c n : ℕ} (hj : 0 < j)
    (ha : Odd a) (hn : 2 < n) (hab : j^2 = a*b + 1)
    (product : (3*j^2+1)*(9*a) = c^n) : False := by
  have cop : (3*j^2+1).Coprime (9*a) := by
    apply Nat.coprime_of_dvd
    intro p hp pf pd
    rcases hp.dvd_mul.mp pd with p9 | pa
    · obtain rfl := prime_eq_of_dvd_square hp (by decide : Nat.Prime 3) p9
      omega
    · have pprod : p ∣ 3*(a*b) := (pa.trans (dvd_mul_right a b)).trans (dvd_mul_left (a*b) 3)
      have pf' : p ∣ 3*(a*b)+4 := by
        rw [hab, show 3*(a*b+1)+1 = 3*(a*b)+4 by omega] at pf
        exact pf
      have p4 : p ∣ 4 := (Nat.dvd_add_iff_right pprod).mpr pf'
      obtain rfl := prime_eq_of_dvd_square hp Nat.prime_two p4
      have odd := Nat.odd_iff.mp ha
      omega
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ)
    (show IsUnit (Nat.gcd (3*j^2+1) (9*a)) by rw [cop.gcd_eq_one]; exact isUnit_one) product
  have ypos : 0 < y := by
    by_contra! h
    have y0 : y = 0 := by omega
    rw [y0, zero_pow (by omega : n ≠ 0)] at hy
    omega
  exact nagell hj ypos hn hy

/-- All three placements of `8`, in the order summand, total, summand.
Oddness already implies positivity of `v`. -/
theorem fixed_eight (nagell : Nagell) {v c n : ℕ} (hv : Odd v) (hc : 3 ∣ c) (hn : 2 < n) :
    (8 + v^3 ≠ c^n) ∧ (v^3 + c^n ≠ 8) ∧ (8 + c^n ≠ v^3) := by
  have three : 3 ∣ c^n := hc.trans (dvd_pow_self c (by omega : n ≠ 0))
  have largeDiv : 27 ∣ c^n := (Nat.pow_dvd_pow 3 (show 3 ≤ n by omega)).trans
    (pow_dvd_pow_of_dvd hc n)
  have odd := Nat.odd_iff.mp hv
  refine ⟨?_, ?_, ?_⟩
  · intro eqn
    have rem : (8 + v^3) % 3 = 0 := eqn ▸ Nat.mod_eq_zero_of_dvd three
    rw [Nat.add_mod, cube_mod_three] at rem
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = 3*j+1 := ⟨v/3, by omega⟩
    cases j with
    | zero =>
      change 9 = c^n at eqn
      omega
    | succ d =>
      apply exclude_product nagell (j := d+1) (a := d+2) (b := d) (c := c)
        (by omega) (Nat.odd_iff.mpr (by omega)) hn (by ring)
      calc
        (3*(d+1)^2+1)*(9*(d+2)) = 8+(3*(d+1)+1)^3 := by ring
        _ = c^n := eqn
  · intro eqn
    have small : v < 3 := by
      by_contra! h
      have lower := Nat.pow_le_pow_left h 3
      omega
    obtain rfl : v = 1 := by omega
    change 1 + c^n = 8 at eqn
    omega
  · intro eqn
    have rem : v^3 % 3 = 2 := by
      rw [← eqn, Nat.add_mod, Nat.mod_eq_zero_of_dvd three]
    rw [cube_mod_three] at rem
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = 3*d+2 := ⟨v/3, by omega⟩
    apply exclude_product nagell (j := d+1) (a := d) (b := d+2) (c := c)
      (by omega) (Nat.odd_iff.mpr (by omega)) hn (by ring)
    nlinarith only [eqn]

end BealCubeGapEight
