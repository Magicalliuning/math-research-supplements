import SharpDensity
import Shift

namespace SharpFour

open DenseSquare

/-- Direct application to any A402459 shifted-square word of arbitrary length `L`. -/
theorem long_word_sharp {w : List ℕ} {y : ℕ}
    (hd : ∀ d ∈ w, d ≤ 1) (hy : Nat.ofDigits 3 (w.map (· + 1)) = y ^ 2) :
    12 * demand' w.length * (support w.length y + 1) ^ 2 + 4 * demand' w.length ^ 2 ≤
      3 * ((support w.length y + 1) ^ 2) ^ 2 ∧
    14 * w.length ≤ 13 * (support w.length y + 1) ^ 2 + 238 ∧
    2 * w.length + wt1 ((w.length + 1) / 2) y ^ 2 ≤
      2 * support w.length y ^ 2 + wt1 ((w.length + 1) / 2) y + 2 * wt2 ((w.length + 1) / 2) y := by
  have h := shifted hd
  rw [hy] at h
  obtain ⟨h1, h2⟩ := dense_sharp h.1 h.2
  exact ⟨h1, h2, dense_digit_type h.1 h.2⟩

/-- Binary-root specialization (`y` has only ternary digits `{0, 1}`). -/
theorem long_word_binary {w : List ℕ} {y : ℕ}
    (hd : ∀ d ∈ w, d ≤ 1) (hy : Nat.ofDigits 3 (w.map (· + 1)) = y ^ 2)
    (h2 : wt2 ((w.length + 1) / 2) y = 0) :
    24 * demand' w.length * (support w.length y + 1) ^ 2 + 16 * demand' w.length ^ 2 ≤
      3 * ((support w.length y + 1) ^ 2) ^ 2 ∧
    28 * w.length ≤ 13 * (support w.length y + 1) ^ 2 + 476 := by
  have h := shifted hd
  rw [hy] at h
  exact dense_binary h.1 h.2 h2

/-- Arithmetic-window contrapositive: failing either sharp bound forces a first
interior digit `2` in `x²` at some index `2 ≤ i < L - 1`. -/
theorem first_sharp {L x y : ℕ}
    (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L) (hx : 2 * x ^ 2 < 3 ^ L)
    (hf : 3 * ((support L y + 1) ^ 2) ^ 2 <
        12 * demand' L * (support L y + 1) ^ 2 + 4 * demand' L ^ 2 ∨
      13 * (support L y + 1) ^ 2 + 238 < 14 * L) :
    ∃ i, 2 ≤ i ∧ i + 1 < L ∧ x ^ 2 / 3 ^ i % 3 = 2 ∧ ∀ j < i, x ^ 2 / 3 ^ j % 3 ≤ 1 := by
  classical
  have hbad : ∃ i < L, x ^ 2 / 3 ^ i % 3 > 1 := by
    by_contra! hn
    have hlt : y ^ 2 < 3 ^ L := by omega
    obtain ⟨h1, h2⟩ := dense_sharp hlt (transport he hn)
    rcases hf with hf | hf <;> omega
  let i := Nat.find hbad
  have hi : i < L ∧ x ^ 2 / 3 ^ i % 3 > 1 := Nat.find_spec hbad
  have h3 : 3 ∣ 3 ^ L := dvd_pow_self _ (by have := hi.1; omega)
  have sq (z : ℕ) : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
    have := Nat.mod_lt z (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases z % 3 <;> decide
  have h0 := sq x
  have h1 := sq y
  have h9 : 9 ∣ x ^ 2 := pow_dvd_pow_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (by omega : x ^ 2 % 3 = 0))) 2
  have hdig : x ^ 2 / 3 ^ i % 3 = 2 := by omega
  have hlo : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> norm_num at hdig <;> omega
  have hhi : i + 1 < L := by
    by_contra! hn
    rw [show L = i + 1 by omega, pow_succ (3 : ℕ) i] at hx
    have hdiv := Nat.mod_add_div (x ^ 2) (3 ^ i)
    have htwo : 2 ≤ x ^ 2 / 3 ^ i := hdig.symm.le.trans (Nat.mod_le _ _)
    have hmul := Nat.mul_le_mul_left (3 ^ i) htwo
    omega
  refine ⟨i, hlo, hhi, hdig, ?_⟩
  intro j hj
  have hn := Nat.find_min hbad (show j < Nat.find hbad from hj)
  omega

end SharpFour
