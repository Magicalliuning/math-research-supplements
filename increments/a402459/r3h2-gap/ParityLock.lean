import Base

/-!
# Parity-lock theorems for zero-free ternary numbers

If every ternary digit of `m` below position `n` lies in `{1, 2}`:
- Mod 4 (`zero_gap_parity_lock`): any representation `4 * m = A + 3^(p+r) * B`
  with `A < 3^p`, `p + r ≤ n`, `2 ≤ r` forces `A % 4 = 2` and all digits
  `p, ..., p + r - 1` of `m` equal to `1`.
- Mod 16 (`one_run_parity_lock`): any representation `16 * m = A + 3^(p+r) * B`
  with `A < 3^p`, `p + r ≤ n`, `4 ≤ r` forces `A % 16 ∈ {2, 6, 8}` (never a
  quadratic residue mod 16).
-/

namespace R3H2Gap

private theorem block_extract {n p r m : ℕ} (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (hpr : p + r ≤ n) :
    ∀ i < r, 1 ≤ (m % 3 ^ (p + r) / 3 ^ p) / 3 ^ i % 3 := by
  intro i hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have heq : m % 3 ^ (p + r) / 3 ^ (p + i) % 3 = m / 3 ^ (p + i) % 3 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show p + i + 1 ≤ p + r by omega)
    rw [hj, show p + i + 1 + j = (p + i) + (1 + j) by omega, pow_add,
      Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
  rw [heq]
  exact h (p + i) (by omega)

/-- Mod-4 zero-gap parity lock: a gap of length `r ≥ 2` in `4 * m` forces `A ≡ 2 (mod 4)`
and pins every digit of `m` across `[p, p + r)` to `1`. -/
theorem zero_gap_parity_lock {n p r m A B : ℕ}
    (hm : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (heq : 4 * m = A + 3 ^ (p + r) * B)
    (hA : A < 3 ^ p) (hpr : p + r ≤ n) (hr : 2 ≤ r) :
    A % 4 = 2 ∧ ∀ i, p ≤ i → i < p + r → m / 3 ^ i % 3 = 1 := by
  let U := m % 3 ^ (p + r)
  let U0 := U % 3 ^ p
  let U1 := U / 3 ^ p
  have hU_dec : U = U0 + 3 ^ p * U1 := (Nat.mod_add_div U (3 ^ p)).symm
  have hU0_lt : U0 < 3 ^ p := Nat.mod_lt U (by positivity)
  have hU1_lt : U1 < 3 ^ r := by
    have hU_lt : U < 3 ^ (p + r) := Nat.mod_lt m (by positivity)
    rw [pow_add] at hU_lt
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ p)).mpr (by rwa [mul_comm])
  have hU1_dig : ∀ i < r, 1 ≤ U1 / 3 ^ i % 3 := block_extract hm hpr
  have hU1_lo : 3 ^ r ≤ 2 * U1 + 1 := by
    have h1 := lower_of_no_zero hU1_dig
    have h2 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have h4U_mod : (4 * U) % 3 ^ (p + r) = A := by
    have hA' : A < 3 ^ (p + r) := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega))
    calc (4 * U) % 3 ^ (p + r) = (4 * m) % 3 ^ (p + r) := by
          simp [U, Nat.mul_mod]
      _ = A := by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA']
  let k := (4 * U) / 3 ^ (p + r)
  have hk_eq : 4 * U = A + k * 3 ^ (p + r) := by
    have := Nat.mod_add_div (4 * U) (3 ^ (p + r))
    rw [h4U_mod, mul_comm] at this
    exact this.symm
  have hk_lt : k < 4 := by
    have hU_lt : U < 3 ^ (p + r) := Nat.mod_lt m (by positivity)
    have : k * 3 ^ (p + r) < 4 * 3 ^ (p + r) := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have h4U0_mod : (4 * U0) % 3 ^ p = A := by
    have hp : 3 ^ p ∣ 3 ^ (p + r) := Nat.pow_dvd_pow 3 (by omega)
    calc (4 * U0) % 3 ^ p = (4 * U) % 3 ^ p := by
          rw [hU_dec, show 4 * (U0 + 3 ^ p * U1) = 4 * U0 + 3 ^ p * (4 * U1) by ring,
            Nat.add_mul_mod_self_left]
      _ = (4 * m) % 3 ^ p := by
          have := Nat.mod_mod_of_dvd U hp
          rw [Nat.mul_mod, Nat.mul_mod 4 m, Nat.mod_mod_of_dvd m hp]
      _ = A := by
          obtain ⟨t, ht⟩ := hp
          rw [heq, ht, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  let c := (4 * U0) / 3 ^ p
  have hc_eq : 4 * U0 = A + c * 3 ^ p := by
    have := Nat.mod_add_div (4 * U0) (3 ^ p)
    rw [h4U0_mod, mul_comm] at this
    exact this.symm
  have hc_lt : c < 4 := by
    have : c * 3 ^ p < 4 * 3 ^ p := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hrel : 4 * U1 + c = k * 3 ^ r := by
    have hp_pos : 0 < 3 ^ p := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc 3 ^ p * (4 * U1 + c) = (A + c * 3 ^ p) + 4 * (3 ^ p * U1) - A := by
          rw [add_assoc, Nat.add_sub_cancel_left]; ring
      _ = 4 * U0 + 4 * (3 ^ p * U1) - A := by rw [← hc_eq]
      _ = 4 * U - A := by rw [hU_dec]; ring_nf
      _ = k * 3 ^ (p + r) := by omega
      _ = 3 ^ p * (k * 3 ^ r) := by rw [pow_add]; ring
  have h9 : 9 ≤ 3 ^ r := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_ge : 2 ≤ k := by
    by_contra hk1
    have : k * 3 ^ r ≤ 1 * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
    linarith only [hU1_lo, hrel, h9, this]
  have hk_eq2 : k = 2 := by
    by_contra hne
    have hk3 : k = 3 := by omega
    rw [hk3] at hrel
    let s := r - 2
    have hpow_r : 3 ^ r = 9 * 3 ^ s := by
      have : r = s + 2 := by omega
      rw [this, pow_add]; ring
    have hs_pos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    let q := U1 / 3 ^ s
    have hq_lo : 6 ≤ q := by
      by_contra hlt
      have : U1 < 6 * 3 ^ s :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mp (by omega)
      linarith only [hrel, hpow_r, hs_pos, hc_lt, this]
    have hq_hi : q < 7 := by
      have : U1 < 7 * 3 ^ s := by linarith only [hrel, hpow_r, hs_pos]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mpr this
    have hq6 : q = 6 := by omega
    have hdig := hU1_dig s (by omega)
    change 1 ≤ q % 3 at hdig
    rw [hq6] at hdig
    omega
  rw [hk_eq2] at hrel
  have hp3_2 : 3 ^ r % 2 = 1 := pow3_mod2 r
  have hc2 : c = 2 := by
    have h4 : 2 * 3 ^ r = 4 * (3 ^ r / 2) + 2 := by omega
    have h5 : 4 * U1 + c = 4 * (3 ^ r / 2) + 2 := hrel.trans h4
    have aux : ∀ x y z : ℕ, 4 * x + y = 4 * z + 2 → y < 4 → y = 2 := by omega
    exact aux U1 c (3 ^ r / 2) h5 hc_lt
  have hU1_val : 2 * U1 = 3 ^ r - 1 := by
    have h1 : 2 * U1 + 1 = 3 ^ r := by linarith only [hrel, hc2]
    omega
  have hU1_ones : ∀ i < r, U1 / 3 ^ i % 3 = 1 := by
    have all_ones : ∀ len x : ℕ, 2 * x = 3 ^ len - 1 → ∀ i < len, x / 3 ^ i % 3 = 1 := by
      intro len
      induction len with
      | zero => intro _ _ i hi; omega
      | succ len ih =>
        intro x hx i hi
        have hp : 1 ≤ 3 ^ len := Nat.one_le_pow len 3 (by decide)
        rw [pow_succ'] at hx
        cases i with
        | zero => simp only [pow_zero, Nat.div_one]; omega
        | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          exact ih (x / 3) (by omega) i (by omega)
    exact all_ones r U1 hU1_val
  constructor
  · have h2p : (2 * 3 ^ p) % 4 = 2 := by
      rcases pow3_mod4 p with h | h <;> simp [Nat.mul_mod, h]
    have hA4 : (A + 2 * 3 ^ p) % 4 = 0 := by
      rw [hc2] at hc_eq; rw [← hc_eq]; omega
    rw [Nat.add_mod, h2p] at hA4
    omega
  · intro i hpi hipr
    have hj : i - p < r := by omega
    have h1 := hU1_ones (i - p) hj
    have heq_d : U1 / 3 ^ (i - p) % 3 = m / 3 ^ i % 3 := by
      change (m % 3 ^ (p + r) / 3 ^ p) / 3 ^ (i - p) % 3 = _
      rw [Nat.div_div_eq_div_mul, ← pow_add, show p + (i - p) = i by omega]
      obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ p + r by omega)
      rw [hj', show i + 1 + j = i + (1 + j) by omega, pow_add,
        Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
    rwa [← heq_d]

/-- Mod-16 parity lock: a zero gap of length `r ≥ 4` in `16 * m` forces `A % 16 ∈ {2, 6, 8}`. -/
theorem one_run_parity_lock {n p r m A B : ℕ}
    (hm : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (heq : 16 * m = A + 3 ^ (p + r) * B)
    (hA : A < 3 ^ p) (hpr : p + r ≤ n) (hr : 4 ≤ r) :
    A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 8 := by
  let U := m % 3 ^ (p + r)
  let U0 := U % 3 ^ p
  let U1 := U / 3 ^ p
  have hU_dec : U = U0 + 3 ^ p * U1 := (Nat.mod_add_div U (3 ^ p)).symm
  have hU0_lt : U0 < 3 ^ p := Nat.mod_lt U (by positivity)
  have hU1_dig : ∀ i < r, 1 ≤ U1 / 3 ^ i % 3 := block_extract hm hpr
  have hU1_lo : 3 ^ r ≤ 2 * U1 + 1 := by
    have h1 := lower_of_no_zero hU1_dig
    have h2 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have h16U_mod : (16 * U) % 3 ^ (p + r) = A := by
    have hA' : A < 3 ^ (p + r) := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega))
    calc (16 * U) % 3 ^ (p + r) = (16 * m) % 3 ^ (p + r) := by simp [U, Nat.mul_mod]
      _ = A := by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA']
  let k := (16 * U) / 3 ^ (p + r)
  have hk_eq : 16 * U = A + k * 3 ^ (p + r) := by
    have := Nat.mod_add_div (16 * U) (3 ^ (p + r))
    rw [h16U_mod, mul_comm] at this
    exact this.symm
  have hk_lt : k < 16 := by
    have hU_lt : U < 3 ^ (p + r) := Nat.mod_lt m (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (show k * 3 ^ (p + r) < 16 * 3 ^ (p + r) by omega)
  have h16U0_mod : (16 * U0) % 3 ^ p = A := by
    have hp : 3 ^ p ∣ 3 ^ (p + r) := Nat.pow_dvd_pow 3 (by omega)
    calc (16 * U0) % 3 ^ p = (16 * U) % 3 ^ p := by
          rw [hU_dec, show 16 * (U0 + 3 ^ p * U1) = 16 * U0 + 3 ^ p * (16 * U1) by ring,
            Nat.add_mul_mod_self_left]
      _ = (16 * m) % 3 ^ p := by
          rw [Nat.mul_mod, Nat.mul_mod 16 m, Nat.mod_mod_of_dvd m hp]
      _ = A := by
          obtain ⟨t, ht⟩ := hp
          rw [heq, ht, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  let c := (16 * U0) / 3 ^ p
  have hc_eq : 16 * U0 = A + c * 3 ^ p := by
    have := Nat.mod_add_div (16 * U0) (3 ^ p)
    rw [h16U0_mod, mul_comm] at this
    exact this.symm
  have hc_lt : c < 16 :=
    Nat.lt_of_mul_lt_mul_right (show c * 3 ^ p < 16 * 3 ^ p by omega)
  have hrel : 16 * U1 + c = k * 3 ^ r := by
    have hp_pos : 0 < 3 ^ p := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc 3 ^ p * (16 * U1 + c) = (A + c * 3 ^ p) + 16 * (3 ^ p * U1) - A := by
          rw [add_assoc, Nat.add_sub_cancel_left]; ring
      _ = 16 * U0 + 16 * (3 ^ p * U1) - A := by rw [← hc_eq]
      _ = 16 * U - A := by rw [hU_dec]; ring_nf
      _ = k * 3 ^ (p + r) := by omega
      _ = 3 ^ p * (k * 3 ^ r) := by rw [pow_add]; ring
  have h81 : 81 ≤ 3 ^ r := by
    calc 81 = 3 ^ 4 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_ge : 8 ≤ k := by
    by_contra hlt
    have : k * 3 ^ r ≤ 7 * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
    linarith only [hU1_lo, hrel, h81, this]
  have hk_good : k = 8 ∨ k = 10 ∨ k = 14 := by
    by_cases hr4 : r = 4
    · rw [hr4] at hrel hU1_dig
      have hdiv16 : ∀ x y m : ℕ, 16 * x + y = m → y < 16 → x = m / 16 := by omega
      have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk
      · exact Or.inl hk
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 45 := hdiv16 U1 c (9 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
      · exact Or.inr (Or.inl hk)
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 55 := hdiv16 U1 c (11 * 81) hrel hc_lt
        have := hU1_dig 1 (by omega); rw [hU] at this; omega
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 60 := hdiv16 U1 c (12 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 65 := hdiv16 U1 c (13 * 81) hrel hc_lt
        have := hU1_dig 1 (by omega); rw [hU] at this; omega
      · exact Or.inr (Or.inr hk)
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 75 := hdiv16 U1 c (15 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
    · have hr5 : 5 ≤ r := by omega
      let s := r - 4
      have hpow_r : 3 ^ r = 81 * 3 ^ s := by
        have : r = s + 4 := by omega
        rw [this, pow_add]; ring
      have hs3 : 3 ≤ 3 ^ s := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
      let q := U1 / 3 ^ s
      have hq_exact : q = (81 * k) / 16 := by
        rw [hpow_r] at hrel
        have hlo : 16 * ((81 * k) / 16) * 3 ^ s ≤ 16 * U1 := by
          have hdm : 16 * ((81 * k) / 16) + k = 81 * k := by omega
          have hstep : 16 * ((81 * k) / 16) * 3 ^ s + k * 3 ^ s = k * (81 * 3 ^ s) := by
            calc 16 * ((81 * k) / 16) * 3 ^ s + k * 3 ^ s
                = (16 * ((81 * k) / 16) + k) * 3 ^ s := by ring
              _ = 81 * k * 3 ^ s := by rw [hdm]
              _ = k * (81 * 3 ^ s) := by ring
          have hkc : c < k * 3 ^ s := by nlinarith only [hk_ge, hs3, hc_lt]
          omega
        have hhi : 16 * U1 < 16 * ((81 * k) / 16 + 1) * 3 ^ s := by
          have hlt : 81 * k < 16 * ((81 * k) / 16 + 1) := by omega
          have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 3 ^ s by positivity)
          linarith only [hrel, this]
        have h1 : (81 * k) / 16 ≤ q :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ s)).mpr (by linarith only [hlo])
        have h2 : q < (81 * k) / 16 + 1 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mpr (by linarith only [hhi])
        omega
      have hdig : ∀ j < 4, 1 ≤ q / 3 ^ j % 3 := by
        intro j hj
        have h1 := hU1_dig (s + j) (by omega)
        rwa [pow_add, ← Nat.div_div_eq_div_mul] at h1
      have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk
      · exact Or.inl hk
      · rw [hk] at hq_exact; have hq : q = 45 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
      · exact Or.inr (Or.inl hk)
      · rw [hk] at hq_exact; have hq : q = 55 := by omega
        have := hdig 1 (by omega); rw [hq] at this; omega
      · rw [hk] at hq_exact; have hq : q = 60 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
      · rw [hk] at hq_exact; have hq : q = 65 := by omega
        have := hdig 1 (by omega); rw [hq] at this; omega
      · exact Or.inr (Or.inr hk)
      · rw [hk] at hq_exact; have hq : q = 75 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
  have hc_good : c = 8 ∨ c = 10 ∨ c = 14 := by
    have hpr16 := pow3_mod16 r
    have hcm : c = (k * (3 ^ r % 16)) % 16 := by
      have := congrArg (· % 16) hrel
      have h1 := Nat.mod_eq_of_lt hc_lt
      simpa [Nat.mul_mod, Nat.add_mod, h1] using this
    rcases hk_good with hk | hk | hk <;>
      rcases hpr16 with hr16 | hr16 | hr16 | hr16 <;>
      rw [hk, hr16] at hcm <;> omega
  have hpp16 := pow3_mod16 p
  have hAm : (A % 16 + c * (3 ^ p % 16)) % 16 = 0 := by
    have := congrArg (· % 16) hc_eq
    simpa [Nat.mul_mod, Nat.add_mod] using this.symm
  rcases hc_good with hc | hc | hc <;>
    rcases hpp16 with hp16 | hp16 | hp16 | hp16 <;>
    rw [hc, hp16] at hAm <;> omega

end R3H2Gap
