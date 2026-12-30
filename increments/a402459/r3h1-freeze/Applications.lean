import Freeze

/-!
# Applications of `freeze_general` and `freeze_mod` to `R3.H1`

1. `c_mod3_ne_two`: `3 ∣ u → c % 3 ≠ 2`.
2. `kill_c_3_pow_v_succ`: `3^v ‖ u ∧ c = 3^(v + 1)` forces `n ≤ 3 * v`
   (in particular `kill_v1_c9`: `v = 1, c = 9` is impossible for all `n ≥ 1`).
3. `kill_c_family_pos`: for all `m ≥ 2`, `3^v ‖ u ∧ c = (3^(2*m) + 2*3^m) * 3^v`
   forces `n ≤ 3 * v + 2 * m` (covering `m = 2, k = 99, u0 = 11` as a special case).
4. `kill_c_family_neg`: for all `m ≥ 2`, `3^v ‖ u ∧ c = (4*3^(2*m) + 8*3^m + 3) * 3^v`
   forces `n ≤ 3 * v + 2 * m + 1`.
5. `high_val_carry_lock`: `3^v ‖ u ∧ 3^(v + j) ∣ c` (`j ≥ 2`) forces `u / 3^v ≡ 2 [MOD 3^j]`,
   and since `u / 3^v` is odd, `u / 3^v ≥ 3^j + 2`.
6. `v3c_eq_v_plus_one_mod`: `3^v ‖ u ∧ c ≡ 3^(v + 1) [MOD 3^(v + s)]` (`2 ≤ s ≤ n - 2v`)
   forces `u / 3^v ≡ 3^s - 1 [MOD 3^s]`.
-/

namespace R3H1Freeze

private theorem pow3_mod2 (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem sq_neg_one_digits (i : ℕ) : (-1 : ℤ).natAbs ^ 2 / 3 ^ i % 3 ≤ 1 := by
  have h1 : (-1 : ℤ).natAbs ^ 2 = 1 := by decide
  rw [h1]
  cases i with
  | zero => decide
  | succ i =>
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 3 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

/-- In `R3.H1`, `3 ∣ u` immediately rules out `c % 3 = 2`. -/
theorem c_mod3_ne_two {n u c b y : ℕ} (hw : Witness n u c b y) : c % 3 ≠ 2 := by
  obtain ⟨_, _, _, hu3, _, _, _, _, _, hd, _⟩ := hw
  have h0 := hd 0
  simp only [pow_zero, Nat.div_one] at h0
  omega

/-- Helper: if `n ≥ 2*v + r`, `k = 3`, `u = 3^v * u0`, `u0` odd, `3 ∤ u0`, and
`3^(n - 2*v) ∣ (u0 + 1)`, then `u0 ≥ 2 * 3^(n - 2*v) - 1`, contradicting `u^2 < (3^(v+1) + 1/2)*3^n`
whenever `n ≥ 3 * v + 1`. -/
theorem kill_c_3_pow_v_succ {n u c b y v u0 : ℕ}
    (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : c = 3 ^ (v + 1)) : n ≤ 3 * v := by
  by_contra hgt
  have h2vn : 2 * v ≤ n := by
    have : v ≥ 1 := by
      by_contra hv0
      have hv : v = 0 := by omega
      have h3u := hw.2.2.2.1
      rw [hu, hv, pow_zero, one_mul] at h3u
      omega
    omega
  have hc' : c = 3 ^ v * 3 := by rw [hc, pow_succ]
  obtain ⟨hd, hb⟩ := witness_extract_scaled hw hu hc' h2vn
  have hdv := freeze_general (s := (-1 : ℤ)) (k := 3) (u0 := u0) (n := n - 2 * v)
    (by decide) (by norm_num) hu0 (fun i _ => sq_neg_one_digits i) hd hb
  have hdvd_nat : 3 ^ (n - 2 * v) ∣ (u0 + 1) := by
    have : ((u0 + 1 : ℕ) : ℤ) = (u0 : ℤ) - (-1 : ℤ) := by push_cast; ring
    rw [← this] at hdv
    exact_mod_cast hdv
  have hodd : u0 % 2 = 1 := by
    have := hw.2.2.1
    rw [hu, Nat.mul_mod, pow3_mod2 v, one_mul] at this
    omega
  have hq_ge : 2 ≤ (u0 + 1) / 3 ^ (n - 2 * v) := by
    obtain ⟨q, hq⟩ := hdvd_nat
    have hq_pos : 0 < q := by
      by_contra hq0
      rw [show q = 0 by omega, mul_zero] at hq; omega
    have hq_even : q % 2 = 0 := by
      have hp2 : 3 ^ (n - 2 * v) % 2 = 1 := by
        have aux : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by
          induction m with
          | zero => decide
          | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        exact aux _
      have := congrArg (· % 2) hq
      rw [Nat.mul_mod, hp2, one_mul] at this
      omega
    have : q ≥ 2 := by omega
    rw [hq, Nat.mul_div_cancel_left _ (by positivity : 0 < 3 ^ (n - 2 * v))]
    exact this
  have hu0_ge : 2 * 3 ^ (n - 2 * v) ≤ u0 + 1 := by
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ (n - 2 * v))).mp hq_ge
    omega
  have hv1 : 1 ≤ v := by
    by_contra hv0
    have hv : v = 0 := by omega
    have h3u := hw.2.2.2.1
    rw [hu, hv, pow_zero, one_mul] at h3u
    omega
  have h4u : 4 * u < 3 ^ n := hw.2.1
  have hlo : 4 * 3 ^ (n - v) - 4 * 3 ^ v ≤ 4 * u := by
    have hp : 3 ^ v * 3 ^ (n - 2 * v) = 3 ^ (n - v) := by
      rw [← pow_add, show v + (n - 2 * v) = n - v by omega]
    have : 2 * 3 ^ (n - v) ≤ u + 3 ^ v := by
      calc 2 * 3 ^ (n - v) = 3 ^ v * (2 * 3 ^ (n - 2 * v)) := by rw [← hp]; ring
        _ ≤ 3 ^ v * (u0 + 1) := Nat.mul_le_mul_left _ hu0_ge
        _ = u + 3 ^ v := by rw [hu]; ring
    omega
  -- Compare `2 * 3^(n - v) - 2 * 3^v` with `u` via `u^2 = b + 3^n * c < (3^(v+1) + 1/2) * 3^n`!
  have hup_sq : 2 * u ^ 2 < (2 * 3 ^ (v + 1) + 1) * 3 ^ n := by
    have hb2 := hw.2.2.2.2.2.1
    have hu2 := hw.2.2.2.2.2.2.2.1
    rw [hc] at hu2
    nlinarith only [hb2, hu2]
  -- Actually `n - 2*v >= v + 1`, so `4 * 3^(n - v) >= 4 * 3^(2v + 1)` vs `u^2`:
  have hM_ge : 3 ^ (v + 1) ≤ 3 ^ (n - 2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu_ge_big : 3 ^ (n - v) ≤ u := by
    have h2 : 3 ^ (n - 2 * v) ≤ u0 := by
      have : 1 ≤ 3 ^ (n - 2 * v) := Nat.one_le_pow _ 3 (by decide)
      omega
    calc 3 ^ (n - v) = 3 ^ v * 3 ^ (n - 2 * v) := by
            rw [← pow_add, show v + (n - 2 * v) = n - v by omega]
      _ ≤ 3 ^ v * u0 := Nat.mul_le_mul_left _ h2
      _ = u := hu.symm
  have hsq_lo : 2 * (3 ^ (n - v)) ^ 2 ≤ 2 * u ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu_ge_big 2)
  -- `2 * 3^(2n - 2v) = 2 * 3^(n - 2v) * 3^n >= 2 * 3^(v + 1) * 3^n`, and with factor `2`:
  -- `u >= 2*3^(n-v) - 3^v` gives `2*u^2 >= 2*(3/2)^2 * 3^(2n-2v) = (9/2) * 3^(n-2v) * 3^n` > `(2*3^(v+1)+1)*3^n`!
  have h3_2u : 3 * 3 ^ (n - v) ≤ 2 * u := by
    have h9 : 3 ≤ 3 ^ (n - 2 * v) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (n - 2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
    have h_u0 : 3 * 3 ^ (n - 2 * v) ≤ 2 * u0 := by omega
    calc 3 * 3 ^ (n - v) = 3 ^ v * (3 * 3 ^ (n - 2 * v)) := by
            have hp : 3 ^ v * 3 ^ (n - 2 * v) = 3 ^ (n - v) := by
              rw [← pow_add, show v + (n - 2 * v) = n - v by omega]
            rw [← hp]; ring
      _ ≤ 3 ^ v * (2 * u0) := Nat.mul_le_mul_left _ h_u0
      _ = 2 * u := by rw [hu]; ring
  have hsq_lo' : 9 * (3 ^ (n - v)) ^ 2 ≤ 4 * u ^ 2 := by
    calc 9 * (3 ^ (n - v)) ^ 2 = (3 * 3 ^ (n - v)) ^ 2 := by ring
      _ ≤ (2 * u) ^ 2 := Nat.pow_le_pow_left h3_2u 2
      _ = 4 * u ^ 2 := by ring
  have hpow_split : (3 ^ (n - v)) ^ 2 = 3 ^ (n - 2 * v) * 3 ^ n := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow_split] at hsq_lo'
  have hpos_n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hpos_v : 3 ≤ 3 ^ (v + 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith only [hup_sq, hsq_lo', hM_ge, hpos_n, hpos_v]

/-- Immediate corollary: `v = 1, c = 9` (`3 ‖ u`, `c = 9`) is impossible in `R3.H1` for ALL `n`. -/
theorem kill_v1_c9 {n u b y u0 : ℕ}
    (hw : Witness n u 9 b y) (hu : u = 3 * u0) (hu0 : u0 % 3 ≠ 0) : False := by
  have hle := kill_c_3_pow_v_succ (v := 1) hw (by simpa using hu) hu0 (by decide)
  have hpos := hw.1
  have h4u := hw.2.1
  have h1 : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have heq := hw.2.2.2.2.2.2.2.1
  rcases h1 with rfl | rfl | rfl <;> nlinarith only [h4u, heq, hu]

/-- Positive infinite freeze family: for `m ≥ 2`, `s = 3^m + 2`, `k = 3^(2m) + 2*3^m`:
`(3^m + 2)^2 = 3^(2m) + 3^(m+1) + 3^m + 3 + 1` has all base-3 digits in `{0, 1}`. -/
private theorem pos_family_sq_digits {m : ℕ} (hm : 2 ≤ m) :
    ∀ i : ℕ, (3 ^ m + 2) ^ 2 / 3 ^ i % 3 ≤ 1 := by
  have hexp : (3 ^ m + 2) ^ 2 = 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) := by
    rw [show 3 ^ (m + 1) = 3 * 3 ^ m by rw [pow_succ'],
      show 3 ^ (2 * m) = (3 ^ m) ^ 2 by rw [← pow_mul]; ring_nf]
    ring
  intro i
  rw [hexp]
  have aux : ∀ j : ℕ, (1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m)) / 3 ^ j % 3 ≤ 1 := by
    intro j
    have hsplit : ∀ a b : ℕ, a < 3 ^ j → (a + 3 ^ j * b) / 3 ^ j % 3 = b % 3 := by
      intro a b ha
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ j), Nat.div_eq_of_lt ha, zero_add]
    have hp : ∀ t, 1 ≤ 3 ^ t := fun t => Nat.one_le_pow t 3 (by decide)
    by_cases h0 : j = 0
    · subst h0
      simp only [pow_zero, Nat.div_one]
      have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
      have : 3 ∣ 3 ^ (2 * m) := dvd_pow_self 3 (by omega)
      omega
    · by_cases h1 : j = 1
      · subst h1
        have : 3 ^ m = 3 * 3 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
        have : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have : 3 ^ (2 * m) = 3 * 3 ^ (2 * m - 1) := by
          rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
        have h3m : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
        have h3m1 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
        have h3m2 : 3 ∣ 3 ^ (2 * m - 1) := dvd_pow_self 3 (by omega)
        have heq : 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
            1 + 3 ^ 1 * (1 + 3 ^ (m - 1) + 3 ^ m + 3 ^ (2 * m - 1)) := by omega
        rw [heq, hsplit _ _ (by decide)]; omega
      · by_cases hlt_m : j < m
        · have hlo : 1 + 3 ^ 1 < 3 ^ j := by
            have : 9 ≤ 3 ^ j := by
              calc 9 = 3 ^ 2 := by decide
                _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hhi : 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
              3 ^ j * (3 ^ (m - j) + 3 ^ (m + 1 - j) + 3 ^ (2 * m - j)) := by
            simp only [mul_add, ← pow_add, show j + (m - j) = m by omega,
              show j + (m + 1 - j) = m + 1 by omega, show j + (2 * m - j) = 2 * m by omega]
          rw [show 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
              (1 + 3 ^ 1) + 3 ^ j * (3 ^ (m - j) + 3 ^ (m + 1 - j) + 3 ^ (2 * m - j)) by linarith only [hhi],
            hsplit _ _ hlo]
          have : 3 ∣ 3 ^ (m - j) := dvd_pow_self 3 (by omega)
          have : 3 ∣ 3 ^ (m + 1 - j) := dvd_pow_self 3 (by omega)
          have : 3 ∣ 3 ^ (2 * m - j) := dvd_pow_self 3 (by omega)
          omega
        · by_cases heq_m : j = m
          · subst j
            have hlo : 1 + 3 ^ 1 < 3 ^ m := by
              have : 9 ≤ 3 ^ m := by
                calc 9 = 3 ^ 2 := by decide
                  _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
              omega
            have hhi : 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) = 3 ^ m * (1 + 3 + 3 ^ m) := by
              rw [show 3 ^ (m + 1) = 3 * 3 ^ m by rw [pow_succ'],
                show 3 ^ (2 * m) = 3 ^ m * 3 ^ m by rw [← pow_add]; ring_nf]; ring
            rw [show 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
                (1 + 3 ^ 1) + 3 ^ m * (1 + 3 + 3 ^ m) by linarith only [hhi],
              hsplit _ _ hlo]
            have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
            omega
          · by_cases heq_m1 : j = m + 1
            · subst heq_m1
              have hlo : 1 + 3 ^ 1 + 3 ^ m < 3 ^ (m + 1) := by
                have : 9 ≤ 3 ^ m := by
                  calc 9 = 3 ^ 2 := by decide
                    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
                rw [pow_succ']; omega
              have hhi : 3 ^ (m + 1) + 3 ^ (2 * m) = 3 ^ (m + 1) * (1 + 3 ^ (m - 1)) := by
                rw [mul_add, mul_one, ← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
              rw [show 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
                  (1 + 3 ^ 1 + 3 ^ m) + 3 ^ (m + 1) * (1 + 3 ^ (m - 1)) by linarith only [hhi],
                hsplit _ _ hlo]
              have : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
              omega
            · by_cases hlt_2m : j < 2 * m
              · have hlo : 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) < 3 ^ j := by
                  have h1 : 3 ^ (m + 2) ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
                  have h2 : 9 ≤ 3 ^ m := by
                    calc 9 = 3 ^ 2 := by decide
                      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
                  have h3 : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_add]; ring
                  have h4 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
                  omega
                have hhi : 3 ^ (2 * m) = 3 ^ j * 3 ^ (2 * m - j) := by
                  rw [← pow_add, show j + (2 * m - j) = 2 * m by omega]
                rw [show 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
                    (1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1)) + 3 ^ j * 3 ^ (2 * m - j) by linarith only [hhi],
                  hsplit _ _ hlo]
                have : 3 ∣ 3 ^ (2 * m - j) := dvd_pow_self 3 (by omega)
                omega
              · by_cases heq_2m : j = 2 * m
                · subst heq_2m
                  have hlo : 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) < 3 ^ (2 * m) := by
                    have h2 : 9 ≤ 3 ^ m := by
                      calc 9 = 3 ^ 2 := by decide
                        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
                    have h3 : 3 ^ (m + 2) ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
                    have h4 : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_add]; ring
                    have h5 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
                    omega
                  rw [show 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) =
                      (1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1)) + 3 ^ (2 * m) * 1 by ring,
                    hsplit _ _ hlo]
                · have hlo : 1 + 3 ^ 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) < 3 ^ j := by
                    have h2 : 9 ≤ 3 ^ m := by
                      calc 9 = 3 ^ 2 := by decide
                        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
                    have h3 : 3 ^ (2 * m + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
                    have h4 : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := pow_succ' 3 (2 * m)
                    have h5 : 3 ^ (m + 2) ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
                    have h6 : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_add]; ring
                    have h7 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
                    omega
                  rw [Nat.div_eq_of_lt hlo]; decide
  exact aux i

/-- Positive infinite freeze family theorem in `R3.H1`:
for all `m ≥ 2`, `u = 3^v * u0` (`3 ∤ u0`), and `c = 3^v * (3^(2m) + 2*3^m)`
forces `n ≤ 3 * v + 2 * m`. In particular `m = 2` (`k = 99, u0 = 11`) forces `n ≤ 3*v + 4`. -/
theorem kill_c_family_pos {n u c b y v m u0 : ℕ}
    (hm : 2 ≤ m) (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : c = 3 ^ v * (3 ^ (2 * m) + 2 * 3 ^ m)) :
    n ≤ 3 * v + 2 * m := by
  by_contra hgt
  have h2vn : 2 * v ≤ n := by omega
  obtain ⟨hd, hb⟩ := witness_extract_scaled hw hu hc h2vn
  let s : ℕ := 3 ^ m + 2
  have hs3 : (s : ℤ) % 3 = 2 := by
    obtain ⟨q, hq⟩ := dvd_pow_self 3 (show m ≠ 0 by omega)
    have hqz : (3 : ℤ) ^ m = 3 * (q : ℤ) := by exact_mod_cast hq
    dsimp [s]; push_cast; rw [hqz]; omega
  have hk_eq : ((3 ^ (2 * m) + 2 * 3 ^ m : ℕ) : ℤ) = (s : ℤ) ^ 2 - 2 * (s : ℤ) := by
    dsimp [s]; push_cast
    rw [show (3 : ℤ) ^ (2 * m) = ((3 : ℤ) ^ m) ^ 2 by rw [← pow_mul]; ring_nf]
    ring
  have hdv := freeze_general (s := (s : ℤ)) (k := 3 ^ (2 * m) + 2 * 3 ^ m)
    (u0 := u0) (n := n - 2 * v) hs3 hk_eq hu0
    (fun i _ => by
      have hna : ((s : ℤ)).natAbs = 3 ^ m + 2 := rfl
      rw [hna]; exact pos_family_sq_digits hm i) hd hb
  have hM_eq : 3 ^ (n - 2 * v) ∣ (u0 - s) ∨ u0 < s := by
    by_cases hle : s ≤ u0
    · left
      have : ((u0 - s : ℕ) : ℤ) = (u0 : ℤ) - (s : ℤ) := Nat.cast_sub hle
      rw [← this] at hdv; exact_mod_cast hdv
    · right; omega
  have hup_sq : 2 * u ^ 2 < (2 * c + 1) * 3 ^ n := by
    have hb2 := hw.2.2.2.2.2.1; have hu2 := hw.2.2.2.2.2.2.2.1; nlinarith only [hb2, hu2]
  have hs_sq_lt : s ^ 2 < 3 ^ (2 * m + 1) := by
    have h9 : 9 ≤ 3 ^ m := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
    dsimp [s]
    have hp : 3 ^ (2 * m + 1) = 3 * (3 ^ m) ^ 2 := by rw [pow_succ', mul_comm 2 m, pow_mul]
    rw [hp]
    nlinarith only [h9]
  have hs_le_M : s ^ 2 < 3 ^ (n - 2 * v) :=
    lt_of_lt_of_le hs_sq_lt (Nat.pow_le_pow_right (by decide) (by omega))
  rcases hM_eq with hdvd | hlt
  · by_cases heq_s : u0 = s
    · -- `u0 = s` gives `u^2 = 3^(2v) * s^2 < 3^n`, contradicting `c ≥ 1`!
      have hsq_lt : u ^ 2 < 3 ^ n := by
        rw [hu, heq_s, mul_pow, ← pow_mul, mul_comm v 2]
        have hp : 3 ^ n = 3 ^ (2 * v) * 3 ^ (n - 2 * v) := by
          rw [← pow_add, show 2 * v + (n - 2 * v) = n by omega]
        rw [hp]
        exact Nat.mul_lt_mul_of_pos_left hs_le_M (by positivity)
      have hc_ge : 1 ≤ c := by
        have hpos : 0 < c := by rw [hc]; positivity
        omega
      have := hw.2.2.2.2.2.2.2.1
      nlinarith only [hsq_lt, this, hc_ge]
    · have hgt_s : s < u0 := by
        by_contra hle; push Not at hle
        have hlt' : u0 < s := lt_of_le_of_ne hle heq_s
        have hdv_n : 3 ^ (n - 2 * v) ∣ (s - u0) := by
          have : ((s - u0 : ℕ) : ℤ) = -((u0 : ℤ) - (s : ℤ)) := by
            have := Nat.cast_sub (R := ℤ) hlt'.le; push_cast at this ⊢; linarith only [this]
          have hdv' : (3 : ℤ) ^ (n - 2 * v) ∣ ((s - u0 : ℕ) : ℤ) := by
            rw [this]; exact dvd_neg.mpr hdv
          exact_mod_cast hdv'
        have := Nat.le_of_dvd (by omega : 0 < s - u0) hdv_n
        have : s < s ^ 2 := by dsimp [s]; nlinarith only [Nat.one_le_pow m 3 (by decide)]
        omega
      have hu0_ge : 3 ^ (n - 2 * v) ≤ u0 := by
        have := Nat.le_of_dvd (by omega : 0 < u0 - s) hdvd
        omega
      have hsq_lo : 3 ^ (n - 2 * v) * 3 ^ n ≤ u ^ 2 := by
        calc 3 ^ (n - 2 * v) * 3 ^ n = (3 ^ (n - v)) ^ 2 := by
                rw [← pow_add, ← pow_mul]; congr 1; omega
          _ = (3 ^ v * 3 ^ (n - 2 * v)) ^ 2 := by
                congr 1; rw [← pow_add, show v + (n - 2 * v) = n - v by omega]
          _ ≤ (3 ^ v * u0) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu0_ge) 2
          _ = u ^ 2 := by rw [hu]
      have hM_big : 3 ^ (v + 2 * m + 1) ≤ 3 ^ (n - 2 * v) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hc_small : 2 * c + 1 < 2 * 3 ^ (v + 2 * m + 1) := by
        have h9 : 9 ≤ 3 ^ m := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
        rw [hc, show 3 ^ (v + 2 * m + 1) = 3 * 3 ^ v * 3 ^ (2 * m) by
            rw [pow_add, pow_succ']; ring,
          show 3 ^ (2 * m) = (3 ^ m) ^ 2 by rw [mul_comm 2 m, pow_mul]]
        have hpv : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by decide)
        have hinner : 2 * ((3 ^ m) ^ 2 + 2 * 3 ^ m) + 1 < 6 * (3 ^ m) ^ 2 := by nlinarith only [h9]
        nlinarith only [hinner, hpv]
      have hpn : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      nlinarith only [hup_sq, hsq_lo, hM_big, hc_small, hpn]
  · have hdv_n : 3 ^ (n - 2 * v) ∣ (s - u0) := by
      have : ((s - u0 : ℕ) : ℤ) = -((u0 : ℤ) - (s : ℤ)) := by
        have := Nat.cast_sub (R := ℤ) hlt.le; push_cast at this ⊢; linarith only [this]
      have hdv' : (3 : ℤ) ^ (n - 2 * v) ∣ ((s - u0 : ℕ) : ℤ) := by
        rw [this]; exact dvd_neg.mpr hdv
      exact_mod_cast hdv'
    have := Nat.le_of_dvd (by omega : 0 < s - u0) hdv_n
    have : s < s ^ 2 := by dsimp [s]; nlinarith only [Nat.one_le_pow m 3 (by decide)]
    omega

/-- Negative infinite freeze family: for `m ≥ 2`, `s = -(2*3^m + 1)`,
`k = 4*3^(2m) + 8*3^m + 3`, any `R3.H1` witness with `u = 3^v * u0` (`3 ∤ u0`)
and `c = 3^v * k` satisfies `u0 + (2*3^m + 1) ≡ 0 [MOD 3^(n - 2v)]`. -/
theorem freeze_family_neg {n u c b y v m u0 : ℕ}
    (hm : 2 ≤ m) (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : c = 3 ^ v * (4 * 3 ^ (2 * m) + 8 * 3 ^ m + 3)) (h2vn : 2 * v ≤ n) :
    3 ^ (n - 2 * v) ∣ (u0 + (2 * 3 ^ m + 1)) := by
  obtain ⟨hd, hb⟩ := witness_extract_scaled hw hu hc h2vn
  let a : ℕ := 2 * 3 ^ m + 1
  let s : ℤ := -(a : ℤ)
  have hs3 : s % 3 = 2 := by
    obtain ⟨q, hq⟩ := dvd_pow_self 3 (show m ≠ 0 by omega)
    have hqz : (3 : ℤ) ^ m = 3 * (q : ℤ) := by exact_mod_cast hq
    dsimp [s, a]; push_cast; rw [hqz]; omega
  have hk_eq : ((4 * 3 ^ (2 * m) + 8 * 3 ^ m + 3 : ℕ) : ℤ) = s ^ 2 - 2 * s := by
    dsimp [s, a]; push_cast
    rw [show (3 : ℤ) ^ (2 * m) = ((3 : ℤ) ^ m) ^ 2 by rw [← pow_mul]; ring_nf]
    ring
  have hsq_digits : ∀ i : ℕ, s.natAbs ^ 2 / 3 ^ i % 3 ≤ 1 := by
    have hs_eq : s.natAbs = a := by simp [s]
    have hexp : a ^ 2 = 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) := by
      dsimp [a]
      rw [show 3 ^ (m + 1) = 3 * 3 ^ m by rw [pow_succ'],
        show 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) by rw [pow_succ'],
        show 3 ^ (2 * m) = (3 ^ m) ^ 2 by rw [← pow_mul]; ring_nf]
      ring
    intro i
    rw [hs_eq, hexp]
    have hsplit : ∀ x z : ℕ, x < 3 ^ i → (x + 3 ^ i * z) / 3 ^ i % 3 = z % 3 := by
      intro x z hx
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i), Nat.div_eq_of_lt hx, zero_add]
    have h9 : 9 ≤ 3 ^ m := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
    by_cases h0 : i = 0
    · subst h0; simp only [pow_zero, Nat.div_one]
      have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
      have : 3 ∣ 3 ^ (2 * m) := dvd_pow_self 3 (by omega)
      have : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self 3 (by omega)
      omega
    · by_cases hlt_m : i < m
      · have hhi : 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
            3 ^ i * (3 ^ (m - i) + 3 ^ (m + 1 - i) + 3 ^ (2 * m - i) + 3 ^ (2 * m + 1 - i)) := by
          simp only [mul_add, ← pow_add, show i + (m - i) = m by omega,
            show i + (m + 1 - i) = m + 1 by omega, show i + (2 * m - i) = 2 * m by omega,
            show i + (2 * m + 1 - i) = 2 * m + 1 by omega]
        have hlo1 : 1 < 3 ^ i := by
          have : 3 ≤ 3 ^ i := by
            calc 3 = 3 ^ 1 := by decide
              _ ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
            1 + 3 ^ i * (3 ^ (m - i) + 3 ^ (m + 1 - i) + 3 ^ (2 * m - i) + 3 ^ (2 * m + 1 - i))
            by linarith only [hhi],
          hsplit _ _ hlo1]
        have : 3 ∣ 3 ^ (m - i) := dvd_pow_self 3 (by omega)
        have : 3 ∣ 3 ^ (m + 1 - i) := dvd_pow_self 3 (by omega)
        have : 3 ∣ 3 ^ (2 * m - i) := dvd_pow_self 3 (by omega)
        have : 3 ∣ 3 ^ (2 * m + 1 - i) := dvd_pow_self 3 (by omega)
        omega
      · by_cases heq_m : i = m
        · subst i
          have hhi : 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
              3 ^ m * (1 + 3 + 3 ^ m + 3 * 3 ^ m) := by
            rw [show 3 ^ (m + 1) = 3 * 3 ^ m by rw [pow_succ'],
              show 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) by rw [pow_succ'],
              show 3 ^ (2 * m) = 3 ^ m * 3 ^ m by rw [← pow_add]; ring_nf]; ring
          rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
              1 + 3 ^ m * (1 + 3 + 3 ^ m + 3 * 3 ^ m) by linarith only [hhi],
            hsplit _ _ (by omega)]
          have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
          omega
        · by_cases heq_m1 : i = m + 1
          · subst heq_m1
            have hhi : 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                3 ^ (m + 1) * (1 + 3 ^ (m - 1) + 3 ^ m) := by
              simp only [mul_add, mul_one, ← pow_add, show m + 1 + (m - 1) = 2 * m by omega,
                show m + 1 + m = 2 * m + 1 by omega]
            rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                (1 + 3 ^ m) + 3 ^ (m + 1) * (1 + 3 ^ (m - 1) + 3 ^ m) by linarith only [hhi],
              hsplit _ _ (by rw [pow_succ']; omega)]
            have : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
            have : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
            omega
          · by_cases hlt_2m : i < 2 * m
            · have hlo : 1 + 3 ^ m + 3 ^ (m + 1) < 3 ^ i := by
                have h1 : 3 ^ (m + 2) ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                rw [pow_add] at h1; rw [pow_succ']; omega
              have hhi : 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                  3 ^ i * (3 ^ (2 * m - i) + 3 ^ (2 * m + 1 - i)) := by
                simp only [mul_add, ← pow_add, show i + (2 * m - i) = 2 * m by omega,
                  show i + (2 * m + 1 - i) = 2 * m + 1 by omega]
              rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                  (1 + 3 ^ m + 3 ^ (m + 1)) + 3 ^ i * (3 ^ (2 * m - i) + 3 ^ (2 * m + 1 - i))
                  by linarith only [hhi],
                hsplit _ _ hlo]
              have : 3 ∣ 3 ^ (2 * m - i) := dvd_pow_self 3 (by omega)
              have : 3 ∣ 3 ^ (2 * m + 1 - i) := dvd_pow_self 3 (by omega)
              omega
            · by_cases heq_2m : i = 2 * m
              · subst heq_2m
                have hlo : 1 + 3 ^ m + 3 ^ (m + 1) < 3 ^ (2 * m) := by
                  have h1 : 3 ^ (m + 2) ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
                  rw [pow_add] at h1; rw [pow_succ']; omega
                have hhi : 3 ^ (2 * m) + 3 ^ (2 * m + 1) = 3 ^ (2 * m) * 4 := by
                  rw [pow_succ']; ring
                rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                    (1 + 3 ^ m + 3 ^ (m + 1)) + 3 ^ (2 * m) * 4 by linarith only [hhi],
                  hsplit _ _ hlo]
              · by_cases heq_2m1 : i = 2 * m + 1
                · subst heq_2m1
                  have hlo : 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) < 3 ^ (2 * m + 1) := by
                    have h1 : 3 ^ (m + 2) ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
                    rw [pow_add] at h1; rw [pow_succ' 3 (2 * m), pow_succ' 3 m]; omega
                  rw [show 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) =
                      (1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m)) + 3 ^ (2 * m + 1) * 1 by ring,
                    hsplit _ _ hlo]
                · have hlo : 1 + 3 ^ m + 3 ^ (m + 1) + 3 ^ (2 * m) + 3 ^ (2 * m + 1) < 3 ^ i := by
                    have h1 : 3 ^ (2 * m + 2) ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                    have h2 : 3 ^ (m + 2) ≤ 3 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
                    have h32 : 3 ^ 2 = 9 := by decide
                    rw [pow_add, h32] at h2
                    rw [pow_add 3 (2 * m) 2, h32] at h1
                    rw [pow_succ' 3 (2 * m), pow_succ' 3 m]
                    omega
                  rw [Nat.div_eq_of_lt hlo]; decide
  have hdv := freeze_general (s := s) (k := 4 * 3 ^ (2 * m) + 8 * 3 ^ m + 3)
    (u0 := u0) (n := n - 2 * v) hs3 hk_eq hu0 (fun i _ => hsq_digits i) hd hb
  have : ((u0 + a : ℕ) : ℤ) = (u0 : ℤ) - s := by dsimp [s]; push_cast; ring
  rw [← this] at hdv
  exact_mod_cast hdv

/-- High-valuation carry lock: if `u = 3^v * u0` (`3 ∤ u0`) and `3^(v + j) ∣ c`
with `2 ≤ j ≤ n - 2*v`, then `u0 ≡ 2 [MOD 3^j]` (and hence `u0 ≥ 3^j + 2` since `u0` is odd). -/
theorem high_val_carry_lock {n u c b y v j u0 : ℕ}
    (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : 3 ^ (v + j) ∣ c) (hj2 : 2 ≤ j) (hjn : 2 * v + j ≤ n) :
    3 ^ j ∣ (u0 - 2) ∧ 3 ^ j + 2 ≤ u0 := by
  obtain ⟨q, hq⟩ := hc
  have hc' : c = 3 ^ v * (3 ^ j * q) := by rw [hq, pow_add]; ring
  obtain ⟨hd, hb⟩ := witness_extract_scaled hw hu hc' (by omega)
  have hdv := freeze_mod (s := (2 : ℤ)) (k := 3 ^ j * q) (u0 := u0) (n := j)
    (by decide)
    ⟨(q : ℤ), by push_cast; ring⟩ hu0
    (fun i _ => by
      have : (2 : ℤ).natAbs ^ 2 = 4 := by decide
      rw [this]
      match i with
      | 0 => decide
      | 1 => decide
      | i + 2 =>
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 4 < 3 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        decide)
    hd (fun i hi => hb i (by omega))
  have hu0_ge2 : 2 ≤ u0 := by
    by_contra hlt
    rcases (show u0 = 0 ∨ u0 = 1 by omega) with rfl | rfl
    · omega
    · have h9 : (9 : ℤ) ≤ (3 : ℤ) ^ j := by
        exact_mod_cast (show 3 ^ 2 ≤ 3 ^ j from Nat.pow_le_pow_right (by decide) hj2)
      have h1 : (3 : ℤ) ^ j ∣ (1 : ℤ) := by
        have : ((1 : ℕ) : ℤ) - 2 = -(1 : ℤ) := by decide
        rw [this] at hdv
        exact dvd_neg.mp hdv
      have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
      omega
  have hdvd : 3 ^ j ∣ (u0 - 2) := by
    have : ((u0 - 2 : ℕ) : ℤ) = (u0 : ℤ) - (2 : ℤ) := Nat.cast_sub hu0_ge2
    rw [← this] at hdv; exact_mod_cast hdv
  have hne : u0 ≠ 2 := by
    have := hw.2.2.1
    intro he2; rw [hu, he2, Nat.mul_mod, pow3_mod2 v] at this; omega
  have hpos : 0 < u0 - 2 := by omega
  have hge := Nat.le_of_dvd hpos hdvd
  exact ⟨hdvd, by omega⟩

/-- Congruence lock when `c ≡ 3^(v + 1) [MOD 3^(v + s)]` (`2 ≤ s ≤ n - 2v`):
forces `3^s ∣ (u0 + 1)`. -/
theorem v3c_eq_v_plus_one_mod {n u c b y v s u0 : ℕ}
    (hw : Witness n u c b y) (hu : u = 3 ^ v * u0) (hu0 : u0 % 3 ≠ 0)
    (hc : ∃ q, c = 3 ^ (v + 1) + 3 ^ (v + s) * q)
    (hs2 : 2 ≤ s) (hsn : 2 * v + s ≤ n) :
    3 ^ s ∣ (u0 + 1) := by
  obtain ⟨q, hq⟩ := hc
  have hc' : c = 3 ^ v * (3 + 3 ^ s * q) := by
    rw [hq, pow_succ, pow_add]; ring
  obtain ⟨hd, hb⟩ := witness_extract_scaled hw hu hc' (by omega)
  have hdv := freeze_mod (s := (-1 : ℤ)) (k := 3 + 3 ^ s * q) (u0 := u0) (n := s)
    (by decide) ⟨(q : ℤ), by push_cast; ring⟩ hu0 (fun i _ => sq_neg_one_digits i)
    hd (fun i hi => hb i (by omega))
  have : ((u0 + 1 : ℕ) : ℤ) = (u0 : ℤ) - (-1 : ℤ) := by push_cast; ring
  rw [← this] at hdv
  exact_mod_cast hdv

end R3H1Freeze
