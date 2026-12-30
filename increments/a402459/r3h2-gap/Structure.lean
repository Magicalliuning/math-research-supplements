import ParityLock

/-!
# R3.H2 structural consequences: forbidden runs, automaton identity, and logarithmic weight lower bound

Applies `zero_gap_parity_lock` and `one_run_parity_lock` to any `u, n` satisfying
the `R3.H2` digit conditions (`2 * u - 1 ∈ {0, 1}*` and `3^n - 1 - u^2 ∈ {0, 1}*`).
-/

namespace R3H2Gap

/-- Exact R3.H2 witness predicate matching `OMA.R_oeis_a402459_R3.H2`. -/
def Witness (n u x : ℕ) : Prop :=
  2 ≤ n ∧ 0 < u ∧ 10 * u < 3 ^ n ∧ 3 ∣ x ∧
  u ^ 2 < 3 ^ n ∧ 3 ^ n ≤ 2 * u ^ 2 + 1 ∧
  (∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1) ∧
  (∀ i : ℕ, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) ∧
  2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1

private theorem sq_mod4 (z : ℕ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt z (by decide : 0 < 4)
  interval_cases z % 4 <;> decide

private theorem sq_mod16 (z : ℕ) :
    z ^ 2 % 16 = 0 ∨ z ^ 2 % 16 = 1 ∨ z ^ 2 % 16 = 4 ∨ z ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt z (by decide : 0 < 16)
  interval_cases z % 16 <;> decide

/-- Forbidden `0`-runs in `a = 2 * u - 1`: if `a = a_lo + 3^q * a_hi` with
`a_lo < 3^p`, `q ≤ n`, and `2 * p + 1 ≤ q` (for `p ≥ 1`, or `3 ≤ q` for `p = 0`),
then `u^2` must contain a ternary digit `0` below `n`. -/
theorem binary_zero_run_forbid {n u p q a_lo a_hi : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1)
    (he : 2 * u - 1 = a_lo + 3 ^ q * a_hi)
    (hlo : a_lo < 3 ^ p) (hqn : q ≤ n)
    (hgap : (p = 0 ∧ 3 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 1 ≤ q)) : False := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 :=
    (comp_digits_iff husq).mp (fun i _ => hw i)
  have h2u : 2 * u = (a_lo + 1) + 3 ^ q * a_hi := by omega
  have h4 : 4 * u ^ 2 = (a_lo + 1) ^ 2 +
      3 ^ q * (2 * (a_lo + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
    have : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    rw [← this, h2u]; ring
  rcases hgap with ⟨rfl, hq3⟩ | ⟨hp1, hq⟩
  · have ha0 : a_lo = 0 := by simpa using hlo
    rw [ha0] at h4
    have h4' : 4 * u ^ 2 = 1 + 3 ^ (1 + (q - 1)) * (2 * 1 * a_hi + 3 ^ q * a_hi ^ 2) := by
      rw [show 1 + (q - 1) = q by omega]; simpa using h4
    have hlock := zero_gap_parity_lock hm h4' (by decide : 1 < 3 ^ 1) (by omega) (by omega)
    omega
  · have ha_dig : ∀ i, a_lo / 3 ^ i % 3 ≤ 1 := by
      intro i
      by_cases hip : i < p
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ q by omega)
        have hmod : a_lo = (2 * u - 1) % 3 ^ q := by
          rw [he, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
        rw [hmod, hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
          Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
        exact ha i
      · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
        decide
    have h2alo : 2 * a_lo < 3 ^ p := binary_bound hlo ha_dig
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have ha_cases : a_lo = 0 ∨ a_lo = 1 := by omega
      rcases ha_cases with rfl | rfl
      · have h4' : 4 * u ^ 2 = (0 + 1) ^ 2 +
            3 ^ (1 + (q - 1)) * (2 * (0 + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
          rwa [show 1 + (q - 1) = q by omega]
        have hlock := zero_gap_parity_lock hm h4' (by decide : (0 + 1) ^ 2 < 3 ^ 1) (by omega) (by omega)
        omega
      · have h9dvd : 9 ∣ 3 ^ q := by
          calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ q := Nat.pow_dvd_pow 3 (by omega)
        obtain ⟨t, ht⟩ := h9dvd
        have hmod9 : (4 * u ^ 2) % 9 = 4 := by
          rw [h4, ht, mul_assoc, Nat.add_mul_mod_self_left]; decide
        have hu9 : u ^ 2 % 9 = 1 := by
          have := Nat.mod_lt (u ^ 2) (by decide : 0 < 9)
          rw [Nat.mul_mod] at hmod9
          omega
        have hd1 := hm 1 (by omega)
        have hdiv3 : u ^ 2 / 3 ^ 1 % 3 = u ^ 2 % 9 / 3 := by
          rw [pow_one, show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
        rw [hdiv3, hu9] at hd1
        omega
    · have hp2 : 2 ≤ p := by omega
      have hsq_lt : (a_lo + 1) ^ 2 < 3 ^ (2 * p - 1) := by
        have hp9 : 9 ≤ 3 ^ p := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp2
        have h1 : 2 * (a_lo + 1) ≤ 3 ^ p + 1 := by omega
        have h2 : 4 * (a_lo + 1) ^ 2 ≤ (3 ^ p + 1) ^ 2 := by nlinarith only [h1]
        have h3 : 3 ^ (2 * p) = 3 * 3 ^ (2 * p - 1) := by
          conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega]
          rw [pow_succ']
        have h4' : (3 ^ p) ^ 2 = 3 ^ (2 * p) := by rw [← pow_mul]; ring_nf
        nlinarith only [h2, h3, h4', hp9]
      have h4' : 4 * u ^ 2 = (a_lo + 1) ^ 2 +
          3 ^ ((2 * p - 1) + (q - (2 * p - 1))) * (2 * (a_lo + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
        rwa [show (2 * p - 1) + (q - (2 * p - 1)) = q by omega]
      have hlock := zero_gap_parity_lock hm h4' hsq_lt (by omega) (by omega)
      have hsq4 := sq_mod4 (a_lo + 1)
      omega

/-- Clean version of `binary_one_run_forbid` taking `ha : ∀ i, (2*u-1)/3^i % 3 ≤ 1` directly
(so `2 * a_lo < 3^p` holds automatically). -/
theorem binary_one_run_forbid {n u p q a_lo a_hi : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1)
    (he : 2 * u - 1 = a_lo + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * a_hi)
    (hlo : a_lo < 3 ^ p) (hpq : p ≤ q) (hqn : q ≤ n)
    (hgap : (p = 0 ∧ 5 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 4 ≤ q)) : False := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 :=
    (comp_digits_iff husq).mp (fun i _ => hw i)
  have hp_le_q : 3 ^ p ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hpq
  have hdiff_even : 2 ∣ 3 ^ q - 3 ^ p := by
    have := pow3_mod2 q; have := pow3_mod2 p; omega
  have h2alo : 2 * a_lo < 3 ^ p := by
    refine binary_bound hlo fun i => ?_
    by_cases hip : i < p
    · have hmod : (2 * u - 1) % 3 ^ p = a_lo := by
        have hdvd : 3 ^ p ∣ (3 ^ q - 3 ^ p) / 2 := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpq
          rw [ht, pow_add]
          have hev : 2 ∣ (3 ^ t - 1) := by have := pow3_mod2 t; omega
          obtain ⟨s, hs⟩ := hev
          refine ⟨s, ?_⟩
          have : 3 ^ p * 3 ^ t - 3 ^ p = 3 ^ p * (3 ^ t - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, hs, show 3 ^ p * (2 * s) = 2 * (3 ^ p * s) by ring,
            Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        obtain ⟨s, hs⟩ := hdvd
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 3 hpq
        rw [he, hs, ht, show a_lo + 3 ^ p * s + 3 ^ p * t * a_hi =
            a_lo + 3 ^ p * (s + t * a_hi) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ p by omega)
      rw [← hmod, hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
        Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
      exact ha i
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
      decide
  have h2u_int : (4 * u : ℤ) = (2 * (a_lo : ℤ) + 2 - 3 ^ p) +
      (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) := by
    have hnat : 4 * u + 3 ^ p = 2 * a_lo + 2 + 3 ^ q + 2 * 3 ^ q * a_hi := by
      have hsub : 2 * ((3 ^ q - 3 ^ p) / 2) = 3 ^ q - 3 ^ p := Nat.mul_div_cancel' hdiff_even
      have h2e : 2 * (2 * u - 1) = 2 * a_lo + 2 * ((3 ^ q - 3 ^ p) / 2) + 2 * 3 ^ q * a_hi := by
        calc 2 * (2 * u - 1) = 2 * (a_lo + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * a_hi) := congrArg (2 * ·) he
          _ = 2 * a_lo + 2 * ((3 ^ q - 3 ^ p) / 2) + 2 * 3 ^ q * a_hi := by ring
      omega
    have hz : (4 * u + 3 ^ p : ℤ) = 2 * a_lo + 2 + 3 ^ q + 2 * 3 ^ q * a_hi := by
      exact_mod_cast hnat
    linarith only [hz]
  let d : ℕ := Int.natAbs (2 * (a_lo : ℤ) + 2 - 3 ^ p)
  have hA_eq : ((d ^ 2 : ℕ) : ℤ) = (2 * (a_lo : ℤ) + 2 - 3 ^ p) ^ 2 := by
    dsimp [d]
    exact_mod_cast Int.natAbs_sq (2 * (a_lo : ℤ) + 2 - 3 ^ p)
  have h16_int : (16 * u ^ 2 : ℤ) = (d ^ 2 : ℕ) +
      (3 : ℤ) ^ q * (2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
        (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2) := by
    have h1 : (4 * u : ℤ) ^ 2 = 16 * u ^ 2 := by ring
    rw [← h1, h2u_int]
    linarith only [hA_eq]
  have hAB : ∀ (p' : ℕ), d ^ 2 < 3 ^ p' → p' + 4 ≤ q → False := by
    intro p' hdlt hp'q
    have hlt_n : d ^ 2 < 3 ^ q := lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hle : d ^ 2 ≤ 16 * u ^ 2 := by
      by_contra hgt
      have hdiv : ((3 : ℤ) ^ q) ∣ ((d ^ 2 : ℕ) - (16 * u ^ 2 : ℤ)) :=
        ⟨-(2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
          (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2), by linarith only [h16_int]⟩
      have hdiv_n : 3 ^ q ∣ (d ^ 2 - 16 * u ^ 2) := by
        have hcast : ((d ^ 2 - 16 * u ^ 2 : ℕ) : ℤ) = (d ^ 2 : ℕ) - (16 * u ^ 2 : ℤ) := by
          rw [Nat.cast_sub (by omega : 16 * u ^ 2 ≤ d ^ 2)]; push_cast; rfl
        rw [← hcast] at hdiv
        exact_mod_cast hdiv
      have := Nat.le_of_dvd (by omega : 0 < d ^ 2 - 16 * u ^ 2) hdiv_n
      omega
    have hdiv : ((3 : ℤ) ^ q) ∣ ((16 * u ^ 2 : ℤ) - (d ^ 2 : ℕ)) :=
      ⟨2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
        (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2, by linarith only [h16_int]⟩
    have hdiv_n : 3 ^ q ∣ (16 * u ^ 2 - d ^ 2) := by
      have hcast : ((16 * u ^ 2 - d ^ 2 : ℕ) : ℤ) = (16 * u ^ 2 : ℤ) - (d ^ 2 : ℕ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [← hcast] at hdiv
      exact_mod_cast hdiv
    obtain ⟨B, hB⟩ := hdiv_n
    have hB' : 16 * u ^ 2 = d ^ 2 + 3 ^ (p' + (q - p')) * B := by
      rw [show p' + (q - p') = q by omega]; omega
    have hlock := one_run_parity_lock hm hB' hdlt (by omega) (by omega)
    have hsq := sq_mod16 d
    omega
  rcases hgap with ⟨rfl, hq5⟩ | ⟨hp1, hq⟩
  · have ha0 : a_lo = 0 := by simpa using hlo
    have hd1 : d = 1 := by simp [d, ha0]
    exact hAB 1 (by rw [hd1]; decide) (by omega)
  · have hp3 : 3 ≤ 3 ^ p := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp1
    have hd_lt : d < 3 ^ p := by
      have hp3z : (3 : ℤ) ≤ (3 : ℤ) ^ p := by exact_mod_cast hp3
      have hlo_z : -(3 : ℤ) ^ p < 2 * (a_lo : ℤ) + 2 - 3 ^ p := by omega
      have hhi_z : 2 * (a_lo : ℤ) + 2 - 3 ^ p < (3 : ℤ) ^ p := by
        have h2z : 2 * (a_lo : ℤ) < 3 ^ p := by exact_mod_cast h2alo
        omega
      have hz : ((d : ℕ) : ℤ) < (3 : ℤ) ^ p := by
        dsimp [d]
        omega
      exact_mod_cast hz
    have hsq_lt : d ^ 2 < 3 ^ (2 * p) := by
      rw [mul_comm 2 p, pow_mul]
      exact Nat.pow_lt_pow_left hd_lt (by decide : 2 ≠ 0)
    exact hAB (2 * p) hsq_lt (by omega)

/-- Elementary logarithmic lower bound on the weight of `a = 2 * u - 1`. -/
theorem wt_a_log_lower_bound {n u : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    n + 2 ≤ 2 ^ (wt n (2 * u - 1) + 2) := by
  let a := 2 * u - 1
  suffices aux : ∀ q ≤ n, q + 2 ≤ 2 ^ (wt q a + 2) from aux n le_rfl
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hqn
    by_cases hq2 : q ≤ 2
    · have : 4 ≤ 2 ^ (wt q a + 2) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ wt q a + 2 by omega)
        norm_num at this; exact this
      omega
    · have hq3 : 3 ≤ q := by omega
      let r := a % 3 ^ q
      have hr_ne : r ≠ 0 := by
        intro hz
        exact binary_zero_run_forbid hu husq ha hw
          (p := 0) (q := q) (a_lo := 0) (a_hi := a / 3 ^ q)
          (by have := Nat.mod_add_div a (3 ^ q); change a % 3 ^ q = 0 at hz; omega)
          (by decide) hqn (Or.inl ⟨rfl, hq3⟩)
      have hpos : 0 < wt q a := by
        rw [← wt_mod_eq q a]
        exact wt_pos_of_mod_ne (by rw [Nat.mod_eq_of_lt (Nat.mod_lt a (by positivity))]; exact hr_ne)
      -- Find smallest `p` with `r < 3^p`, so digit `p - 1` of `r` is nonzero!
      have hex : ∃ p, r < 3 ^ p := ⟨q, Nat.mod_lt a (by positivity)⟩
      classical
      let p := Nat.find hex
      have hp_lt : r < 3 ^ p := Nat.find_spec hex
      have hp_pos : 1 ≤ p := by
        by_contra hc
        have : p = 0 := by omega
        rw [this, pow_zero] at hp_lt
        omega
      have hp_le_q : p ≤ q := Nat.find_min' hex (Nat.mod_lt a (by positivity))
      have hprev : 3 ^ (p - 1) ≤ r := by
        have := Nat.find_min hex (show p - 1 < p by omega)
        omega
      have hq_le_2p : q ≤ 2 * p := by
        by_contra hc
        exact binary_zero_run_forbid hu husq ha hw
          (p := p) (q := q) (a_lo := r) (a_hi := a / 3 ^ q)
          (Nat.mod_add_div a (3 ^ q)).symm hp_lt hqn (Or.inr ⟨hp_pos, by omega⟩)
      have htop_dig : r / 3 ^ (p - 1) % 3 ≠ 0 := by
        have h1 : 1 ≤ r / 3 ^ (p - 1) :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ (p - 1))).mpr (by omega)
        have h2 : r / 3 ^ (p - 1) < 3 := by
          apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (p - 1))).mpr
          rw [← pow_succ', show p - 1 + 1 = p by omega]
          exact hp_lt
        omega
      have hwt_step : wt (p - 1) a + 1 ≤ wt q a := by
        have h1 : wt (p - 1) a = wt (p - 1) r := by
          rw [← wt_mod_eq (p - 1) a, ← wt_mod_eq (p - 1) r,
            Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 3 (by omega))]
        have h2 : wt p r = wt (p - 1) r + 1 := by
          have := wt_split (p - 1) 1 r
          rw [show p - 1 + 1 = p by omega] at this
          rw [this, wt, wt, add_zero, if_neg htop_dig]
        have h3 : wt p r ≤ wt q r := wt_mono hp_le_q r
        have h4 : wt q r = wt q a := wt_mod_eq q a
        omega
      have hih := ih (p - 1) (by omega) (by omega)
      calc q + 2 ≤ 2 * p + 2 := by omega
        _ = 2 * ((p - 1) + 2) := by omega
        _ ≤ 2 * 2 ^ (wt (p - 1) a + 2) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (wt (p - 1) a + 1 + 2) := by rw [← pow_succ']
        _ ≤ 2 ^ (wt q a + 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Exact two-state carry automaton identity for `2 * u + c` with all digits in `{0, 1}`
and `c ∈ {0, 1}`: `wt H (2 * u + c) + carry = 2 * wt2 H u + c` with `carry ∈ {0, 1}`. -/
private theorem automaton_aux (H u c : ℕ) (hc : c ≤ 1)
    (h : ∀ i, (2 * u + c) / 3 ^ i % 3 ≤ 1) :
    ∃ cout, cout ≤ 1 ∧ wt H (2 * u + c) + cout = 2 * wt2 H u + c := by
  induction H generalizing u c with
  | zero => exact ⟨c, hc, by simp [wt, wt2]⟩
  | succ H ih =>
    have h0 : (2 * u + c) % 3 ≤ 1 := by simpa using h 0
    have hdiv : (2 * u + c) / 3 = 2 * (u / 3) + (2 * (u % 3) + c) / 3 := by
      have := Nat.mod_add_div u 3
      omega
    have h' : ∀ i, (2 * (u / 3) + (2 * (u % 3) + c) / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i
      rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i + 1)
    have hdu : u % 3 ≤ 2 := by omega
    have hnc_le : (2 * (u % 3) + c) / 3 ≤ 1 := by omega
    obtain ⟨cout, hcout, heq⟩ := ih (u / 3) ((2 * (u % 3) + c) / 3) hnc_le h'
    refine ⟨cout, hcout, ?_⟩
    rw [wt, wt2, hdiv]
    have hm2 : (2 * u + c) % 3 = (2 * (u % 3) + c) % 3 := by omega
    rw [hm2] at h0 ⊢
    rcases (show c = 0 ∨ c = 1 by omega) with hcv | hcv <;>
      rcases (show u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 by omega) with hdv | hdv | hdv <;>
      simp [hcv, hdv] at heq h0 ⊢ <;> omega

/-- Weight comparison between `2 * u - 1` and `wt2 H u`:
`wt H (2 * u - 1) ≤ 2 * wt2 H u + 1` and `2 * wt2 H u ≤ wt H (2 * u - 1) + 2`. -/
theorem wt_a_automaton_bounds {H u : ℕ} (hu : 0 < u) (hH : 1 ≤ H)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1) :
    wt H (2 * u - 1) ≤ 2 * wt2 H u + 1 ∧ 2 * wt2 H u ≤ wt H (2 * u - 1) + 2 := by
  have h0 : (2 * u - 1) % 3 ≤ 1 := by simpa using ha 0
  have hd_ne : u % 3 ≠ 0 := by omega
  have hrem : u % 3 = 1 ∨ u % 3 = 2 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hH
  rw [add_comm 1 m]
  rcases hrem with hd1 | hd2
  · have hdiv : (2 * u - 1) / 3 = 2 * (u / 3) + 0 := by have := Nat.mod_add_div u 3; omega
    have h' : ∀ i, (2 * (u / 3) + 0) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1)
    obtain ⟨cout, hcout, heq⟩ := automaton_aux m (u / 3) 0 (by decide) h'
    have hmod : (2 * u - 1) % 3 = 1 := by omega
    rw [wt, wt2, hdiv, hmod]
    simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hd1, zero_add]
    omega
  · have hdiv : (2 * u - 1) / 3 = 2 * (u / 3) + 1 := by have := Nat.mod_add_div u 3; omega
    have h' : ∀ i, (2 * (u / 3) + 1) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1)
    obtain ⟨cout, hcout, heq⟩ := automaton_aux m (u / 3) 1 (by decide) h'
    have hmod : (2 * u - 1) % 3 = 0 := by omega
    rw [wt, wt2, hdiv, hmod]
    simp only [↓reduceIte, hd2, zero_add]
    omega

/-- Elementary logarithmic lower bound on `wt2 n u` (number of ternary digits `2` in `u`). -/
theorem wt2_u_log_lower_bound {n u : ℕ}
    (hn : 1 ≤ n) (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    n + 2 ≤ 2 ^ (2 * wt2 n u + 3) := by
  have h1 := wt_a_log_lower_bound hu husq ha hw
  have h2 := (wt_a_automaton_bounds hu hn ha).1
  exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Sharp digit-level inequality for zero-free ternary numbers:
if every ternary digit of `m` below `n` lies in `{1, 2}`, then
`wt2 n m ≤ wt n (4 * m)` (and in particular `wt2 n m ≤ wt (n + 1) (4 * m)`).
Proved by a 2-variable carry automaton on `4 * x + prev + c = x + 3 * x + prev + c`
with potential `Φ(prev, c) = if prev = 1 ∧ c = 0 then 1 else 0`. -/
theorem wt2_le_wt_four_exact {n m : ℕ} (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3) :
    wt2 n m ≤ wt n (4 * m) := by
  let Φ (prev c : ℕ) : ℕ := if prev = 1 ∧ c = 0 then 1 else 0
  have aux : ∀ k x prev c, prev ≤ 2 → c ≤ 1 → (prev = 0 → c = 0) →
      (∀ i < k, 1 ≤ x / 3 ^ i % 3) →
      wt2 k x ≤ wt k (4 * x + prev + c) + Φ prev c := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _; simp [wt2]
    | succ k ih =>
      intro x prev c hp hc h0c hx
      have hd0 : 1 ≤ x % 3 := by simpa using hx 0 (by omega)
      have hd0_le : x % 3 ≤ 2 := by omega
      have hx' : ∀ i < k, 1 ≤ (x / 3) / 3 ^ i % 3 := by
        intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hx (i + 1) (by omega)
      let d := x % 3
      let c' := (d + prev + c) / 3
      have hdiv : (4 * x + prev + c) / 3 = 4 * (x / 3) + d + c' := by
        have := Nat.mod_add_div x 3
        change (4 * x + prev + c) / 3 = 4 * (x / 3) + (x % 3) + (x % 3 + prev + c) / 3
        omega
      have hmod : (4 * x + prev + c) % 3 = (d + prev + c) % 3 := by
        have := Nat.mod_add_div x 3
        change (4 * x + prev + c) % 3 = (x % 3 + prev + c) % 3
        omega
      have hc'_le : c' ≤ 1 := by dsimp [c', d]; omega
      have hstep := ih (x / 3) d c' hd0_le hc'_le (by dsimp [d]; omega) hx'
      rw [wt2, wt, hdiv, hmod]
      change (if d = 2 then 1 else 0) + wt2 k (x / 3) ≤
        (if (d + prev + c) % 3 = 0 then 0 else 1) + wt k (4 * (x / 3) + d + c') + Φ prev c
      have hphi : (if d = 2 then 1 else 0) + Φ d c' ≤
          (if (d + prev + c) % 3 = 0 then 0 else 1) + Φ prev c := by
        dsimp only [Φ, c']
        have hdv_pos : d = 1 ∨ d = 2 := by omega
        rcases hdv_pos with hdv | hdv <;>
          (rcases (show prev = 0 ∨ prev = 1 ∨ prev = 2 by omega) with hpv | hpv | hpv) <;>
          (rcases (show c = 0 ∨ c = 1 by omega) with hcv | hcv) <;>
          simp [hdv, hpv, hcv] at h0c ⊢
      omega
  have := aux n m 0 0 (by decide) (by decide) (fun _ => rfl) h
  simpa [Φ] using this

theorem wt2_le_wt_four {n m : ℕ} (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3) :
    wt2 n m ≤ wt (n + 1) (4 * m) :=
  (wt2_le_wt_four_exact h).trans (wt_mono (Nat.le_succ n) _)

/-- Exact digit-level bound: `wt2 n (u^2) ≤ 2 * wt2 n u^2 + 5 * wt2 n u + 3`
(strengthening the naive `4 * wt2^2 + 10 * wt2 + 6` by a factor of `2`). -/
theorem wt2_u2_le_quadratic_wt2_u {n u : ℕ}
    (hn : 1 ≤ n) (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    2 * wt2 n (u ^ 2) ≤ 4 * wt2 n u ^ 2 + 10 * wt2 n u + 6 := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 := (comp_digits_iff husq).mp (fun i _ => hw i)
  have h1 := wt2_le_wt_four hm
  have ha_lt : 2 * u - 1 < 3 ^ n := by
    have : 2 * u ≤ 3 ^ n := by
      by_contra hgt
      have hge : 3 ^ n + 1 ≤ 2 * u := by omega
      have h9 : 9 ≤ 3 ^ n ∨ n = 1 := by
        by_cases hn2 : 2 ≤ n
        · left; calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn2
        · right; omega
      rcases h9 with h9 | rfl
      · nlinarith only [husq, hge, h9]
      · nlinarith only [husq, hge]
    omega
  have h4eq : 4 * u ^ 2 = (2 * u - 1) ^ 2 + (2 * (2 * u - 1) + 1) := by
    have : 2 * u = (2 * u - 1) + 1 := by omega
    calc 4 * u ^ 2 = (2 * u) ^ 2 := by ring
      _ = ((2 * u - 1) + 1) ^ 2 := by conv_lhs => rw [this]
      _ = _ := by ring
  have hw1 := wt_add (n + 1) ((2 * u - 1) ^ 2) (2 * (2 * u - 1) + 1)
  have hw2 := wt_add (n + 1) (2 * (2 * u - 1)) 1
  have hw_sq := wt_sq_binary (n + 1) n (2 * u - 1) ha_lt ha
  have hw_two := wt_two_binary (n + 1) n (2 * u - 1) ha_lt ha
  have hw_one := wt_cap (k := 1) (x := 1) (by decide) (n + 1)
  have hw_a := (wt_a_automaton_bounds hu hn ha).1
  rw [h4eq] at h1
  nlinarith only [h1, hw1, hw2, hw_sq, hw_two, hw_one, hw_a]

/-- Even/odd leading prefix constraints on `a = 2 * u - 1` and modular constraints mod 9 and 27. -/
theorem witness_prefix_and_mod {n u x : ℕ} (h : Witness n u x) :
    (∀ m, n = 2 * m → 13 * 3 ^ (m - 2) ≤ 2 * u - 1 ∧ 2 * u - 1 < 3 ^ (m + 1)) ∧
    (∀ m, n = 2 * m + 1 → 3 ^ (m + 1) ≤ 2 * u - 1 ∧ 2 * (2 * u - 1) < 7 * 3 ^ m) ∧
    (u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7) ∧
    ((2 * u - 1) % 9 = 0 ∨ (2 * u - 1) % 9 = 3 ∨ (2 * u - 1) % 9 = 4) ∧
    (2 * u - 1) % 27 ≠ 0 := by
  obtain ⟨hn, hu, h10u, _, husq, h2u2, ha, hw, _⟩ := h
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 := (comp_digits_iff husq).mp (fun i _ => hw i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hnm
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      rw [hnm, hm1] at h10u
      omega
    have hpow : 3 ^ n = (3 ^ m) ^ 2 := by rw [hnm, ← pow_mul]; ring_nf
    have hpm : 9 ≤ 3 ^ m := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hup : 2 * u - 1 < 3 ^ (m + 1) := by
      have : u < 3 ^ m := by
        by_contra hge
        have hsq : (3 ^ m) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      rw [pow_succ]; omega
    have hlo_sq : 3 ^ (m - 2) * 3 ^ (m - 2) * 81 ≤ 2 * u ^ 2 + 1 := by
      have hm_eq : 3 ^ m = 9 * 3 ^ (m - 2) := by
        conv_lhs => rw [show m = (m - 2) + 2 by omega]
        rw [pow_add]; ring
      rw [hpow, hm_eq] at h2u2
      linarith only [h2u2]
    have hge12 : 12 * 3 ^ (m - 2) ≤ 2 * u - 1 := by
      by_contra hlt
      have : 2 * u ≤ 12 * 3 ^ (m - 2) := by omega
      have hsq : 4 * u ^ 2 ≤ 144 * (3 ^ (m - 2) * 3 ^ (m - 2)) := by nlinarith only [this]
      have hpos : 1 ≤ 3 ^ (m - 2) * 3 ^ (m - 2) :=
        Nat.mul_pos (by positivity) (by positivity)
      linarith only [hlo_sq, hsq, hpos]
    have hge13 : 13 * 3 ^ (m - 2) ≤ 2 * u - 1 := by
      by_contra hlt
      have hdig : (2 * u - 1) / 3 ^ (m - 2) = 12 := by
        have h1 : 12 ≤ (2 * u - 1) / 3 ^ (m - 2) :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ (m - 2))).mpr hge12
        have h2 : (2 * u - 1) / 3 ^ (m - 2) < 13 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (m - 2))).mpr (by omega)
        omega
      let rem := (2 * u - 1) % 3 ^ (m - 2)
      have hrem_dig : ∀ i, rem / 3 ^ i % 3 ≤ 1 := by
        intro i
        by_cases hi : i < m - 2
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ m - 2 by omega)
          change (2 * u - 1) % 3 ^ (m - 2) / 3 ^ i % 3 ≤ 1
          rw [hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
            Nat.mod_mul_right_div_self,
            Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
          exact ha i
        · have hlt_rem : rem < 3 ^ i :=
            lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.div_eq_of_lt hlt_rem]; decide
      have h2rem : 2 * rem < 3 ^ (m - 2) := binary_bound (Nat.mod_lt _ (by positivity)) hrem_dig
      have hdec : 2 * u - 1 = rem + 12 * 3 ^ (m - 2) := by
        have := Nat.mod_add_div (2 * u - 1) (3 ^ (m - 2))
        rw [hdig] at this
        change rem + 3 ^ (m - 2) * 12 = 2 * u - 1 at this
        omega
      by_cases hm2' : m = 2
      · subst hm2'
        have hrem0 : rem = 0 := by change (2 * u - 1) % 1 = 0; exact Nat.mod_one _
        rw [hrem0] at hdec; omega
      · have hj3 : 3 ≤ 3 ^ (m - 2) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h4u : 4 * u ≤ 25 * 3 ^ (m - 2) + 1 := by omega
        have hsq : 16 * u ^ 2 ≤ (25 * 3 ^ (m - 2) + 1) ^ 2 := by nlinarith only [h4u]
        nlinarith only [hlo_sq, hsq, hj3]
    exact ⟨hge13, hup⟩
  · intro m hnm
    have hm1 : 1 ≤ m := by omega
    have hpow : 3 ^ n = 3 * (3 ^ m) ^ 2 := by rw [hnm, pow_succ', ← pow_mul]; ring_nf
    have hpm : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
    have hpm_sq : 9 ≤ (3 ^ m) ^ 2 := by nlinarith only [hpm]
    have hlo_2 : 2 * 3 ^ m ≤ 2 * u - 1 := by
      by_contra hlt
      have : 2 * u ≤ 2 * 3 ^ m := by omega
      have hsq : 4 * u ^ 2 ≤ 4 * (3 ^ m) ^ 2 := by nlinarith only [this]
      linarith only [h2u2, hpow, hsq, hpm_sq]
    have hge3 : 3 ^ (m + 1) ≤ 2 * u - 1 := by
      by_contra hlt
      have htop : (2 * u - 1) / 3 ^ m = 2 := by
        have h1 : 2 ≤ (2 * u - 1) / 3 ^ m :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ m)).mpr hlo_2
        have h2 : (2 * u - 1) / 3 ^ m < 3 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ m)).mpr (by rw [pow_succ'] at hlt; omega)
        omega
      have := ha m
      rw [htop] at this
      omega
    have hup : 2 * (2 * u - 1) < 7 * 3 ^ m := by
      by_contra hge
      have h4u : 7 * 3 ^ m ≤ 4 * u := by omega
      have hsq : 49 * (3 ^ m) ^ 2 ≤ 16 * u ^ 2 := by
        calc 49 * (3 ^ m) ^ 2 = (7 * 3 ^ m) ^ 2 := by ring
          _ ≤ (4 * u) ^ 2 := Nat.pow_le_pow_left h4u 2
          _ = 16 * u ^ 2 := by ring
      linarith only [husq, hpow, hsq, hpm_sq]
    exact ⟨hge3, hup⟩
  · have h0 := hm 0 (by omega)
    have h1 := hm 1 (by omega)
    have ha0 := ha 0
    have ha1 := ha 1
    simp only [pow_zero, pow_one, Nat.div_one] at h0 h1 ha0 ha1
    have hsq1 : u ^ 2 / 3 % 3 = (u % 9) ^ 2 / 3 % 3 := by
      have : u ^ 2 % 9 = (u % 9) ^ 2 % 9 := Nat.pow_mod u 2 9
      have hl : u ^ 2 / 3 % 3 = u ^ 2 % 9 / 3 := by
        rw [show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
      have hr : (u % 9) ^ 2 / 3 % 3 = (u % 9) ^ 2 % 9 / 3 := by
        rw [show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
      rw [hl, hr, this]
    rw [hsq1] at h1
    have := Nat.mod_lt u (by decide : 0 < 9)
    interval_cases hr : u % 9 <;> omega
  · have h0 := hm 0 (by omega)
    have h1 := hm 1 (by omega)
    have ha0 := ha 0
    have ha1 := ha 1
    simp only [pow_zero, pow_one, Nat.div_one] at h0 h1 ha0 ha1
    have hsq1 : u ^ 2 / 3 % 3 = (u % 9) ^ 2 / 3 % 3 := by
      have : u ^ 2 % 9 = (u % 9) ^ 2 % 9 := Nat.pow_mod u 2 9
      have hl : u ^ 2 / 3 % 3 = u ^ 2 % 9 / 3 := by
        rw [show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
      have hr : (u % 9) ^ 2 / 3 % 3 = (u % 9) ^ 2 % 9 / 3 := by
        rw [show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
      rw [hl, hr, this]
    rw [hsq1] at h1
    have := Nat.mod_lt u (by decide : 0 < 9)
    interval_cases hr : u % 9 <;> omega
  · intro hz
    by_cases hn3 : 3 ≤ n
    · exact binary_zero_run_forbid hu husq ha hw
        (p := 0) (q := 3) (a_lo := 0) (a_hi := (2 * u - 1) / 27)
        (by have := Nat.mod_add_div (2 * u - 1) 27; omega) (by decide) hn3 (Or.inl ⟨rfl, le_rfl⟩)
    · have hn2 : n = 2 := by omega
      rw [hn2] at h10u
      omega

end R3H2Gap
