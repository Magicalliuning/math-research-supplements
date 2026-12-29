import EffectiveABC

/-!
# Unified explicit effective-ABC bounds for OEIS A402459 (R3.H1, R3.H2, R3.H3)

Liuning Peng (@Magicalliuning), 29 December 2026.

Pure Mathlib on Lean 4.33.1, zero external ABC imports, zero custom axioms.

Establishes explicit closed-form effective thresholds (no existential `∃ L₀`) across
all branches of OEIS A402459 under `NatAt (1 / (2 * (2 * m + 1))) K` (and directly
under `AbcQTower` / `AbcQEff` matching `constantterm/gln` verbatim):

1. **General window (`window_y_joint_bound`, `window_valuation_bound`)**:
   for `2 * y^2 + 1 = 2 * x^2 + 3^L`, explicit joint square/3-adic divisor bound on
   `2 * y^2 + 1` and `y`.
2. **Odd-length `R3.H1` high-valuation branch (`r3h1_high_val_bound`, `r3h1_high_val_tower`)**:
   explicitly eliminates `2 * v ≥ (1 + 1 / (m + 1)) * n + 2` (and square-divisor
   strengthenings) above `5 * 3^(2*n) ≥ 18^(3*m+3) * K^(6*m+4)`, pinching `R3.H1.R1.H2`
   (`n ≤ 2 * v`, `b = 0`) into the critical band `n ≤ 2 * v < (1 + 1/(m+1)) * n + 2`.
3. **Unified even-length `R3.H2 + R3.H3` half-scale radical cuts (`r3_even_joint_bound`,
   `r3_even_valuation_bound`, `r3h2_valuation_explicit`)**:
   simultaneously covers both `c = 0` (`R3.H2`) and `c > 0` (`R3.H3`) with explicit
   carry weight `2 * (c + 1) * 3^n`.
4. **Unified `R3.H2 + R3.H3` constant-block bound (`r3_even_const_block_bound`,
   `r3_even_const_block_tower`)**:
   via exact `gcd`-cancellation (`core_two_sq_pow3_rad`), proves that any constant
   digit block `δ ∈ {0, 1}` of width `r` starting at `i` (`i + r ≤ n`) in `b` satisfies
   `3^(n - i) ≤ 2 * 216^(3*m+3) * K^(6*m+4)` whenever
   `(2 * (c + 1) * 3^n)^(m + 2) ≤ 3^(2 * r * (m + 1))`.
-/

namespace EffectiveA402459

open EffectiveABC

/-! ### 1. General `1 + 2 * y^2 = 2 * y^2 + 1` joint radical cut -/

/-- For any `y > 0`, `3^k * d^2 ∣ 2 * y^2 + 1`, and `t^2 ∣ y`,
`(3^k * d * t)^2 * natRadical (2 * y^2 * (2 * y^2 + 1))^2 ≤ 18 * (2 * y^2 + 1)^3`. -/
theorem two_sq_plus_one_rad_le {y k d t : ℕ} (hy : 0 < y)
    (hdvd1 : 3 ^ k * d ^ 2 ∣ 2 * y ^ 2 + 1) (hdvd2 : t ^ 2 ∣ y) :
    (3 ^ k * d * t) ^ 2 * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1)) ^ 2 ≤
      18 * (2 * y ^ 2 + 1) ^ 3 := by
  have hc_pos : 0 < 2 * y ^ 2 + 1 := by positivity
  have h1 : 3 ^ k * d * natRadical (2 * y ^ 2 + 1) ≤ 3 * (2 * y ^ 2 + 1) :=
    mul_natRadical_le_of_pow3_sq_dvd hc_pos hdvd1
  have h2_rad : natRadical (2 * y ^ 2) ≤ 2 * natRadical y := by
    have hm := natRadical_mul_le (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero 2 hy.ne')
    rw [natRadical_prime Nat.prime_two] at hm
    exact hm.trans (Nat.mul_le_mul_left 2 (natRadical_pow_le 2))
  have h2 : t * natRadical (2 * y ^ 2) ≤ 2 * y := by
    calc t * natRadical (2 * y ^ 2)
        ≤ t * (2 * natRadical y) := Nat.mul_le_mul_left t h2_rad
      _ = 2 * (t * natRadical y) := by ring
      _ ≤ 2 * y := Nat.mul_le_mul_left 2 (mul_natRadical_le_of_sq_dvd hy hdvd2)
  have hrad_mul : natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1)) ≤
      natRadical (2 * y ^ 2) * natRadical (2 * y ^ 2 + 1) := by
    rw [one_mul]
    exact natRadical_mul_le (by positivity) hc_pos.ne'
  have hprod : 3 ^ k * d * t * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1)) ≤
      6 * y * (2 * y ^ 2 + 1) := by
    calc 3 ^ k * d * t * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1))
        ≤ 3 ^ k * d * t * (natRadical (2 * y ^ 2) * natRadical (2 * y ^ 2 + 1)) :=
            Nat.mul_le_mul_left _ hrad_mul
      _ = (t * natRadical (2 * y ^ 2)) * (3 ^ k * d * natRadical (2 * y ^ 2 + 1)) := by ring
      _ ≤ (2 * y) * (3 * (2 * y ^ 2 + 1)) := Nat.mul_le_mul h2 h1
      _ = 6 * y * (2 * y ^ 2 + 1) := by ring
  have hsq : (3 ^ k * d * t * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1))) ^ 2 ≤
      (6 * y * (2 * y ^ 2 + 1)) ^ 2 := Nat.pow_le_pow_left hprod 2
  have h2y2 : 2 * y ^ 2 ≤ 2 * y ^ 2 + 1 := Nat.le_succ _
  calc (3 ^ k * d * t) ^ 2 * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1)) ^ 2
      = (3 ^ k * d * t * natRadical (1 * (2 * y ^ 2) * (2 * y ^ 2 + 1))) ^ 2 := by ring
    _ ≤ (6 * y * (2 * y ^ 2 + 1)) ^ 2 := hsq
    _ = 18 * (2 * y ^ 2) * (2 * y ^ 2 + 1) ^ 2 := by ring
    _ ≤ 18 * (2 * y ^ 2 + 1) * (2 * y ^ 2 + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 h2y2)
    _ = 18 * (2 * y ^ 2 + 1) ^ 3 := by ring

/-- General explicit joint divisor bound on `2 * y^2 + 1` and `y`. -/
theorem window_y_joint_bound {m K y k d t : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hy : 0 < y)
    (hdvd1 : 3 ^ k * d ^ 2 ∣ 2 * y ^ 2 + 1) (hdvd2 : t ^ 2 ∣ y)
    (hdom : (2 * y ^ 2 + 1) ^ (m + 2) ≤ (3 ^ k * d * t) ^ (2 * m + 2)) :
    2 * y ^ 2 + 1 ≤ 18 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  exact effective_sq_radical_cut hK (by decide : 1 ≤ 18) hNatAt
    (by decide : 0 < 1) (by positivity : 0 < 2 * y ^ 2)
    (Nat.coprime_one_left (2 * y ^ 2)) (by omega)
    (two_sq_plus_one_rad_le hy hdvd1 hdvd2) hdom

/-- General window valuation bound for `2 * y^2 + 1 = 2 * x^2 + 3^L`. -/
theorem window_valuation_bound {m K x y L v : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hy : 0 < y) (hwin : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L)
    (hxv : 3 ^ v ∣ x) (h2vL : 2 * v ≤ L)
    (hdom : (2 * y ^ 2 + 1) ^ (m + 2) ≤ (3 ^ (2 * v)) ^ (2 * m + 2)) :
    3 ^ L ≤ 18 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  have hdvd_x2 : 3 ^ (2 * v) ∣ 2 * x ^ 2 := by
    obtain ⟨q, rfl⟩ := hxv
    refine ⟨2 * q ^ 2, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm v 2]; ring
  have hdvd_L : 3 ^ (2 * v) ∣ 3 ^ L := Nat.pow_dvd_pow 3 h2vL
  have hdvd_y : 3 ^ (2 * v) * 1 ^ 2 ∣ 2 * y ^ 2 + 1 := by
    rw [one_pow, mul_one, hwin]
    exact dvd_add hdvd_x2 hdvd_L
  have hbd := window_y_joint_bound (k := 2 * v) (d := 1) (t := 1)
    hK hNatAt hy hdvd_y (by simp) (by simpa using hdom)
  have hlt : 3 ^ L ≤ 2 * y ^ 2 + 1 := by omega
  exact hlt.trans hbd

/-! ### 2. Odd-length `R3.H1` high-valuation explicit threshold -/

/-- Explicit effective-ABC bound on `R3.H1` (in particular the high-valuation `b = 0` branch
`R3.H1.R1.H2` where `n ≤ 2 * v`): if `0 < u`, `4 * u < 3^n`, `3^(2 * v) * d^2 ∣ 2 * y^2 + 1`,
and `t^2 ∣ y`, then `(7 * 3^(2 * n))^(m + 2) ≤ (3^(2 * v) * d * t)^(2 * m + 2)` forces
`5 * 3^(2 * n) < 18^(3 * m + 3) * K^(6 * m + 4)`. -/
theorem r3h1_high_val_bound {m K n u c b y v d t : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hu_pos : 0 < u) (h4u : 4 * u < 3 ^ n)
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hy_eq : 2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c)))
    (hdvd1 : 3 ^ (2 * v) * d ^ 2 ∣ 2 * y ^ 2 + 1) (hdvd2 : t ^ 2 ∣ y)
    (hdom : (7 * 3 ^ (2 * n)) ^ (m + 2) ≤ (3 ^ (2 * v) * d * t) ^ (2 * m + 2)) :
    5 * 3 ^ (2 * n) < 18 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  have hT_pos : 0 < 3 ^ n := by positivity
  have hT2 : (3 ^ n) ^ 2 = 3 ^ (2 * n) := by rw [← pow_mul, mul_comm]
  have hxy : 2 * y ^ 2 + 1 = 2 * (3 ^ n + u) ^ 2 + 3 * (3 ^ n) ^ 2 := by
    have : b + 3 ^ n * (2 * u + c) = u ^ 2 + 2 * 3 ^ n * u := by linarith only [heq]
    nlinarith only [hy_eq, this]
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at hxy
    nlinarith only [hxy, hT_pos]
  have hlo : 5 * 3 ^ (2 * n) < 2 * y ^ 2 + 1 := by
    rw [← hT2]
    nlinarith only [hxy, hu_pos, hT_pos]
  have hhi : 2 * y ^ 2 + 1 ≤ 7 * 3 ^ (2 * n) := by
    rw [← hT2]
    have h4x : 4 * (3 ^ n + u) < 5 * 3 ^ n := by omega
    have hsq : 16 * (3 ^ n + u) ^ 2 < 25 * (3 ^ n) ^ 2 := by
      calc 16 * (3 ^ n + u) ^ 2 = (4 * (3 ^ n + u)) ^ 2 := by ring
        _ < (5 * 3 ^ n) ^ 2 := Nat.pow_lt_pow_left h4x (by decide)
        _ = 25 * (3 ^ n) ^ 2 := by ring
    nlinarith only [hxy, hsq]
  have hdom' : (2 * y ^ 2 + 1) ^ (m + 2) ≤ (3 ^ (2 * v) * d * t) ^ (2 * m + 2) :=
    (Nat.pow_le_pow_left hhi (m + 2)).trans hdom
  have hbd := window_y_joint_bound hK hNatAt hy_pos hdvd1 hdvd2 hdom'
  omega

/-- Pure-valuation `AbcQTower` corollary for `R3.H1`: if `3^v ∣ u`, `v ≤ n`, and
`(m + 2) * (n + 1) ≤ 2 * (m + 1) * v` (i.e. `2 * v ≥ (1 + 1/(m+1)) * n + 1 + 1/(m+1)`),
then `5 * 3^(2 * n) < 18^(3 * m + 3) * (towerK (2 * m + 1))^(6 * m + 4)`. -/
theorem r3h1_high_val_tower (ht : AbcQTower) {m n u c b y v : ℕ}
    (hu_pos : 0 < u) (h4u : 4 * u < 3 ^ n)
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hy_eq : 2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c)))
    (hvu : 3 ^ v ∣ u) (hvn : v ≤ n)
    (hv_ge : (m + 2) * (n + 1) ≤ 2 * (m + 1) * v) :
    5 * 3 ^ (2 * n) < 18 ^ (3 * m + 3) * (towerK (2 * m + 1)) ^ (6 * m + 4) := by
  have hxy : 2 * y ^ 2 + 1 = 2 * (3 ^ n + u) ^ 2 + 3 * (3 ^ n) ^ 2 := by
    have : b + 3 ^ n * (2 * u + c) = u ^ 2 + 2 * 3 ^ n * u := by linarith only [heq]
    nlinarith only [hy_eq, this]
  have hdvd_y : 3 ^ (2 * v) * 1 ^ 2 ∣ 2 * y ^ 2 + 1 := by
    rw [one_pow, mul_one, hxy]
    have h1 : 3 ^ v ∣ 3 ^ n + u := dvd_add (Nat.pow_dvd_pow 3 hvn) hvu
    have h2 : 3 ^ (2 * v) ∣ 2 * (3 ^ n + u) ^ 2 := by
      obtain ⟨q, hq⟩ := h1
      refine ⟨2 * q ^ 2, ?_⟩
      rw [hq, mul_pow, ← pow_mul, mul_comm v 2]; ring
    have h3 : 3 ^ (2 * v) ∣ 3 * (3 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) 3
    exact dvd_add h2 h3
  have h7 : 7 * 3 ^ (2 * n) ≤ 3 ^ (2 * (n + 1)) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    have : 3 ^ 2 = 9 := by decide
    rw [this]; omega
  have hdom : (7 * 3 ^ (2 * n)) ^ (m + 2) ≤ (3 ^ (2 * v) * 1 * 1) ^ (2 * m + 2) := by
    rw [mul_one, mul_one]
    calc (7 * 3 ^ (2 * n)) ^ (m + 2)
        ≤ (3 ^ (2 * (n + 1))) ^ (m + 2) := Nat.pow_le_pow_left h7 (m + 2)
      _ = 3 ^ (2 * ((m + 2) * (n + 1))) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 3 ^ (2 * (2 * (m + 1) * v)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3 ^ (2 * v)) ^ (2 * m + 2) := by rw [← pow_mul]; congr 1; ring
  exact r3h1_high_val_bound (towerK_pos (2 * m + 1))
    (natAt_of_tower ht (by omega)) hu_pos h4u heq hy_eq hdvd_y (by simp) hdom

/-! ### 3. Unified even-length `R3.H2 + R3.H3` half-scale radical cuts -/

/-- Unified half-scale joint divisor bound covering BOTH `R3.H2` (`c = 0`) and `R3.H3` (`c > 0`).
From `u^2 + b + 1 = 3^n * (c + 1)` and `2 * b < 3^n`, we have
`3^n < 2 * u^2 + 1 < 2 * (c + 1) * 3^n`, giving an explicit closed-form bound on `3^n`. -/
theorem r3_even_joint_bound {m K n u b c k d t : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hu : 0 < u) (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (hb2 : 2 * b < 3 ^ n)
    (hdvd1 : 3 ^ k * d ^ 2 ∣ 2 * u ^ 2 + 1) (hdvd2 : t ^ 2 ∣ u)
    (hdom : (2 * (c + 1) * 3 ^ n) ^ (m + 2) ≤ (3 ^ k * d * t) ^ (2 * m + 2)) :
    3 ^ n ≤ 18 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  have hlo : 3 ^ n ≤ 2 * u ^ 2 + 1 := by
    have h1 : 2 * u ^ 2 + 2 * b + 2 = 2 * (3 ^ n * (c + 1)) := by linarith only [heq]
    have hge : 3 ^ n ≤ 3 ^ n * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hhi : 2 * u ^ 2 + 1 ≤ 2 * (c + 1) * 3 ^ n := by
    have : 2 * u ^ 2 + 2 * b + 2 = 2 * (c + 1) * 3 ^ n := by linarith only [heq]
    omega
  have hdom' : (2 * u ^ 2 + 1) ^ (m + 2) ≤ (3 ^ k * d * t) ^ (2 * m + 2) :=
    (Nat.pow_le_pow_left hhi (m + 2)).trans hdom
  have hbd := window_y_joint_bound hK hNatAt hu hdvd1 hdvd2 hdom'
  exact hlo.trans hbd

/-- Unified even-length `3`-adic valuation bound on `x` for BOTH `R3.H2` (`c = 0`) and
`R3.H3` (`c > 0`). If `3^v ∣ x` with `2 * v ≤ n`, then `3^(2 * v) ∣ 2 * u^2 + 1`, so
`(2 * (c + 1) * 3^n)^(m + 2) ≤ 3^(2 * v * (2 * m + 2))` forces
`3^n ≤ 18^(3 * m + 3) * K^(6 * m + 4)`. -/
theorem r3_even_valuation_bound {m K n u b c x v : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hu : 0 < u) (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (hb2 : 2 * b < 3 ^ n)
    (hx_eq : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1)
    (hxv : 3 ^ v ∣ x) (h2vn : 2 * v ≤ n)
    (hdom : (2 * (c + 1) * 3 ^ n) ^ (m + 2) ≤ (3 ^ (2 * v)) ^ (2 * m + 2)) :
    3 ^ n ≤ 18 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  have hdvd_x2 : 3 ^ (2 * v) ∣ 2 * x ^ 2 := by
    obtain ⟨q, rfl⟩ := hxv
    refine ⟨2 * q ^ 2, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm v 2]; ring
  have hdvd_T : 3 ^ (2 * v) ∣ 3 ^ n := Nat.pow_dvd_pow 3 h2vn
  have hdvd_lhs : 3 ^ (2 * v) ∣ 2 * x ^ 2 + 4 * u * 3 ^ n :=
    dvd_add hdvd_x2 (dvd_mul_of_dvd_right hdvd_T _)
  have hdvd_T2 : 3 ^ (2 * v) ∣ (3 ^ n) ^ 2 := by
    rw [sq]; exact dvd_mul_of_dvd_left hdvd_T _
  have hdvd_u : 3 ^ (2 * v) * 1 ^ 2 ∣ 2 * u ^ 2 + 1 := by
    rw [one_pow, mul_one]
    have hsum : 3 ^ (2 * v) ∣ (3 ^ n) ^ 2 + (2 * u ^ 2 + 1) := by
      have : (3 ^ n) ^ 2 + (2 * u ^ 2 + 1) = 2 * x ^ 2 + 4 * u * 3 ^ n := by omega
      rw [this]; exact hdvd_lhs
    exact (Nat.dvd_add_right hdvd_T2).mp hsum
  exact r3_even_joint_bound (k := 2 * v) (d := 1) (t := 1)
    hK hNatAt hu heq hb2 hdvd_u (by simp) (by simpa using hdom)

/-- Explicit `AbcQTower` specialization to `R3.H2` (`c = 0`):
whenever `4 * (m + 1) * v ≥ (m + 2) * (n + 1)` (i.e. `v_3(x) ≥ (1/4 + 1/(4*(m+1))) * (n + 1)`),
`3^n < 18^(3 * m + 3) * (towerK (2 * m + 1))^(6 * m + 4)`. -/
theorem r3h2_valuation_tower (ht : AbcQTower) {m n u x v : ℕ}
    (hu : 0 < u) (hu2_lt : u ^ 2 < 3 ^ n) (hu2_ge : 3 ^ n ≤ 2 * u ^ 2 + 1)
    (hx_eq : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1)
    (hxv : 3 ^ v ∣ x) (h2vn : 2 * v ≤ n)
    (hv_ge : (m + 2) * (n + 1) ≤ 4 * (m + 1) * v) :
    3 ^ n ≤ 18 ^ (3 * m + 3) * (towerK (2 * m + 1)) ^ (6 * m + 4) := by
  let b := 3 ^ n - 1 - u ^ 2
  have heq : u ^ 2 + b + 1 = 3 ^ n * (0 + 1) := by dsimp [b]; omega
  have hb2 : 2 * b < 3 ^ n := by dsimp [b]; omega
  have h2T : 2 * (0 + 1) * 3 ^ n ≤ 3 ^ (n + 1) := by rw [pow_succ]; omega
  have hdom : (2 * (0 + 1) * 3 ^ n) ^ (m + 2) ≤ (3 ^ (2 * v)) ^ (2 * m + 2) := by
    calc (2 * (0 + 1) * 3 ^ n) ^ (m + 2)
        ≤ (3 ^ (n + 1)) ^ (m + 2) := Nat.pow_le_pow_left h2T (m + 2)
      _ = 3 ^ ((m + 2) * (n + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 3 ^ (4 * (m + 1) * v) := Nat.pow_le_pow_right (by decide) hv_ge
      _ = (3 ^ (2 * v)) ^ (2 * m + 2) := by rw [← pow_mul]; congr 1; ring
  exact r3_even_valuation_bound (towerK_pos (2 * m + 1))
    (natAt_of_tower ht (by omega)) hu heq hb2 hx_eq hxv h2vn hdom

/-! ### 4. Unified `R3.H2 + R3.H3` constant-block bound with exact `g`-cancellation -/

/-- Exact `gcd`-cancelling radical inequality for any reduced triple `(x, y, z)` arising from
`g * x = 2 * u^2`, `g * y = B`, `g * z = 3^(i + r) * Q` with `B ≤ 2 * 3^i`:
the `3^s * g₀` divisor factors cancel completely, yielding
`3^(2 * r) * natRadical (x * y * z)^2 ≤ 216 * M^3` for any common upper bound `M ≥ x, z`. -/
theorem core_two_sq_pow3_rad {g u B Q i r x y z M : ℕ}
    (hg : 0 < g) (hu : 0 < u) (hB_pos : 0 < B) (hB_le : B ≤ 2 * 3 ^ i)
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hz_pos : 0 < z)
    (hx : g * x = 2 * u ^ 2) (hy : g * y = B) (hz : g * z = 3 ^ (i + r) * Q)
    (hxM : x ≤ M) (hzM : z ≤ M) :
    3 ^ (2 * r) * natRadical (x * y * z) ^ 2 ≤ 216 * M ^ 3 := by
  let s := g.factorization 3
  obtain ⟨g0, hg_eq⟩ := Nat.ordProj_dvd g 3
  change g = 3 ^ s * g0 at hg_eq
  have hg0_pos : 0 < g0 := by
    by_contra h0
    have : g0 = 0 := by omega
    rw [this, mul_zero] at hg_eq
    omega
  have hg0_ndvd : ¬ 3 ∣ g0 := by
    intro h3
    obtain ⟨t, ht⟩ := h3
    have hpow : 3 ^ (s + 1) ∣ g := ⟨t, by rw [hg_eq, ht, pow_succ]; ring⟩
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hg.ne').mp hpow
    omega
  have hs_le : s ≤ i := by
    by_contra hgt
    have hge : i + 1 ≤ s := by omega
    have h1 : 3 ^ (i + 1) ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hge
    have h2 : 3 ^ s ≤ g := by
      rw [hg_eq]
      exact Nat.le_mul_of_pos_right _ hg0_pos
    have h3 : g ≤ B := by
      rw [← hy]
      exact Nat.le_mul_of_pos_right _ hy_pos
    rw [pow_succ] at h1
    omega
  -- Step 1: divide out `3^(s/2)` from `u` to bound `natRadical x ^ 2 ≤ 6 * g0^2 * x`.
  let k := s / 2
  have hs_split : s = 2 * k + s % 2 := (Nat.div_add_mod s 2).symm
  have h2k_dvd_g : 3 ^ (2 * k) ∣ g := by
    rw [hg_eq, hs_split, pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h2k_dvd_2u2 : 3 ^ (2 * k) ∣ 2 * u ^ 2 := by
    rw [← hx]
    exact dvd_mul_of_dvd_left h2k_dvd_g x
  have hcop2 : (3 ^ (2 * k)).Coprime 2 :=
    Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)
  have h2k_dvd_u2 : (3 ^ k) ^ 2 ∣ u ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
    exact hcop2.dvd_of_dvd_mul_left h2k_dvd_2u2
  have hk_dvd_u : 3 ^ k ∣ u := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2k_dvd_u2
  obtain ⟨u1, hu1⟩ := hk_dvd_u
  have hu1_pos : 0 < u1 := by
    by_contra h0
    have : u1 = 0 := by omega
    rw [this, mul_zero] at hu1
    omega
  have hx_red : 3 ^ (s % 2) * g0 * x = 2 * u1 ^ 2 := by
    have hfull : 3 ^ (2 * k) * (3 ^ (s % 2) * g0 * x) = 3 ^ (2 * k) * (2 * u1 ^ 2) := by
      calc 3 ^ (2 * k) * (3 ^ (s % 2) * g0 * x)
          = (3 ^ (2 * k) * 3 ^ (s % 2) * g0) * x := by ring
        _ = g * x := by rw [← pow_add, ← hs_split, ← hg_eq]
        _ = 2 * (3 ^ k * u1) ^ 2 := by rw [hx, hu1]
        _ = 3 ^ (2 * k) * (2 * u1 ^ 2) := by rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (2 * k)) hfull
  have hx_rad_sq : natRadical x ^ 2 ≤ 6 * g0 ^ 2 * x := by
    have hrx : natRadical x ≤ 2 * u1 := by
      have hdvd : x ∣ 2 * u1 ^ 2 := ⟨3 ^ (s % 2) * g0, by linarith only [hx_red]⟩
      exact (natRadical_dvd_le hdvd (by positivity)).trans (natRadical_two_mul_sq_le u1 hu1_pos)
    have hrem : 3 ^ (s % 2) ≤ 3 := by
      rcases (show s % 2 = 0 ∨ s % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
    have hg0_le : g0 ≤ g0 ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hg0_pos
    calc natRadical x ^ 2
        ≤ (2 * u1) ^ 2 := Nat.pow_le_pow_left hrx 2
      _ = 2 * (2 * u1 ^ 2) := by ring
      _ = 2 * (3 ^ (s % 2) * g0 * x) := by rw [hx_red]
      _ = (2 * 3 ^ (s % 2)) * g0 * x := by ring
      _ ≤ 6 * g0 ^ 2 * x := by
            have h1 : 2 * 3 ^ (s % 2) ≤ 6 := by omega
            exact Nat.mul_le_mul_right x (Nat.mul_le_mul h1 hg0_le)
  -- Step 2: `3^(2*s) * g0^2 * natRadical y ^ 2 ≤ 4 * 3^(2*i)`.
  have hy_rad_sq : 3 ^ (2 * s) * g0 ^ 2 * natRadical y ^ 2 ≤ 4 * 3 ^ (2 * i) := by
    have h1 : 3 ^ s * g0 * natRadical y ≤ 2 * 3 ^ i := by
      calc 3 ^ s * g0 * natRadical y
          ≤ 3 ^ s * g0 * y := Nat.mul_le_mul_left _ (natRadical_le_self hy_pos)
        _ = g * y := by rw [← hg_eq]
        _ = B := hy
        _ ≤ 2 * 3 ^ i := hB_le
    have h2 := Nat.pow_le_pow_left h1 2
    calc 3 ^ (2 * s) * g0 ^ 2 * natRadical y ^ 2
        = (3 ^ s * g0 * natRadical y) ^ 2 := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]
      _ ≤ (2 * 3 ^ i) ^ 2 := h2
      _ = 4 * 3 ^ (2 * i) := by rw [mul_pow, ← pow_mul, mul_comm i 2]; norm_num
  -- Step 3: `3^(i + r - s) ∣ z`, so `3^(2*(i+r)) * natRadical z ^ 2 ≤ 9 * 3^(2*s) * z^2`.
  have hz_rad_sq : 3 ^ (2 * (i + r)) * natRadical z ^ 2 ≤ 9 * 3 ^ (2 * s) * z ^ 2 := by
    have hz_red : g0 * z = 3 ^ (i + r - s) * Q := by
      have hfull : 3 ^ s * (g0 * z) = 3 ^ s * (3 ^ (i + r - s) * Q) := by
        calc 3 ^ s * (g0 * z) = g * z := by rw [← mul_assoc, ← hg_eq]
          _ = 3 ^ (i + r) * Q := hz
          _ = 3 ^ s * (3 ^ (i + r - s) * Q) := by
                rw [← mul_assoc, ← pow_add, show s + (i + r - s) = i + r by omega]
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ s) hfull
    have hcop_g0 : (3 ^ (i + r - s)).Coprime g0 :=
      Nat.Coprime.pow_left _ (Nat.prime_three.coprime_iff_not_dvd.mpr hg0_ndvd)
    have hpow_dvd_z : 3 ^ (i + r - s) * 1 ^ 2 ∣ z := by
      rw [one_pow, mul_one]
      exact hcop_g0.dvd_of_dvd_mul_left ⟨Q, hz_red⟩
    have hz1 := mul_natRadical_le_of_pow3_sq_dvd hz_pos hpow_dvd_z
    rw [mul_one] at hz1
    have hz2 : 3 ^ (i + r) * natRadical z ≤ 3 * 3 ^ s * z := by
      calc 3 ^ (i + r) * natRadical z
          = 3 ^ s * (3 ^ (i + r - s) * natRadical z) := by
              rw [← mul_assoc, ← pow_add, show s + (i + r - s) = i + r by omega]
        _ ≤ 3 ^ s * (3 * z) := Nat.mul_le_mul_left _ hz1
        _ = 3 * 3 ^ s * z := by ring
    have hz3 := Nat.pow_le_pow_left hz2 2
    calc 3 ^ (2 * (i + r)) * natRadical z ^ 2
        = (3 ^ (i + r) * natRadical z) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (i + r) 2]
      _ ≤ (3 * 3 ^ s * z) ^ 2 := hz3
      _ = 9 * 3 ^ (2 * s) * z ^ 2 := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]; norm_num
  -- Step 4: multiply and cancel `3^(2*s) * g0^2 * 3^(2*i)`.
  have hprod :
      (3 ^ (2 * s) * g0 ^ 2 * 3 ^ (2 * i)) *
        (3 ^ (2 * r) * (natRadical x * natRadical y * natRadical z) ^ 2) ≤
      (3 ^ (2 * s) * g0 ^ 2 * 3 ^ (2 * i)) * (216 * x * z ^ 2) := by
    have hm12 := Nat.mul_le_mul hx_rad_sq hy_rad_sq
    have hm123 := Nat.mul_le_mul hm12 hz_rad_sq
    have hpow_ir : 3 ^ (2 * (i + r)) = 3 ^ (2 * i) * 3 ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    calc (3 ^ (2 * s) * g0 ^ 2 * 3 ^ (2 * i)) *
          (3 ^ (2 * r) * (natRadical x * natRadical y * natRadical z) ^ 2)
        = natRadical x ^ 2 * (3 ^ (2 * s) * g0 ^ 2 * natRadical y ^ 2) *
            (3 ^ (2 * (i + r)) * natRadical z ^ 2) := by rw [hpow_ir]; ring
      _ ≤ (6 * g0 ^ 2 * x) * (4 * 3 ^ (2 * i)) * (9 * 3 ^ (2 * s) * z ^ 2) := hm123
      _ = (3 ^ (2 * s) * g0 ^ 2 * 3 ^ (2 * i)) * (216 * x * z ^ 2) := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hprod (by positivity : 0 < 3 ^ (2 * s) * g0 ^ 2 * 3 ^ (2 * i))
  have hrad_xyz : natRadical (x * y * z) ≤ natRadical x * natRadical y * natRadical z := by
    calc natRadical (x * y * z)
        ≤ natRadical (x * y) * natRadical z :=
            natRadical_mul_le (mul_ne_zero hx_pos.ne' hy_pos.ne') hz_pos.ne'
      _ ≤ natRadical x * natRadical y * natRadical z :=
            Nat.mul_le_mul_right _ (natRadical_mul_le hx_pos.ne' hy_pos.ne')
  have hM3 : x * z ^ 2 ≤ M ^ 3 := by
    calc x * z ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul hxM (Nat.pow_le_pow_left hzM 2)
      _ = M ^ 3 := by ring
  calc 3 ^ (2 * r) * natRadical (x * y * z) ^ 2
      ≤ 3 ^ (2 * r) * (natRadical x * natRadical y * natRadical z) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_xyz 2)
    _ ≤ 216 * x * z ^ 2 := hcancel
    _ = 216 * (x * z ^ 2) := by ring
    _ ≤ 216 * M ^ 3 := Nat.mul_le_mul_left 216 hM3

private theorem binary_two_mul_lt {v k : ℕ}
    (hdig : ∀ j : ℕ, v / 3 ^ j % 3 ≤ 1) (hv : v < 3 ^ k) : 2 * v < 3 ^ k := by
  induction k generalizing v with
  | zero => simp at hv; simp [hv]
  | succ k ih =>
    rw [pow_succ'] at hv ⊢
    have h0 := hdig 0
    simp only [pow_zero, Nat.div_one] at h0
    have hup : ∀ j : ℕ, (v / 3) / 3 ^ j % 3 ≤ 1 := by
      intro j
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (j + 1)
    have hrec := ih hup (by omega)
    omega

private theorem const_block_decomp {b i r δ : ℕ} (_hδ : δ ≤ 1)
    (hconst : ∀ j, i ≤ j → j < i + r → b / 3 ^ j % 3 = δ) :
    2 * b = 2 * (b % 3 ^ i) + δ * 3 ^ i * (3 ^ r - 1) + 2 * 3 ^ (i + r) * (b / 3 ^ (i + r)) := by
  induction r with
  | zero =>
    simp only [add_zero, pow_zero, Nat.sub_self, mul_zero]
    have h := Nat.mod_add_div b (3 ^ i)
    linarith only [h]
  | succ r ih =>
    have hih := ih (fun j hj1 hj2 => hconst j hj1 (by omega))
    have hstep := hconst (i + r) (by omega) (by omega)
    have hdiv : b / 3 ^ (i + r) = 3 * (b / 3 ^ (i + r + 1)) + δ := by
      have h1 := Nat.div_add_mod (b / 3 ^ (i + r)) 3
      rw [hstep, Nat.div_div_eq_div_mul, ← pow_succ] at h1
      omega
    have h3r : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    have h3r1 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow (r + 1) 3 (by decide)
    have hidx : i + (r + 1) = i + r + 1 := by omega
    rw [hidx]
    zify [h3r, h3r1] at hih ⊢
    have hdivZ : (b / 3 ^ (i + r) : ℤ) = 3 * (b / 3 ^ (i + r + 1) : ℤ) + (δ : ℤ) := by
      exact_mod_cast hdiv
    rw [hdivZ] at hih
    set q : ℤ := (b / 3 ^ (i + r + 1) : ℤ)
    have hp1 : (3 : ℤ) ^ (r + 1) = 3 * (3 : ℤ) ^ r := by rw [pow_succ]; ring
    have hp2 : (3 : ℤ) ^ (i + r + 1) = 3 * (3 : ℤ) ^ (i + r) := by rw [pow_succ]; ring
    have hp3 : (3 : ℤ) ^ (i + r) = (3 : ℤ) ^ i * (3 : ℤ) ^ r := by rw [pow_add]
    rw [hp1, hp2]
    rw [hp3] at hih ⊢
    linarith

private theorem pow3_mod2 (i : ℕ) : 3 ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Unified constant-block effective-ABC bound covering BOTH `R3.H2` (`c = 0`) and `R3.H3` (`c > 0`):
if the `{0, 1}`-digit block `b` in `u^2 + b + 1 = 3^n * (c + 1)` is constant (`= δ ∈ {0, 1}`)
on `[i, i + r)` with `i + r ≤ n`, and `(2 * (c + 1) * 3^n)^(m + 2) ≤ 3^(2 * r * (m + 1))`, then
`3^(n - i) ≤ 2 * 216^(3 * m + 3) * K^(6 * m + 4)` (and hence `3^r` is bounded by the same). -/
theorem r3_even_const_block_bound {m K n u b c i r δ : ℕ}
    (hK : 1 ≤ K)
    (hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K : ℝ))
    (hu : 0 < u) (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (hb2 : 2 * b < 3 ^ n)
    (hb_dig : ∀ j : ℕ, b / 3 ^ j % 3 ≤ 1)
    (hir : i + r ≤ n) (hδ : δ ≤ 1)
    (hconst : ∀ j, i ≤ j → j < i + r → b / 3 ^ j % 3 = δ)
    (hdom : (2 * (c + 1) * 3 ^ n) ^ (m + 2) ≤ 3 ^ (2 * r * (m + 1))) :
    3 ^ (n - i) ≤ 4 * 216 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
  let blo := b % 3 ^ i
  let bhi := b / 3 ^ (i + r)
  have hblo_dig : ∀ j : ℕ, blo / 3 ^ j % 3 ≤ 1 := by
    intro j
    by_cases hj : j < i
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i from hj)
      dsimp [blo]
      rw [show i = j + (1 + t) by omega, pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + t) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
      exact hb_dig j
    · have hlt := Nat.mod_lt b (by positivity : 0 < 3 ^ i)
      have hdiv0 : blo / 3 ^ j = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hdiv0]; decide
  have hblo_2 : 2 * blo < 3 ^ i := binary_two_mul_lt hblo_dig (Nat.mod_lt b (by positivity))
  have hbhi_dig : ∀ j : ℕ, bhi / 3 ^ j % 3 ≤ 1 := by
    intro j; dsimp [bhi]; rw [Nat.div_div_eq_div_mul, ← pow_add]; exact hb_dig _
  have hbhi_lt : bhi < 3 ^ (n - (i + r)) := by
    dsimp [bhi]
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (i + r)), ← pow_add,
      show n - (i + r) + (i + r) = n by omega]
    omega
  have hbhi_2 : 2 * bhi < 3 ^ (n - (i + r)) := binary_two_mul_lt hbhi_dig hbhi_lt
  have hdec := const_block_decomp hδ hconst
  change 2 * b = 2 * blo + δ * 3 ^ i * (3 ^ r - 1) + 2 * 3 ^ (i + r) * bhi at hdec
  have h2u2_ge : 3 ^ n ≤ 2 * u ^ 2 + 1 := by
    have h1 : 2 * u ^ 2 + 2 * b + 2 = 2 * (3 ^ n * (c + 1)) := by linarith only [heq]
    have h2 : 3 ^ n ≤ 3 ^ n * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpow_split : 3 ^ n = 3 ^ (i + r) * 3 ^ (n - (i + r)) := by
    rw [← pow_add, show i + r + (n - (i + r)) = n by omega]
  have h3r_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  have hdom_eq : (3 ^ r) ^ (2 * m + 2) = 3 ^ (2 * r * (m + 1)) := by
    rw [← pow_mul]; congr 1; ring
  -- Helper closing the bound once `2 * u^2 + B = 3^(i+r) * Q` with `0 < B ≤ 2 * 3^i` and `3^(i+r)*Q ≤ 2*(c+1)*3^n`
  have close_add : ∀ B Q : ℕ, 0 < B → B ≤ 2 * 3 ^ i → 0 < Q →
      2 * u ^ 2 + B = 3 ^ (i + r) * Q → 3 ^ (i + r) * Q ≤ 2 * (c + 1) * 3 ^ n →
      3 ^ (n - i) ≤ 4 * 216 ^ (3 * m + 3) * K ^ (6 * m + 4) := by
    intro B Q hBp hBle hQp hsum hC_hi
    let g := Nat.gcd (2 * u ^ 2) B
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hBp
    have hga : g * (2 * u ^ 2 / g) = 2 * u ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hg_dvd_c : g ∣ 3 ^ (i + r) * Q := by
      rw [← hsum]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hgc : g * (3 ^ (i + r) * Q / g) = 3 ^ (i + r) * Q := Nat.mul_div_cancel' hg_dvd_c
    let a' := 2 * u ^ 2 / g
    let b' := B / g
    let c' := 3 ^ (i + r) * Q / g
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)) hg_pos
    have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hBp (Nat.gcd_dvd_right _ _)) hg_pos
    have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd (by positivity) hg_dvd_c) hg_pos
    have hab' : a' + b' = c' := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      rw [mul_add]; dsimp only [a', b', c']; rw [hga, hgb, hgc, hsum]
    have hcop' : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hrad_sq : (3 ^ r) ^ 2 * natRadical (a' * b' * c') ^ 2 ≤ 216 * c' ^ 3 := by
      rw [← pow_mul, mul_comm r 2]
      exact core_two_sq_pow3_rad hg_pos hu hBp hBle ha'_pos hb'_pos hc'_pos hga hgb hgc
        (by omega) le_rfl
    have hc'_le : c' ≤ 2 * (c + 1) * 3 ^ n := by
      have : c' ≤ g * c' := Nat.le_mul_of_pos_left c' hg_pos
      change g * c' = 3 ^ (i + r) * Q at hgc
      omega
    have hdom' : c' ^ (m + 2) ≤ (3 ^ r) ^ (2 * m + 2) := by
      rw [hdom_eq]
      exact (Nat.pow_le_pow_left hc'_le (m + 2)).trans hdom
    have hc'_bd := effective_sq_radical_cut hK (by decide : 1 ≤ 216) hNatAt
      ha'_pos hb'_pos hcop' hab' hrad_sq hdom'
    have hg_le : g ≤ 2 * 3 ^ i := (Nat.le_of_dvd hBp (Nat.gcd_dvd_right _ _)).trans hBle
    have h3n_le : 3 ^ n ≤ 2 * 3 ^ i * c' := by
      calc 3 ^ n ≤ 2 * u ^ 2 + 1 := h2u2_ge
        _ ≤ 2 * u ^ 2 + B := by omega
        _ = 3 ^ (i + r) * Q := hsum
        _ = g * c' := hgc.symm
        _ ≤ (2 * 3 ^ i) * c' := Nat.mul_le_mul_right c' hg_le
    have h3ni : 3 ^ i * 3 ^ (n - i) ≤ 3 ^ i * (2 * c') := by
      rw [← pow_add, show i + (n - i) = n by omega]
      linarith only [h3n_le]
    have hni_le : 3 ^ (n - i) ≤ 2 * c' := Nat.le_of_mul_le_mul_left h3ni (by positivity)
    calc 3 ^ (n - i) ≤ 2 * c' := hni_le
      _ ≤ 4 * c' := by omega
      _ ≤ 4 * (216 ^ (3 * m + 3) * K ^ (6 * m + 4)) := Nat.mul_le_mul_left 4 hc'_bd
      _ = 4 * 216 ^ (3 * m + 3) * K ^ (6 * m + 4) := by ring
  -- Split on `δ = 0` vs `δ = 1`
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
  · -- Case `δ = 0`: `2 * u^2 + (2 * blo + 2) = 3^(i+r) * (2 * 3^(n-i-r) * (c + 1) - 2 * bhi)`
    let B := 2 * blo + 2
    let Q := 2 * 3 ^ (n - (i + r)) * (c + 1) - 2 * bhi
    have hQp : 0 < Q := by
      dsimp [Q]
      have : 2 * 3 ^ (n - (i + r)) ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hsum : 2 * u ^ 2 + B = 3 ^ (i + r) * Q := by
      have h1 : 2 * u ^ 2 + 2 * b + 2 = 2 * (3 ^ (i + r) * 3 ^ (n - (i + r))) * (c + 1) := by
        rw [← hpow_split]; linarith only [heq]
      have h2 : 2 * b = 2 * blo + 2 * 3 ^ (i + r) * bhi := by simpa using hdec
      have h3 : 2 * bhi ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) := by
        have : 2 * 3 ^ (n - (i + r)) ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      dsimp [B, Q]
      zify [h3]
      have h1Z : (2 : ℤ) * (u : ℤ) ^ 2 + 2 * (b : ℤ) + 2 =
          2 * ((3 : ℤ) ^ (i + r) * (3 : ℤ) ^ (n - (i + r))) * ((c : ℤ) + 1) := by exact_mod_cast h1
      have h2Z : (2 : ℤ) * (b : ℤ) = 2 * (blo : ℤ) + 2 * (3 : ℤ) ^ (i + r) * (bhi : ℤ) := by
        exact_mod_cast h2
      linarith
    have hC_hi : 3 ^ (i + r) * Q ≤ 2 * (c + 1) * 3 ^ n := by
      rw [← hsum]
      have : 2 * u ^ 2 + 2 * b + 2 = 2 * (c + 1) * 3 ^ n := by linarith only [heq]
      have : blo ≤ b := Nat.mod_le b (3 ^ i)
      dsimp [B]; omega
    exact close_add B Q (by dsimp [B]; omega) (by dsimp [B]; omega) hQp hsum hC_hi
  · -- Case `δ = 1`: `2 * u^2 + (2 * blo + 2) = 3^i + 3^(i+r) * (2 * 3^(n-i-r)*(c+1) - 2*bhi - 1)`
    let Q := 2 * 3 ^ (n - (i + r)) * (c + 1) - 2 * bhi - 1
    have hQp : 0 < Q := by
      dsimp [Q]
      have : 2 * 3 ^ (n - (i + r)) ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hmain_eq : 2 * u ^ 2 + (2 * blo + 2) = 3 ^ i + 3 ^ (i + r) * Q := by
      have h1 : 2 * u ^ 2 + 2 * b + 2 = 2 * (3 ^ (i + r) * 3 ^ (n - (i + r))) * (c + 1) := by
        rw [← hpow_split]; linarith only [heq]
      have h3 : 2 * bhi + 1 ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) := by
        have : 2 * 3 ^ (n - (i + r)) ≤ 2 * 3 ^ (n - (i + r)) * (c + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hQ_sub : Q + 2 * bhi + 1 = 2 * 3 ^ (n - (i + r)) * (c + 1) := by dsimp [Q]; omega
      have hpow_ir : 3 ^ (i + r) = 3 ^ i * 3 ^ r := pow_add 3 i r
      zify [h3r_pos] at hdec ⊢
      have h1Z : (2 : ℤ) * (u : ℤ) ^ 2 + 2 * (b : ℤ) + 2 =
          2 * ((3 : ℤ) ^ (i + r) * (3 : ℤ) ^ (n - (i + r))) * ((c : ℤ) + 1) := by exact_mod_cast h1
      have hQZ : (Q : ℤ) + 2 * (bhi : ℤ) + 1 = 2 * (3 : ℤ) ^ (n - (i + r)) * ((c : ℤ) + 1) := by
        exact_mod_cast hQ_sub
      have hirZ : (3 : ℤ) ^ (i + r) = (3 : ℤ) ^ i * (3 : ℤ) ^ r := by exact_mod_cast hpow_ir
      rw [hirZ] at h1Z ⊢
      linear_combination h1Z - hdec - (3 : ℤ) ^ i * (3 : ℤ) ^ r * hQZ
    have h3i_odd : 3 ^ i % 2 = 1 := pow3_mod2 i
    rcases (show 2 * blo + 2 = 3 ^ i + 1 ∨ 2 * blo + 2 < 3 ^ i by omega) with hEq1 | hLt1
    · -- Subcase `2 * blo + 2 = 3^i + 1`: `2 * u^2 + 1 = 3^(i+r) * Q`
      have hsum : 2 * u ^ 2 + 1 = 3 ^ (i + r) * Q := by omega
      have hC_hi : 3 ^ (i + r) * Q ≤ 2 * (c + 1) * 3 ^ n := by
        have : 2 * u ^ 2 + 2 * b + 2 = 2 * (c + 1) * 3 ^ n := by linarith only [heq]
        omega
      exact close_add 1 Q (by decide) (by have : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide); omega) hQp hsum hC_hi
    · -- Subcase `2 * blo + 2 < 3^i`: `B' + 3^(i+r) * Q = 2 * u^2`
      let B' := 3 ^ i - (2 * blo + 2)
      have hB'p : 0 < B' := by dsimp [B']; omega
      have hB'le : B' ≤ 2 * 3 ^ i := by dsimp [B']; omega
      have hsum : B' + 3 ^ (i + r) * Q = 2 * u ^ 2 := by dsimp [B']; omega
      let g := Nat.gcd B' (3 ^ (i + r) * Q)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hB'p
      have hga : g * (B' / g) = B' := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgb : g * (3 ^ (i + r) * Q / g) = 3 ^ (i + r) * Q :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hg_dvd_c : g ∣ 2 * u ^ 2 := by
        rw [← hsum]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgc : g * (2 * u ^ 2 / g) = 2 * u ^ 2 := Nat.mul_div_cancel' hg_dvd_c
      let a' := B' / g
      let b' := 3 ^ (i + r) * Q / g
      let c' := 2 * u ^ 2 / g
      have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd hB'p (Nat.gcd_dvd_left _ _)) hg_pos
      have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)) hg_pos
      have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd (by positivity) hg_dvd_c) hg_pos
      have hab' : a' + b' = c' := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [mul_add]; dsimp only [a', b', c']; rw [hga, hgb, hgc, hsum]
      have hcop' : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hrad_sq : (3 ^ r) ^ 2 * natRadical (a' * b' * c') ^ 2 ≤ 216 * c' ^ 3 := by
        rw [← pow_mul, mul_comm r 2, show a' * b' * c' = c' * a' * b' by ring]
        exact core_two_sq_pow3_rad hg_pos hu hB'p hB'le hc'_pos ha'_pos hb'_pos hgc hga hgb
          le_rfl (by omega)
      have hc'_le : c' ≤ 2 * (c + 1) * 3 ^ n := by
        have h1 : c' ≤ g * c' := Nat.le_mul_of_pos_left c' hg_pos
        change g * c' = 2 * u ^ 2 at hgc
        have h2 : 2 * u ^ 2 + 2 * b + 2 = 2 * (c + 1) * 3 ^ n := by linarith only [heq]
        omega
      have hdom' : c' ^ (m + 2) ≤ (3 ^ r) ^ (2 * m + 2) := by
        rw [hdom_eq]
        exact (Nat.pow_le_pow_left hc'_le (m + 2)).trans hdom
      have hc'_bd := effective_sq_radical_cut hK (by decide : 1 ≤ 216) hNatAt
        ha'_pos hb'_pos hcop' hab' hrad_sq hdom'
      have hg_le : g ≤ 2 * 3 ^ i := (Nat.le_of_dvd hB'p (Nat.gcd_dvd_left _ _)).trans hB'le
      have h3n_le : 3 ^ n ≤ 4 * 3 ^ i * c' := by
        have hgc_pos : 1 ≤ g * c' := by nlinarith only [hg_pos, hc'_pos]
        calc 3 ^ n ≤ 2 * u ^ 2 + 1 := h2u2_ge
          _ = g * c' + 1 := by rw [hgc]
          _ ≤ 2 * (g * c') := by omega
          _ ≤ 2 * ((2 * 3 ^ i) * c') := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right c' hg_le)
          _ = 4 * 3 ^ i * c' := by ring
      have h3ni : 3 ^ i * 3 ^ (n - i) ≤ 3 ^ i * (4 * c') := by
        rw [← pow_add, show i + (n - i) = n by omega]
        linarith only [h3n_le]
      have hni_le : 3 ^ (n - i) ≤ 4 * c' := Nat.le_of_mul_le_mul_left h3ni (by positivity)
      calc 3 ^ (n - i) ≤ 4 * c' := hni_le
        _ ≤ 4 * (216 ^ (3 * m + 3) * K ^ (6 * m + 4)) := Nat.mul_le_mul_left 4 hc'_bd
        _ = 4 * 216 ^ (3 * m + 3) * K ^ (6 * m + 4) := by ring

/-- Explicit `AbcQTower` corollary for constant blocks in `R3.H2` (`c = 0`):
whenever `2 * (m + 1) * r ≥ (m + 2) * (n + 1)` (i.e. `r ≥ (1/2 + 1/(2*(m+1))) * (n + 1)`),
`3^r ≤ 3^(n - i) ≤ 4 * 216^(3 * m + 3) * (towerK (2 * m + 1))^(6 * m + 4)`. -/
theorem r3h2_const_block_tower (ht : AbcQTower) {m n u i r δ : ℕ}
    (hu : 0 < u) (hu2_lt : u ^ 2 < 3 ^ n) (hu2_ge : 3 ^ n ≤ 2 * u ^ 2 + 1)
    (hb_dig : ∀ j : ℕ, (3 ^ n - 1 - u ^ 2) / 3 ^ j % 3 ≤ 1)
    (hir : i + r ≤ n) (hδ : δ ≤ 1)
    (hconst : ∀ j, i ≤ j → j < i + r → (3 ^ n - 1 - u ^ 2) / 3 ^ j % 3 = δ)
    (hr_ge : (m + 2) * (n + 1) ≤ 2 * r * (m + 1)) :
    3 ^ r ≤ 4 * 216 ^ (3 * m + 3) * (towerK (2 * m + 1)) ^ (6 * m + 4) := by
  let b := 3 ^ n - 1 - u ^ 2
  have heq : u ^ 2 + b + 1 = 3 ^ n * (0 + 1) := by dsimp [b]; omega
  have hb2 : 2 * b < 3 ^ n := by dsimp [b]; omega
  have h2T : 2 * (0 + 1) * 3 ^ n ≤ 3 ^ (n + 1) := by rw [pow_succ]; omega
  have hdom : (2 * (0 + 1) * 3 ^ n) ^ (m + 2) ≤ 3 ^ (2 * r * (m + 1)) := by
    calc (2 * (0 + 1) * 3 ^ n) ^ (m + 2)
        ≤ (3 ^ (n + 1)) ^ (m + 2) := Nat.pow_le_pow_left h2T (m + 2)
      _ = 3 ^ ((m + 2) * (n + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 3 ^ (2 * r * (m + 1)) := Nat.pow_le_pow_right (by decide) hr_ge
  have hbd := r3_even_const_block_bound (towerK_pos (2 * m + 1))
    (natAt_of_tower ht (by omega)) hu heq hb2 hb_dig hir hδ hconst hdom
  exact (Nat.pow_le_pow_right (by decide) (by omega : r ≤ n - i)).trans hbd

private theorem primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hf : Nat.Primrec (fun _ : ℕ => 1) := Primrec.nat_iff.mp (Primrec.const 1)
  have hg : Nat.Primrec (fun x : ℕ => (Nat.unpair (Nat.unpair x).2).2 * (Nat.unpair x).1) :=
    Primrec.nat_iff.mp
      (Primrec.nat_mul.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.fst.comp Primrec.unpair))
  have hprec := Primrec.nat_iff.mpr (Nat.Primrec.prec hf hg)
  refine (hprec.comp Primrec.encode).of_eq fun p => ?_
  rcases p with ⟨a, b⟩
  change (Nat.unpaired fun z n => Nat.rec (motive := fun _ => ℕ) 1
      (fun y IH => (Nat.unpair (Nat.unpair (Nat.pair z (Nat.pair y IH))).2).2 *
        (Nat.unpair (Nat.pair z (Nat.pair y IH))).1) n)
    (Nat.pair a b) = a ^ b
  rw [Nat.unpaired, Nat.unpair_pair]
  induction b with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.unpair_pair, pow_succ] at ih ⊢
    rw [ih]

/-- Explicit `AbcQEff` packaging: given `AbcQEff`, there exists a computable threshold
function `B : ℕ → ℕ` such that for every `m` and every `R3.H2`/`R3.H3` witness with
`(2 * (c + 1) * 3^n)^(m + 2) ≤ 3^(2 * r * (m + 1))`, we have `3^(n - i) ≤ B m`. -/
theorem r3_even_const_block_eff (heff : AbcQEff) :
    ∃ B : ℕ → ℕ, Computable B ∧
      ∀ m n u b c i r δ : ℕ,
        0 < u → u ^ 2 + b + 1 = 3 ^ n * (c + 1) → 2 * b < 3 ^ n →
        (∀ j : ℕ, b / 3 ^ j % 3 ≤ 1) →
        i + r ≤ n → δ ≤ 1 →
        (∀ j, i ≤ j → j < i + r → b / 3 ^ j % 3 = δ) →
        (2 * (c + 1) * 3 ^ n) ^ (m + 2) ≤ 3 ^ (2 * r * (m + 1)) →
        3 ^ (n - i) ≤ B m := by
  obtain ⟨K, hK_comp, hK_nat⟩ := heff
  let K' : ℕ → ℕ := fun m => K (4 * m + 1) + 1
  let B : ℕ → ℕ := fun m => 4 * 216 ^ (3 * m + 3) * (K' m) ^ (6 * m + 4)
  refine ⟨B, ?_, ?_⟩
  · -- Computability of `B` from `Computable K`
    have hadd : Computable (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.to_comp
    have hmul : Computable (fun p : ℕ × ℕ => p.1 * p.2) := Primrec.nat_mul.to_comp
    have hpow : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) := primrec_pow.to_comp
    have h4m1 : Computable (fun m : ℕ => 4 * m + 1) :=
      hadd.comp ((hmul.comp ((Computable.const 4).pair Computable.id)).pair (Computable.const 1))
    have hK' : Computable K' :=
      hadd.comp ((hK_comp.comp h4m1).pair (Computable.const 1))
    have h3m3 : Computable (fun m : ℕ => 3 * m + 3) :=
      hadd.comp ((hmul.comp ((Computable.const 3).pair Computable.id)).pair (Computable.const 3))
    have h6m4 : Computable (fun m : ℕ => 6 * m + 4) :=
      hadd.comp ((hmul.comp ((Computable.const 6).pair Computable.id)).pair (Computable.const 4))
    have hp1 : Computable (fun m : ℕ => 216 ^ (3 * m + 3)) :=
      hpow.comp ((Computable.const 216).pair h3m3)
    have hp2 : Computable (fun m : ℕ => (K' m) ^ (6 * m + 4)) :=
      hpow.comp (hK'.pair h6m4)
    exact hmul.comp ((hmul.comp ((Computable.const 4).pair hp1)).pair hp2)
  · intro m n u b c i r δ hu heq hb2 hb_dig hir hδ hconst hdom
    have hNatAt0 := natAt_of_eff hK_nat (m := 2 * m + 1) (by omega)
    have hidx : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
    rw [hidx] at hNatAt0
    have hNatAt : NatAt (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) (K' m : ℝ) := by
      intro a b' c' ha hb hcop hab
      have h0 := hNatAt0 a b' c' ha hb hcop hab
      have hle : (K (4 * m + 1) : ℝ) ≤ (K' m : ℝ) := by dsimp [K']; push_cast; linarith
      exact h0.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    exact r3_even_const_block_bound (by dsimp [K']; omega) hNatAt
      hu heq hb2 hb_dig hir hδ hconst hdom

end EffectiveA402459
