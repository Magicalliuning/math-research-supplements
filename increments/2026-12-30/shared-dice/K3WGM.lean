import CycleFive

/-!
Weighted geometric mean dominance for `K₃ + m K₂` (`m = k + 1 ≥ 2`, `n = 5 + 2k ≥ 7`).
Proves:
- `pairBias_gt_half`: at any balanced root `r ∈ (0, 1)` for `m ≥ 1`, `1/2 < pairBias r`.
- `k3_log_le`: tangent-line log inequality for `H₃(x₀,x₁,x₂) = x₀x₁x₂` and
  `T₃(x₀,x₁,x₂) = (1-x₀)(1-x₁)(1-x₂) + x₀(1-x₁)(1-x₂) + x₁(1-x₀)(1-x₂) + x₂(1-x₀)(1-x₁)`.
- `wgm_dom_floorPay_le`: if `H' = a * x₀ * x₁ * x₂` and `T' = (1-a) * triT x₀ x₁ x₂`
  satisfy `H ≤ H'` and `H * T ≤ H' * T'`, then `min (b^k * H) ((1-b)^k * T) ≤ w_m`.
- `mul_le_188_lt`: if `H * T ≤ 188 / 10000`, then `min (b^k * H) ((1-b)^k * T) < w_m`.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.K3WGM

open Seven BinaryReduction CycleFive

noncomputable section

/-- Tail probability of an all-AND triangle `K₃` with edge biases `x₀, x₁, x₂`. -/
def triT (x0 x1 x2 : ℝ) : ℝ :=
  1 - x0 * x1 - x0 * x2 - x1 * x2 + 2 * x0 * x1 * x2

lemma triT_eq_sum (x0 x1 x2 : ℝ) :
    triT x0 x1 x2 =
      (1 - x0) * (1 - x1) * (1 - x2) +
      x0 * (1 - x1) * (1 - x2) +
      x1 * (1 - x0) * (1 - x2) +
      x2 * (1 - x0) * (1 - x1) := by
  unfold triT; ring

lemma triT_eq_alt (x0 x1 x2 : ℝ) :
    triT x0 x1 x2 = (1 - x1) * (1 - x2) + x1 * (1 - x2) * (1 - x0) + (1 - x1) * x2 * (1 - x0) := by
  unfold triT; ring

lemma triT_nonneg {x0 x1 x2 : ℝ} (h0 : x0 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ triT x0 x1 x2 := by
  rw [triT_eq_sum]
  have a0 : 0 ≤ 1 - x0 := sub_nonneg.mpr h0.2
  have a1 : 0 ≤ 1 - x1 := sub_nonneg.mpr h1.2
  have a2 : 0 ≤ 1 - x2 := sub_nonneg.mpr h2.2
  have b0 := h0.1; have b1 := h1.1; have b2 := h2.1
  positivity

/-- AM-GM bound reducing `triT x₀ x₁ x₂` to the symmetric triangle `(1-x)²(1+2x)`. -/
lemma triT_le_sym {x0 x1 x2 : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    triT x0 x1 x2 ≤ (1 - (x0 * x1 * x2) ^ ((1 : ℝ) / 3)) ^ 2 * (1 + 2 * (x0 * x1 * x2) ^ ((1 : ℝ) / 3)) := by
  set x : ℝ := (x0 * x1 * x2) ^ ((1 : ℝ) / 3)
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx3 : x ^ 3 = x0 * x1 * x2 := by
    rw [show x ^ 3 = ((x0 * x1 * x2) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hprod : (x0 * x1) * (x0 * x2) * (x1 * x2) = (x ^ 2) ^ 3 := by
    calc (x0 * x1) * (x0 * x2) * (x1 * x2) = (x0 * x1 * x2) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [hx3]
      _ = (x ^ 2) ^ 3 := by ring
  have ham : 3 * x ^ 2 ≤ x0 * x1 + x0 * x2 + x1 * x2 := by
    have h := Real.geom_mean_le_arith_mean3_weighted
      (w₁ := (1 : ℝ) / 3) (w₂ := (1 : ℝ) / 3) (w₃ := (1 : ℝ) / 3)
      (p₁ := x0 * x1) (p₂ := x0 * x2) (p₃ := x1 * x2)
      (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by positivity) (by norm_num)
    have hlhs : (x0 * x1) ^ ((1 : ℝ) / 3) * (x0 * x2) ^ ((1 : ℝ) / 3) * (x1 * x2) ^ ((1 : ℝ) / 3) = x ^ 2 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), hprod]
      rw [show ((x ^ 2) ^ 3) ^ ((1 : ℝ) / 3) = ((x ^ 2) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) by norm_cast]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs] at h
    linarith
  have heq : (1 - x) ^ 2 * (1 + 2 * x) = 1 - 3 * x ^ 2 + 2 * x ^ 3 := by ring
  rw [heq, triT, hx3]
  linarith

private lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

/-- Every balanced root `r ∈ (0, 1)` satisfies `1/2 < pairBias r`. -/
lemma pairBias_gt_half {m : ℕ} (_hm : 0 < m) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hb : headScore m r (pairBias r) = tailScore m r (pairBias r)) :
    (1 : ℝ) / 2 < pairBias r := by
  by_contra! hle
  have hqr := bias_range hr
  have hr_small : r < 641 / 1000 := by
    unfold pairBias at hle
    have hpos : 0 < 1 + r := by linarith [hr.1]
    have hq : 4 * r ^ 2 - r - 1 ≤ 0 := by
      have := (div_le_iff₀ hpos).mp hle
      linarith
    by_contra! hge
    nlinarith [sq_nonneg (r - 641 / 1000)]
  have h1q : pairBias r ≤ 1 - pairBias r := by linarith
  have hpow : (pairBias r) ^ m ≤ (1 - pairBias r) ^ m :=
    pow_le_pow_left₀ hqr.1.le h1q m
  have htri : r ^ 3 < (1 - r) ^ 2 * (1 + 2 * r) := by
    have hdiff : (1 - r) ^ 2 * (1 + 2 * r) - r ^ 3 = 1 - 3 * r ^ 2 + r ^ 3 := by ring
    have hmono : 0 < 1 - 3 * r ^ 2 + r ^ 3 := by
      have hd : (1 - 3 * r ^ 2 + r ^ 3) - (1 - 3 * (641 / 1000 : ℝ) ^ 2 + (641 / 1000 : ℝ) ^ 3) =
          (641 / 1000 - r) * (3 * (r + 641 / 1000) - (r ^ 2 + r * (641 / 1000) + (641 / 1000) ^ 2)) := by ring
      have hp1 : 0 < 641 / 1000 - r := by linarith
      have hp2 : 0 < 3 * (r + 641 / 1000) - (r ^ 2 + r * (641 / 1000) + (641 / 1000) ^ 2) := by
        nlinarith [hr.1, hr_small]
      have hval : (0 : ℝ) < 1 - 3 * (641 / 1000 : ℝ) ^ 2 + (641 / 1000 : ℝ) ^ 3 := by norm_num
      nlinarith [mul_pos hp1 hp2]
    linarith
  have hlt : headScore m r (pairBias r) < tailScore m r (pairBias r) := by
    unfold headScore tailScore
    calc r ^ 3 * (pairBias r) ^ m
        < ((1 - r) ^ 2 * (1 + 2 * r)) * (pairBias r) ^ m :=
          mul_lt_mul_of_pos_right htri (pow_pos hqr.1 m)
      _ ≤ ((1 - r) ^ 2 * (1 + 2 * r)) * (1 - pairBias r) ^ m :=
          mul_le_mul_of_nonneg_left hpow (by have := hr.1; have := hr.2; positivity)
  exact hlt.ne hb

/-- Exact tangent-line KL bound for the pair bias: `q log(u/q) + (1-q) log((1-u)/(1-q)) ≤ 0`. -/
lemma pair_log_le {q u : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    q * Real.log (u / q) + (1 - q) * Real.log ((1 - u) / (1 - q)) ≤ 0 := by
  have h1 := log_step hu.1 hq.1
  have h2 := log_step (sub_pos.mpr hu.2) (sub_pos.mpr hq.2)
  rw [Real.log_div hu.1.ne' hq.1.ne', Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hq.2).ne']
  have hq0 := hq.1; have hq1 := sub_pos.mpr hq.2
  have s1 : q * (Real.log u - Real.log q) ≤ u - q := by
    calc q * (Real.log u - Real.log q) ≤ q * ((u - q) / q) := mul_le_mul_of_nonneg_left h1 hq0.le
      _ = u - q := by field_simp
  have s2 : (1 - q) * (Real.log (1 - u) - Real.log (1 - q)) ≤ q - u := by
    calc (1 - q) * (Real.log (1 - u) - Real.log (1 - q))
        ≤ (1 - q) * (((1 - u) - (1 - q)) / (1 - q)) := mul_le_mul_of_nonneg_left h2 hq1.le
      _ = q - u := by field_simp; ring
  linarith

/-- Weighted log upper bound for `K₃` at the exact `pairBias r` weight. -/
lemma k3_log_le {r x0 x1 x2 : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hHp : 0 < x0 * x1 * x2) (hTp : 0 < triT x0 x1 x2) :
    let q := pairBias r
    q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log (triT x0 x1 x2) ≤
      q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) := by
  intro q
  have hqr : q ∈ Set.Ioo (0 : ℝ) 1 := bias_range hr
  set x : ℝ := (x0 * x1 * x2) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hHp _
  have hx3 : x ^ 3 = x0 * x1 * x2 := by
    rw [show x ^ 3 = ((x0 * x1 * x2) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hHp.le]
    norm_num
  have hx_lt1 : x < 1 := by
    by_contra! hge
    have hx1 : x = 1 := le_antisymm (by
      have hp1 : x0 * x1 * x2 ≤ 1 := by
        have h01 : x0 * x1 ≤ 1 := by nlinarith [h0.1, h0.2, h1.1, h1.2]
        nlinarith [mul_nonneg h0.1 h1.1, h2.1, h2.2]
      calc x = (x0 * x1 * x2) ^ ((1 : ℝ) / 3) := rfl
        _ ≤ (1 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hHp.le hp1 (by norm_num)
        _ = 1 := by norm_num) hge
    have hle := triT_le_sym h0.1 h1.1 h2.1
    rw [show (x0 * x1 * x2) ^ ((1 : ℝ) / 3) = x from rfl, hx1] at hle
    norm_num at hle
    linarith
  have hT_le := triT_le_sym h0.1 h1.1 h2.1
  have hlogT : Real.log (triT x0 x1 x2) ≤ Real.log ((1 - x) ^ 2 * (1 + 2 * x)) :=
    Real.log_le_log hTp hT_le
  have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
  have h12x : 0 < 1 + 2 * x := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h12r : 0 < 1 + 2 * r := by linarith [hr.1]
  have hlog_lhs : Real.log (x0 * x1 * x2) = 3 * Real.log x := by
    rw [← hx3, Real.log_pow]; ring
  have hlog_rhs : Real.log (r ^ 3) = 3 * Real.log r := by
    rw [Real.log_pow]; ring
  have hlog_t : Real.log ((1 - x) ^ 2 * (1 + 2 * x)) = 2 * Real.log (1 - x) + Real.log (1 + 2 * x) := by
    rw [Real.log_mul (pow_ne_zero 2 h1x.ne') h12x.ne', Real.log_pow]; ring
  have hlog_tr : Real.log ((1 - r) ^ 2 * (1 + 2 * r)) = 2 * Real.log (1 - r) + Real.log (1 + 2 * r) := by
    rw [Real.log_mul (pow_ne_zero 2 h1r.ne') h12r.ne', Real.log_pow]; ring
  have hstep1 := log_step hx_pos hr.1
  have hstep2 := log_step h1x h1r
  have hstep3 := log_step h12x h12r
  have hlin : 3 * q * ((x - r) / r) + 2 * (1 - q) * (((1 - x) - (1 - r)) / (1 - r)) +
      (1 - q) * (((1 + 2 * x) - (1 + 2 * r)) / (1 + 2 * r)) = 0 := by
    have hqdef : q = 2 * r ^ 2 / (1 + r) := rfl
    rw [hqdef]
    have hr0 := hr.1.ne'
    have h1rn := h1r.ne'
    have h12rn := h12r.ne'
    have hpr : 1 + r ≠ 0 := by linarith [hr.1]
    field_simp
    ring
  have hq0 := hqr.1.le
  have hq1 := (sub_pos.mpr hqr.2).le
  calc q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log (triT x0 x1 x2)
      ≤ q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log ((1 - x) ^ 2 * (1 + 2 * x)) := by
        nlinarith
    _ = q * (3 * Real.log x) + (1 - q) * (2 * Real.log (1 - x) + Real.log (1 + 2 * x)) := by
        rw [hlog_lhs, hlog_t]
    _ ≤ q * (3 * Real.log r) + (1 - q) * (2 * Real.log (1 - r) + Real.log (1 + 2 * r)) := by
        have d1 : 3 * q * (Real.log x - Real.log r) ≤ 3 * q * ((x - r) / r) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
        have d2 : 2 * (1 - q) * (Real.log (1 - x) - Real.log (1 - r)) ≤
            2 * (1 - q) * (((1 - x) - (1 - r)) / (1 - r)) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
        have d3 : (1 - q) * (Real.log (1 + 2 * x) - Real.log (1 + 2 * r)) ≤
            (1 - q) * (((1 + 2 * x) - (1 + 2 * r)) / (1 + 2 * r)) :=
          mul_le_mul_of_nonneg_left hstep3 hq1
        linarith
    _ = q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) := by
        rw [hlog_rhs, hlog_tr]

/-- Direct product bound: any 5-player `(H, T)` with `H * T ≤ 188 / 10000` is strictly below `w_m`. -/
theorem mul_le_188_lt {m k : ℕ} (hmk : m = k + 1) {w H T : ℝ} {b : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hprod : H * T ≤ 188 / 10000) :
    min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) < w := by
  have hw_ge : (2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ m ≤ w := hw.2 (sharp_const_mem m)
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_ge
  have hsq : min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ^ 2 ≤ ((1 : ℝ) / 4) ^ k * (H * T) := by
    have h1 := mul_le_mul (min_le_left ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T))
      (min_le_right ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T))
      (le_min (mul_nonneg (pow_nonneg b.property.1 k) hH)
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr b.property.2) k) hT))
      (mul_nonneg (pow_nonneg b.property.1 k) hH)
    have hbp : (b : ℝ) * (1 - (b : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((b : ℝ) - 1 / 2)]
    have hbp_k : ((b : ℝ) * (1 - (b : ℝ))) ^ k ≤ ((1 : ℝ) / 4) ^ k :=
      pow_le_pow_left₀ (mul_nonneg b.property.1 (sub_nonneg.mpr b.property.2)) hbp k
    calc min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ^ 2
        = min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) * min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) := sq _
      _ ≤ ((b : ℝ) ^ k * H) * ((1 - (b : ℝ)) ^ k * T) := h1
      _ = ((b : ℝ) * (1 - (b : ℝ))) ^ k * (H * T) := by rw [mul_pow]; ring
      _ ≤ ((1 : ℝ) / 4) ^ k * (H * T) := mul_le_mul_of_nonneg_right hbp_k (mul_nonneg hH hT)
  have hlt_sq : ((1 : ℝ) / 4) ^ k * (188 / 10000 : ℝ) < ((2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ m) ^ 2 := by
    have hrhs : ((2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ m) ^ 2 =
        ((1 : ℝ) / 4) ^ k * (((2197 : ℝ) / 8000) ^ 2 / 4) := by
      rw [hmk, pow_succ]
      have h1 : (((1 : ℝ) / 2) ^ k) ^ 2 = ((1 : ℝ) / 4) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      calc ((2197 : ℝ) / 8000 * (((1 : ℝ) / 2) ^ k * (1 / 2))) ^ 2
          = (((1 : ℝ) / 2) ^ k) ^ 2 * (((2197 : ℝ) / 8000) ^ 2 / 4) := by ring
        _ = ((1 : ℝ) / 4) ^ k * (((2197 : ℝ) / 8000) ^ 2 / 4) := by rw [h1]
    rw [hrhs]
    exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  have htot : min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ^ 2 < w ^ 2 := by
    calc min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ^ 2
        ≤ ((1 : ℝ) / 4) ^ k * (H * T) := hsq
      _ ≤ ((1 : ℝ) / 4) ^ k * (188 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ < ((2197 : ℝ) / 8000 * ((1 : ℝ) / 2) ^ m) ^ 2 := hlt_sq
      _ ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) hw_ge 2
  nlinarith [le_min (mul_nonneg (pow_nonneg b.property.1 k) hH)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr b.property.2) k) hT)]

/-- Master weighted-geometric-mean dominance theorem:
for any `m = k + 1 ≥ 2`, if `(H, T)` is dominated by a `K₃ + K₂` profile `(a * x₀x₁x₂, (1-a) * triT x₀x₁x₂)`
in the sense `H ≤ H'` and `H * T ≤ H' * T'`, then `min (b^k * H) ((1-b)^k * T) ≤ w_m`. -/
theorem wgm_dom_floorPay_le {m k : ℕ} (hmk : m = k + 1) (hm : 0 < m)
    {w H T a x0 x1 x2 : ℝ} {b : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hdomH : H ≤ a * (x0 * x1 * x2))
    (hdomHT : H * T ≤ (a * (x0 * x1 * x2)) * ((1 - a) * triT x0 x1 x2)) :
    min ((b : ℝ) ^ k * H) ((1 - (b : ℝ)) ^ k * T) ≤ w := by
  obtain ⟨r, hr, hbal⟩ := balanced_root m hm
  set q := pairBias r
  have hqr : q ∈ Set.Ioo (0 : ℝ) 1 := bias_range hr
  have hq_half : (1 : ℝ) / 2 < q := pairBias_gt_half hm hr hbal
  have hw_eq : w = headScore m r q := by
    have hmem : headScore m r q ∈ groupPairsValues m := by
      refine ⟨1 - r, ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩, q, Set.Ioo_subset_Icc_self hqr, ?_⟩
      rw [show 1 - (1 - r) = r by ring, show 3 * (1 - r) ^ 2 - 2 * (1 - r) ^ 3 = (1 - r) ^ 2 * (1 + 2 * r) by ring]
      change headScore m r q = min (headScore m r q) (tailScore m r q)
      rw [hbal, min_self]
    refine le_antisymm ?_ (hw.2 hmem)
    obtain ⟨a', ha', p', hp', hwe⟩ := hw.1
    rw [hwe]
    have hd := balanced_dominates hm hr rfl hbal
      (x := 1 - a') ⟨sub_nonneg.mpr ha'.2, sub_le_self _ ha'.1⟩ hp'
    unfold headScore tailScore at hd
    rw [show (1 - (1 - a')) ^ 2 * (1 + 2 * (1 - a')) = 3 * a' ^ 2 - 2 * a' ^ 3 by ring] at hd
    exact hd
  have hw_pos : 0 < w := by rw [hw_eq]; unfold headScore; have := hr.1; have := hqr.1; positivity
  by_contra! hgt
  have hH_gt : w < (b : ℝ) ^ k * H := hgt.trans_le (min_le_left _ _)
  have hT_gt : w < (1 - (b : ℝ)) ^ k * T := hgt.trans_le (min_le_right _ _)
  have hH_pos : 0 < H := by
    by_contra! hle; have h0' : H = 0 := le_antisymm hle hH; rw [h0', mul_zero] at hH_gt; linarith
  have hT_pos : 0 < T := by
    by_contra! hle; have h0' : T = 0 := le_antisymm hle hT; rw [h0', mul_zero] at hT_gt; linarith
  have hHT_pos : 0 < H * T := mul_pos hH_pos hT_pos
  have hH'_pos : 0 < a * (x0 * x1 * x2) := hH_pos.trans_le hdomH
  have hHT'_pos : 0 < (a * (x0 * x1 * x2)) * ((1 - a) * triT x0 x1 x2) := hHT_pos.trans_le hdomHT
  have hT'_pos : 0 < (1 - a) * triT x0 x1 x2 := pos_of_mul_pos_right hHT'_pos hH'_pos.le
  have ha_pos : 0 < a := pos_of_mul_pos_left hH'_pos (by have := h0.1; have := h1.1; have := h2.1; positivity)
  have h1a_pos : 0 < 1 - a := pos_of_mul_pos_left hT'_pos (triT_nonneg h0 h1 h2)
  have hK3H_pos : 0 < x0 * x1 * x2 := pos_of_mul_pos_right hH'_pos ha_pos.le
  have hK3T_pos : 0 < triT x0 x1 x2 := pos_of_mul_pos_right hT'_pos h1a_pos.le
  have hb_log_le : q * (k * Real.log (b : ℝ)) + (1 - q) * (k * Real.log (1 - (b : ℝ))) ≤
      q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q)) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hb_pos : 0 < (b : ℝ) := by
        by_contra! hle; have hb0 : (b : ℝ) = 0 := le_antisymm hle b.property.1
        rw [hb0, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt; linarith
      have h1b_pos : 0 < 1 - (b : ℝ) := by
        by_contra! hle; have hb1 : 1 - (b : ℝ) = 0 := le_antisymm hle (sub_nonneg.mpr b.property.2)
        rw [hb1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt; linarith
      have hpl := pair_log_le hqr ⟨hb_pos, by linarith⟩
      rw [Real.log_div hb_pos.ne' hqr.1.ne', Real.log_div h1b_pos.ne' (sub_pos.mpr hqr.2).ne'] at hpl
      have hm := mul_le_mul_of_nonneg_left hpl (Nat.cast_nonneg (k' + 1))
      linarith
  have hlog_H : Real.log ((b : ℝ) ^ k * H) > Real.log w := Real.log_lt_log hw_pos hH_gt
  have hlog_T : Real.log ((1 - (b : ℝ)) ^ k * T) > Real.log w := Real.log_lt_log hw_pos hT_gt
  have hlog_bH : Real.log ((b : ℝ) ^ k * H) = k * Real.log (b : ℝ) + Real.log H := by
    cases k with
    | zero => simp
    | succ k' =>
      have hb_pos : 0 < (b : ℝ) := by
        by_contra! hle; rw [le_antisymm hle b.property.1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt; linarith
      rw [Real.log_mul (pow_ne_zero _ hb_pos.ne') hH_pos.ne', Real.log_pow]
  have hlog_bT : Real.log ((1 - (b : ℝ)) ^ k * T) = k * Real.log (1 - (b : ℝ)) + Real.log T := by
    cases k with
    | zero => simp
    | succ k' =>
      have h1b_pos : 0 < 1 - (b : ℝ) := by
        by_contra! hle
        rw [le_antisymm hle (sub_nonneg.mpr b.property.2), zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt
        linarith
      rw [Real.log_mul (pow_ne_zero _ h1b_pos.ne') hT_pos.ne', Real.log_pow]
  have hlhs_gt : Real.log w < q * (k * Real.log (b : ℝ) + Real.log H) +
      (1 - q) * (k * Real.log (1 - (b : ℝ)) + Real.log T) := by
    rw [← hlog_bH, ← hlog_bT]
    have hq0 := hqr.1; have hq1 := sub_pos.mpr hqr.2
    nlinarith
  have hHT_log : q * Real.log H + (1 - q) * Real.log T ≤
      q * Real.log (a * (x0 * x1 * x2)) + (1 - q) * Real.log ((1 - a) * triT x0 x1 x2) := by
    have heq1 : q * Real.log H + (1 - q) * Real.log T =
        (1 - q) * Real.log (H * T) + (2 * q - 1) * Real.log H := by
      rw [Real.log_mul hH_pos.ne' hT_pos.ne']; ring
    have heq2 : q * Real.log (a * (x0 * x1 * x2)) + (1 - q) * Real.log ((1 - a) * triT x0 x1 x2) =
        (1 - q) * Real.log ((a * (x0 * x1 * x2)) * ((1 - a) * triT x0 x1 x2)) +
        (2 * q - 1) * Real.log (a * (x0 * x1 * x2)) := by
      rw [Real.log_mul hH'_pos.ne' hT'_pos.ne']; ring
    rw [heq1, heq2]
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hHT_pos hdomHT) (sub_pos.mpr hqr.2).le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hH_pos hdomH) (by linarith : 0 ≤ 2 * q - 1)
    linarith
  have ha_log := pair_log_le hqr ⟨ha_pos, by linarith⟩
  rw [Real.log_div ha_pos.ne' hqr.1.ne', Real.log_div h1a_pos.ne' (sub_pos.mpr hqr.2).ne'] at ha_log
  have hk3 := k3_log_le hr h0 h1 h2 hK3H_pos hK3T_pos
  have hlog_w : Real.log w =
      q * (Real.log (r ^ 3) + m * Real.log q) +
      (1 - q) * (Real.log ((1 - r) ^ 2 * (1 + 2 * r)) + m * Real.log (1 - q)) := by
    have h1' : Real.log w = Real.log (headScore m r q) := by rw [hw_eq]
    have h2' : Real.log w = Real.log (tailScore m r q) := by rw [hw_eq, hbal]
    have hq_ne := hqr.1.ne'; have h1q_ne := (sub_pos.mpr hqr.2).ne'
    have hr_ne := hr.1.ne'; have h1r_ne := (sub_pos.mpr hr.2).ne'
    have h12r_ne : (1 + 2 * r) ≠ 0 := by linarith [hr.1]
    unfold headScore at h1'
    unfold tailScore at h2'
    rw [Real.log_mul (pow_ne_zero 3 hr_ne) (pow_ne_zero m hq_ne), Real.log_pow q m] at h1'
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 h1r_ne) h12r_ne) (pow_ne_zero m h1q_ne), Real.log_pow (1 - q) m] at h2'
    calc Real.log w = q * Real.log w + (1 - q) * Real.log w := by ring
      _ = q * (Real.log (r ^ 3) + m * Real.log q) +
          (1 - q) * (Real.log ((1 - r) ^ 2 * (1 + 2 * r)) + m * Real.log (1 - q)) :=
            congrArg₂ (· + ·) (by rw [h1']) (by rw [h2'])
  have hsplit_a : q * Real.log (a * (x0 * x1 * x2)) + (1 - q) * Real.log ((1 - a) * triT x0 x1 x2) =
      (q * Real.log a + (1 - q) * Real.log (1 - a)) +
      (q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log (triT x0 x1 x2)) := by
    rw [Real.log_mul ha_pos.ne' hK3H_pos.ne', Real.log_mul h1a_pos.ne' hK3T_pos.ne']; ring
  have hk3' : q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log (triT x0 x1 x2) ≤
      q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) := hk3
  have hmc : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hmk
  have hlog_w' : Real.log w =
      q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) +
      (q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q))) +
      (q * Real.log q + (1 - q) * Real.log (1 - q)) := by
    rw [hlog_w, hmc]; ring
  have hcombine : q * (k * Real.log (b : ℝ) + Real.log H) +
      (1 - q) * (k * Real.log (1 - (b : ℝ)) + Real.log T) ≤ Real.log w := by
    have hstepA : q * Real.log a + (1 - q) * Real.log (1 - a) ≤
        q * Real.log q + (1 - q) * Real.log (1 - q) := by linarith only [ha_log]
    rw [hlog_w']
    linarith only [hb_log_le, hHT_log, hsplit_a, hk3', hstepA]
  linarith only [hlhs_gt, hcombine]

end
end OMA.S_matching_pennies_pairwise_shared_dice.K3WGM
