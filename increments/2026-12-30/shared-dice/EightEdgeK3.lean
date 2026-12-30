import SevenEdgeK3

/-!
# Round 4 Core Barriers (`K₃ + 2 K₂`, ALL odd `n = 7 + 2k ≥ 7`, `m = k + 2 ≥ 2`)

Proves for ALL `m = k + 2 ≥ 2`:
- `mul_le_4832_lt`: if `H * T ≤ 4832 / 1000000`, then `min (u^k * H) ((1-u)^k * T) < w_m`.
- `wgm2_dom_floorPay_le` / `wgm2_dom_floorPay_le_swap`: `K₃ + 2 K₂` strict dominance.
- `wgm2_secant_floorPay_le` / `wgm2_secant_floorPay_le_swap`: `K₃ + 2 K₂` No-`p_hi` secant dominance.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdgeK3

open Seven BinaryReduction CycleFive K3WGM SixEdge SevenEdgeK3

noncomputable section

/-- Universal all-odd 7-player product barrier: for EVERY `m = k + 2 ≥ 2`,
`H * T ≤ 4832 / 1000000` forces `min (u^k * H) ((1-u)^k * T) < w_m`. -/
theorem mul_le_4832_lt {m k : ℕ} (hmk : m = k + 2) {w H T : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hHT : H * T ≤ 4832 / 1000000) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) < w := by
  have hmem : min ((1 - (3473 / 10000 : ℝ)) ^ 3 * (1 / 2 : ℝ) ^ m)
      ((3 * (3473 / 10000 : ℝ) ^ 2 - 2 * (3473 / 10000 : ℝ) ^ 3) * (1 - 1 / 2 : ℝ) ^ m) ∈
      groupPairsValues m :=
    ⟨3473 / 10000, by norm_num, 1 / 2, by norm_num, rfl⟩
  have hw_ge : (6527 / 10000 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m ≤ w := by
    refine le_trans ?_ (hw.2 hmem)
    rw [le_min_iff]
    constructor
    · norm_num
    · have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpow
  have hu_pq : (u : ℝ) * (1 - (u : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((u : ℝ) - 1 / 2)]
  have hu_nn : 0 ≤ (u : ℝ) * (1 - (u : ℝ)) := mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)
  have hmin_sq : (min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)) ^ 2 ≤ (1 / 4 : ℝ) ^ k * (H * T) := by
    have h1 := min_le_left ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)
    have h2 := min_le_right ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)
    have hm_nn : 0 ≤ min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) :=
      le_min (mul_nonneg (pow_nonneg u.property.1 k) hH)
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr u.property.2) k) hT)
    calc (min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)) ^ 2
        = min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) *
          min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) := sq _
      _ ≤ ((u : ℝ) ^ k * H) * ((1 - (u : ℝ)) ^ k * T) := mul_le_mul h1 h2 hm_nn (hm_nn.trans h1)
      _ = ((u : ℝ) * (1 - (u : ℝ))) ^ k * (H * T) := by rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) ^ k * (H * T) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu_nn hu_pq k) (mul_nonneg hH hT)
  have hstrict : (1 / 4 : ℝ) ^ k * (4832 / 1000000 : ℝ) <
      ((6527 / 10000 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [hmk, mul_pow,
        show ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 = (1 / 4 : ℝ) ^ (k + 2) by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        pow_add (1 / 4 : ℝ) k 2]
    have h4pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have hnum : (4832 / 1000000 : ℝ) < ((6527 / 10000 : ℝ) ^ 3) ^ 2 * (1 / 4 : ℝ) ^ 2 := by norm_num
    nlinarith
  have hw_nn : 0 ≤ w := le_trans (by positivity) hw_ge
  have hsq_lt : (min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)) ^ 2 < w ^ 2 := by
    calc (min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T)) ^ 2
        ≤ (1 / 4 : ℝ) ^ k * (H * T) := hmin_sq
      _ ≤ (1 / 4 : ℝ) ^ k * (4832 / 1000000) := mul_le_mul_of_nonneg_left hHT (by positivity)
      _ < ((6527 / 10000 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m) ^ 2 := hstrict
      _ ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) hw_ge 2
  nlinarith [le_min (mul_nonneg (pow_nonneg u.property.1 k) hH)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr u.property.2) k) hT)]

/-- Core weighted-log dominance engine for `K₃ + 2 K₂` (`m = k + 2 ≥ 2`):
works identically for strict (`H ≤ H'`) and secant (`T' ≤ 2*T ∧ 16*H*T ≤ H'*(15*T' + T)`). -/
private theorem wgm2_core_floorPay_le {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m)
    {w H T a b x0 x1 x2 : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hdomHT : H * T ≤ (a * b * (x0 * x1 * x2)) * ((1 - a) * (1 - b) * triT x0 x1 x2))
    (hcond : H ≤ a * b * (x0 * x1 * x2) ∨
      ((1 - a) * (1 - b) * triT x0 x1 x2 ≤ 2 * T ∧
       16 * (H * T) ≤ (a * b * (x0 * x1 * x2)) * (15 * ((1 - a) * (1 - b) * triT x0 x1 x2) + T))) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) ≤ w := by
  obtain ⟨r, hr, hbal⟩ := balanced_root m hm
  set q := pairBias r
  have hqr : q ∈ Set.Ioo (0 : ℝ) 1 := bias_range hr
  have hq_half : (1 : ℝ) / 2 < q := pairBias_gt_half hm hr hbal
  have hq_lt : q < 511 / 1000 := pairBias_lt_511 hm hr hbal
  have hw_eq : w = headScore m r q := by
    have hmem : headScore m r q ∈ groupPairsValues m := by
      refine ⟨1 - r, ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩, q, Set.Ioo_subset_Icc_self hqr, ?_⟩
      rw [show 1 - (1 - r) = r by ring,
          show 3 * (1 - r) ^ 2 - 2 * (1 - r) ^ 3 = (1 - r) ^ 2 * (1 + 2 * r) by ring]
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
  have hH_gt : w < (u : ℝ) ^ k * H := hgt.trans_le (min_le_left _ _)
  have hT_gt : w < (1 - (u : ℝ)) ^ k * T := hgt.trans_le (min_le_right _ _)
  have hH_pos : 0 < H := by
    by_contra! hle; have h0' : H = 0 := le_antisymm hle hH; rw [h0', mul_zero] at hH_gt; linarith
  have hT_pos : 0 < T := by
    by_contra! hle; have h0' : T = 0 := le_antisymm hle hT; rw [h0', mul_zero] at hT_gt; linarith
  have hHT_pos : 0 < H * T := mul_pos hH_pos hT_pos
  set H' : ℝ := a * b * (x0 * x1 * x2)
  set T' : ℝ := (1 - a) * (1 - b) * triT x0 x1 x2
  have hH'_nn : 0 ≤ H' := mul_nonneg (mul_nonneg ha.1 hb.1) (mul_nonneg (mul_nonneg h0.1 h1.1) h2.1)
  have hT'_nn : 0 ≤ T' := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) (triT_nonneg h0 h1 h2)
  have hHT'_pos : 0 < H' * T' := hHT_pos.trans_le hdomHT
  have hH'_pos : 0 < H' := by
    by_contra! hle; have : H' = 0 := le_antisymm hle hH'_nn; rw [this, zero_mul] at hHT'_pos; linarith
  have hT'_pos : 0 < T' := pos_of_mul_pos_right hHT'_pos hH'_pos.le
  have hab_pos : 0 < a * b := pos_of_mul_pos_left hH'_pos (by have := h0.1; have := h1.1; have := h2.1; positivity)
  have ha_pos : 0 < a := pos_of_mul_pos_left hab_pos hb.1
  have hb_pos : 0 < b := pos_of_mul_pos_right hab_pos ha.1
  have h1ab_pos : 0 < (1 - a) * (1 - b) := pos_of_mul_pos_left hT'_pos (triT_nonneg h0 h1 h2)
  have h1a_pos : 0 < 1 - a := pos_of_mul_pos_left h1ab_pos (sub_nonneg.mpr hb.2)
  have h1b_pos : 0 < 1 - b := pos_of_mul_pos_right h1ab_pos (sub_nonneg.mpr ha.2)
  have hK3H_pos : 0 < x0 * x1 * x2 := pos_of_mul_pos_right hH'_pos hab_pos.le
  have hK3T_pos : 0 < triT x0 x1 x2 := pos_of_mul_pos_right hT'_pos h1ab_pos.le
  have hHT_log : q * Real.log H + (1 - q) * Real.log T ≤
      q * Real.log H' + (1 - q) * Real.log T' := by
    rcases hcond with hH_le | ⟨hlo, hsec⟩
    · have heq1 : q * Real.log H + (1 - q) * Real.log T =
          (2 * q - 1) * Real.log H + (1 - q) * Real.log (H * T) := by
        rw [Real.log_mul hH_pos.ne' hT_pos.ne']; ring
      have heq2 : q * Real.log H' + (1 - q) * Real.log T' =
          (2 * q - 1) * Real.log H' + (1 - q) * Real.log (H' * T') := by
        rw [Real.log_mul hH'_pos.ne' hT'_pos.ne']; ring
      rw [heq1, heq2]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hH_pos hH_le) (by linarith : 0 ≤ 2 * q - 1)
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hHT_pos hdomHT) (sub_nonneg.mpr hqr.2.le)
      linarith
    · have heq1 : q * Real.log H + (1 - q) * Real.log T =
          q * Real.log (H * T) - (2 * q - 1) * Real.log T := by
        rw [Real.log_mul hH_pos.ne' hT_pos.ne']; ring
      have heq2 : q * Real.log H' + (1 - q) * Real.log T' =
          q * Real.log (H' * T') - (2 * q - 1) * Real.log T' := by
        rw [Real.log_mul hH'_pos.ne' hT'_pos.ne']; ring
      rw [heq1, heq2]
      by_cases hTT : T' ≤ T
      · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hHT_pos hdomHT) hqr.1.le
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hT'_pos hTT) (by linarith : 0 ≤ 2 * q - 1)
        linarith
      · push Not at hTT
        set x : ℝ := T / T'
        have hx_pos : 0 < x := div_pos hT_pos hT'_pos
        have hx0 : (1 / 2 : ℝ) ≤ x := by
          rw [div_le_div_iff₀ (by norm_num) hT'_pos]; linarith
        have hx1 : x ≤ 1 := (div_le_one hT'_pos).mpr hTT.le
        have hrat : (H * T) / (H' * T') ≤ (15 + x) / 16 := by
          rw [div_le_div_iff₀ hHT'_pos (by norm_num)]
          have hmul : H' * T' * (15 + x) = H' * (15 * T' + T) := by
            unfold x; field_simp [hT'_pos.ne']
          linarith
        have hlog_rat : Real.log (H * T) - Real.log (H' * T') ≤ Real.log ((15 + x) / 16) := by
          rw [← Real.log_div hHT_pos.ne' hHT'_pos.ne']
          exact Real.log_le_log (div_pos hHT_pos hHT'_pos) hrat
        have hlog_x : Real.log T - Real.log T' = Real.log x :=
          (Real.log_div hT_pos.ne' hT'_pos.ne').symm
        have hpow23 : ((15 + x) / 16) ^ 23 ≤ x := secant_pow23_le hx0 hx1
        have h23_log : 23 * Real.log ((15 + x) / 16) ≤ Real.log x := by
          have h1 := Real.log_le_log (by positivity) hpow23
          rw [Real.log_pow] at h1; simpa using h1
        have hlogx_np : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1
        have hq23 : 23 * (2 * q - 1) ≤ q := by linarith
        have hcomb1 : 23 * (q * Real.log ((15 + x) / 16)) ≤ q * Real.log x := by
          have := mul_le_mul_of_nonneg_left h23_log hqr.1.le; linarith
        have hcomb2 : q * Real.log x ≤ 23 * ((2 * q - 1) * Real.log x) := by nlinarith
        have hstep : q * Real.log ((15 + x) / 16) ≤ (2 * q - 1) * Real.log x := by linarith
        have hq_rat := mul_le_mul_of_nonneg_left hlog_rat hqr.1.le
        rw [mul_sub] at hq_rat
        have hx_sub : (2 * q - 1) * Real.log x =
            (2 * q - 1) * Real.log T - (2 * q - 1) * Real.log T' := by
          rw [← hlog_x]; ring
        linarith only [hq_rat, hstep, hx_sub]
  have hu_log_le : q * (k * Real.log (u : ℝ)) + (1 - q) * (k * Real.log (1 - (u : ℝ))) ≤
      q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q)) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hu_pos : 0 < (u : ℝ) := by
        by_contra! hle; have hu0 : (u : ℝ) = 0 := le_antisymm hle u.property.1
        rw [hu0, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt; linarith
      have h1u_pos : 0 < 1 - (u : ℝ) := by
        by_contra! hle; have hu1 : 1 - (u : ℝ) = 0 := le_antisymm hle (sub_nonneg.mpr u.property.2)
        rw [hu1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt; linarith
      have hpl := pair_log_le hqr ⟨hu_pos, by linarith⟩
      rw [Real.log_div hu_pos.ne' hqr.1.ne', Real.log_div h1u_pos.ne' (sub_pos.mpr hqr.2).ne'] at hpl
      have hm' := mul_le_mul_of_nonneg_left hpl (Nat.cast_nonneg (k' + 1))
      linarith
  have hlog_H : Real.log ((u : ℝ) ^ k * H) > Real.log w := Real.log_lt_log hw_pos hH_gt
  have hlog_T : Real.log ((1 - (u : ℝ)) ^ k * T) > Real.log w := Real.log_lt_log hw_pos hT_gt
  have hlog_uH : Real.log ((u : ℝ) ^ k * H) = k * Real.log (u : ℝ) + Real.log H := by
    cases k with
    | zero => simp
    | succ k' =>
      have hu_pos : 0 < (u : ℝ) := by
        by_contra! hle; rw [le_antisymm hle u.property.1, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hH_gt; linarith
      rw [Real.log_mul (pow_ne_zero _ hu_pos.ne') hH_pos.ne', Real.log_pow]
  have hlog_uT : Real.log ((1 - (u : ℝ)) ^ k * T) = k * Real.log (1 - (u : ℝ)) + Real.log T := by
    cases k with
    | zero => simp
    | succ k' =>
      have h1u_pos : 0 < 1 - (u : ℝ) := by
        by_contra! hle
        rw [le_antisymm hle (sub_nonneg.mpr u.property.2), zero_pow (Nat.succ_ne_zero k'), zero_mul] at hT_gt
        linarith
      rw [Real.log_mul (pow_ne_zero _ h1u_pos.ne') hT_pos.ne', Real.log_pow]
  have hlhs_gt : Real.log w < q * (k * Real.log (u : ℝ) + Real.log H) +
      (1 - q) * (k * Real.log (1 - (u : ℝ)) + Real.log T) := by
    rw [← hlog_uH, ← hlog_uT]
    have hq0 := hqr.1; have hq1 := sub_pos.mpr hqr.2
    nlinarith
  have ha_log := pair_log_le hqr ⟨ha_pos, by linarith⟩
  rw [Real.log_div ha_pos.ne' hqr.1.ne', Real.log_div h1a_pos.ne' (sub_pos.mpr hqr.2).ne'] at ha_log
  have hb_log := pair_log_le hqr ⟨hb_pos, by linarith⟩
  rw [Real.log_div hb_pos.ne' hqr.1.ne', Real.log_div h1b_pos.ne' (sub_pos.mpr hqr.2).ne'] at hb_log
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
  have hsplit_ab : q * Real.log H' + (1 - q) * Real.log T' =
      (q * Real.log a + (1 - q) * Real.log (1 - a)) +
      (q * Real.log b + (1 - q) * Real.log (1 - b)) +
      (q * Real.log (x0 * x1 * x2) + (1 - q) * Real.log (triT x0 x1 x2)) := by
    unfold H' T'
    rw [Real.log_mul hab_pos.ne' hK3H_pos.ne', Real.log_mul ha_pos.ne' hb_pos.ne',
        Real.log_mul h1ab_pos.ne' hK3T_pos.ne', Real.log_mul h1a_pos.ne' h1b_pos.ne']; ring
  have hmc : (m : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hmk
  have hlog_w' : Real.log w =
      q * Real.log (r ^ 3) + (1 - q) * Real.log ((1 - r) ^ 2 * (1 + 2 * r)) +
      (q * (k * Real.log q) + (1 - q) * (k * Real.log (1 - q))) +
      2 * (q * Real.log q + (1 - q) * Real.log (1 - q)) := by
    rw [hlog_w, hmc]; ring
  have hcombine : q * (k * Real.log (u : ℝ) + Real.log H) +
      (1 - q) * (k * Real.log (1 - (u : ℝ)) + Real.log T) ≤ Real.log w := by
    have hstepA : q * Real.log a + (1 - q) * Real.log (1 - a) ≤
        q * Real.log q + (1 - q) * Real.log (1 - q) := by linarith only [ha_log]
    have hstepB : q * Real.log b + (1 - q) * Real.log (1 - b) ≤
        q * Real.log q + (1 - q) * Real.log (1 - q) := by linarith only [hb_log]
    rw [hlog_w']
    linarith only [hu_log_le, hHT_log, hsplit_ab, hk3, hstepA, hstepB]
  linarith only [hlhs_gt, hcombine]

/-- `K₃ + 2 K₂` strict dominance (`H`-side) for all `m = k + 2 ≥ 2`. -/
theorem wgm2_dom_floorPay_le {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m)
    {w H T a b x0 x1 x2 : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hH_le : H ≤ a * b * (x0 * x1 * x2))
    (hdomHT : H * T ≤ (a * b * (x0 * x1 * x2)) * ((1 - a) * (1 - b) * triT x0 x1 x2)) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) ≤ w :=
  wgm2_core_floorPay_le hmk hm hw hH hT ha hb h0 h1 h2 hdomHT (.inl hH_le)

/-- `K₃ + 2 K₂` strict dominance (`T`-side) for all `m = k + 2 ≥ 2`. -/
theorem wgm2_dom_floorPay_le_swap {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m)
    {w H T a b x0 x1 x2 : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hT_le : T ≤ a * b * (x0 * x1 * x2))
    (hdomHT : H * T ≤ (a * b * (x0 * x1 * x2)) * ((1 - a) * (1 - b) * triT x0 x1 x2)) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) ≤ w := by
  let u' : I := ⟨1 - (u : ℝ), sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩
  have hsw : min ((u' : ℝ) ^ k * T) ((1 - (u' : ℝ)) ^ k * H) =
      min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) := by
    dsimp only [u']; rw [show (1 : ℝ) - (1 - (u : ℝ)) = (u : ℝ) by ring, min_comm]
  rw [← hsw]
  exact wgm2_dom_floorPay_le hmk hm hw hT hH ha hb h0 h1 h2 hT_le (by rwa [mul_comm])

/-- `K₃ + 2 K₂` No-`p_hi` secant dominance (`H`-side) for all `m = k + 2 ≥ 2`. -/
theorem wgm2_secant_floorPay_le {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m)
    {w H T a b x0 x1 x2 : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hlo : (1 - a) * (1 - b) * triT x0 x1 x2 ≤ 2 * T)
    (hdomHT : H * T ≤ (a * b * (x0 * x1 * x2)) * ((1 - a) * (1 - b) * triT x0 x1 x2))
    (hsec : 16 * (H * T) ≤ (a * b * (x0 * x1 * x2)) * (15 * ((1 - a) * (1 - b) * triT x0 x1 x2) + T)) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) ≤ w :=
  wgm2_core_floorPay_le hmk hm hw hH hT ha hb h0 h1 h2 hdomHT (.inr ⟨hlo, hsec⟩)

/-- `K₃ + 2 K₂` No-`p_hi` secant dominance (`T`-side) for all `m = k + 2 ≥ 2`. -/
theorem wgm2_secant_floorPay_le_swap {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m)
    {w H T a b x0 x1 x2 : ℝ} {u : I}
    (hw : IsGreatest (groupPairsValues m) w)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x0 ∈ Set.Icc (0 : ℝ) 1) (h1 : x1 ∈ Set.Icc (0 : ℝ) 1) (h2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (hlo : (1 - a) * (1 - b) * triT x0 x1 x2 ≤ 2 * H)
    (hdomHT : H * T ≤ (a * b * (x0 * x1 * x2)) * ((1 - a) * (1 - b) * triT x0 x1 x2))
    (hsec : 16 * (H * T) ≤ (a * b * (x0 * x1 * x2)) * (15 * ((1 - a) * (1 - b) * triT x0 x1 x2) + H)) :
    min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) ≤ w := by
  let u' : I := ⟨1 - (u : ℝ), sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩
  have hsw : min ((u' : ℝ) ^ k * T) ((1 - (u' : ℝ)) ^ k * H) =
      min ((u : ℝ) ^ k * H) ((1 - (u : ℝ)) ^ k * T) := by
    dsimp only [u']; rw [show (1 : ℝ) - (1 - (u : ℝ)) = (u : ℝ) by ring, min_comm]
  rw [← hsw]
  exact wgm2_secant_floorPay_le hmk hm hw hT hH ha hb h0 h1 h2 hlo (by rwa [mul_comm]) (by rwa [mul_comm T H])

end

end OMA.S_matching_pennies_pairwise_shared_dice.EightEdgeK3
