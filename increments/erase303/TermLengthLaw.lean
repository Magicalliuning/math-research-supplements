import SharpCut
import ResidueDense
/-!
# Bulk Term-Length Confinement, Average-Length Asymptotics, Logarithmic Density `1`, and Earliest-Appearance Lower Bound

Combines `SharpLength`, `SharpCut`, `DenseImage`, and `ResidueDense` to establish sharp
asymptotic laws on term lengths, cumulative tape growth, image density, and first-appearance
indices of OEIS A303462 (zero `sorry`, pure `[propext, Classical.choice, Quot.sound]`):

* `bulk_window_card`: for every `N ≥ 1` and `Δ ≥ 1`, at most `N / 10^Δ` terms `p < N` have
  `(W p).length ≤ Nat.log 10 N - Δ`, while EVERY term `p < N` satisfies
  `2 * (W p).length ≤ 3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220`.
* `avg_len_tendsto_atTop`: the average term length `cut N / N → +∞` as `N → ∞`.
* `avg_len_ratio_bounds`: for every `ε > 0`, eventually
  `1 - ε ≤ ((cut N : ℝ) / N) / Real.logb 10 N ≤ 3 / 2 + ε`.
* `attained_log_density_one`: the logarithmic density `log₁₀ |A(n)| / n → 1` as `n → ∞`.
* `residue_class_log_density_one`: for EVERY modulus `10^d` (`d ≥ 1`) and EVERY residue
  `m < 10^d`, the logarithmic density `log₁₀ |A(n) ∩ (m + 10^d ℤ)| / n → 1` as `n → ∞`.
* `appearance_index_lower_bound`: every term `a (p + 1) = m` satisfies
  `2 * (Nat.log 10 m + 1) ≤ 3 * Nat.log 10 (p + 1) + 57 * Nat.log 10 (Nat.log 10 (p + 1) + 2) + 220`,
  ruling out appearance of `m` before index `m^(2/3 - o(1))`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Bulk confinement of term lengths: for every `N ≥ 1` and `Δ ≥ 1` with `Δ ≤ Nat.log 10 N`,
at least `((10^Δ - 1) / 10^Δ) * N` terms `p < N` lie strictly inside the window
`(Nat.log 10 N - Δ, (3/2) * Nat.log 10 N + (57/2) * Nat.log 10 (Nat.log 10 N + 2) + 110]`. -/
theorem bulk_window_card {N Δ : ℕ} (hN : 1 ≤ N) (hΔ : Δ ≤ Nat.log 10 N) :
    (10 ^ Δ - 1) * N ≤
      10 ^ Δ * ((Finset.range N).filter fun p =>
        Nat.log 10 N - Δ < (W p).length ∧
        2 * (W p).length ≤ 3 * Nat.log 10 N + 57 * Nat.log 10 (Nat.log 10 N + 2) + 220).card := by
  let t := Nat.log 10 N
  have h10t : 10 ^ t ≤ N := Nat.pow_log_le_self 10 (by omega)
  have hpow_mul : 10 ^ Δ * 10 ^ (t - Δ) ≤ N := by
    rw [← pow_add, Nat.add_sub_of_le hΔ]; exact h10t
  let S_short := (Finset.range N).filter fun p => (W p).length ≤ t - Δ
  let S_win := (Finset.range N).filter fun p =>
    t - Δ < (W p).length ∧ 2 * (W p).length ≤ 3 * t + 57 * Nat.log 10 (t + 2) + 220
  have hshort : S_short.card ≤ 10 ^ (t - Δ) := short_term_count_le N (t - Δ)
  have hpart : S_short.card + S_win.card = N := by
    have hdisj : Disjoint S_short S_win := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hunion : S_short ∪ S_win = Finset.range N := by
      ext p; simp only [S_short, S_win, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        by_cases hle : (W p).length ≤ t - Δ
        · exact .inl ⟨hp, hle⟩
        · exact .inr ⟨hp, by omega, length_le_three_halves_log10 hp⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have h10_pos : 1 ≤ 10 ^ Δ := Nat.one_le_pow _ _ (by decide)
  have h1 : 10 ^ Δ * S_short.card ≤ N :=
    (Nat.mul_le_mul_left (10 ^ Δ) hshort).trans hpow_mul
  have h2 : (10 ^ Δ - 1) * N + N = 10 ^ Δ * N := by
    have : 10 ^ Δ = (10 ^ Δ - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.add_mul, one_mul]
  have h3 : 10 ^ Δ * N = 10 ^ Δ * S_short.card + 10 ^ Δ * S_win.card := by
    rw [← Nat.mul_add, hpart]
  change (10 ^ Δ - 1) * N ≤ 10 ^ Δ * S_win.card
  omega

/-- Helper: `Real.logb 10 (N : ℝ) → +∞` as `N → ∞`. -/
private theorem logb10_tendsto_atTop :
    Filter.Tendsto (fun N : ℕ => Real.logb 10 (N : ℝ)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have heq : (fun N : ℕ => Real.logb 10 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) * (Real.log 10)⁻¹ := by
    funext N; rw [Real.logb, div_eq_mul_inv]
  rw [heq]; exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1

/-- Helper: `Real.logb 10 (Real.logb 10 N + 3) / Real.logb 10 N → 0` as `N → ∞`. -/
private theorem loglog_div_log_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => Real.logb 10 (Real.logb 10 (N : ℝ) + 3) / Real.logb 10 (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log (x + 3) / x) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      simpa using h
    have hshift : Filter.Tendsto (fun x : ℝ => Real.log (x + 3) / (x + 3)) Filter.atTop (nhds 0) :=
      h0.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
    have hratio : Filter.Tendsto (fun x : ℝ => (x + 3) / x) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun x : ℝ => 1 + 3 / x) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hmul := hshift.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hxp3 : x + 3 ≠ 0 := by linarith
    field_simp [hx.ne', hxp3]
  have hcomp := (hlog_div.div_const (Real.log 10)).comp logb10_tendsto_atTop
  rw [zero_div] at hcomp
  refine hcomp.congr fun N => ?_
  dsimp only [Function.comp_def]
  simp only [Real.logb]
  ring

/-- The average term length `cut N / N` diverges to `+∞` as `N → ∞`. -/
theorem avg_len_tendsto_atTop :
    Filter.Tendsto (fun N : ℕ => (cut N : ℝ) / (N : ℝ)) Filter.atTop Filter.atTop := by
  have hlb : Filter.Tendsto (fun N : ℕ => Real.logb 10 (N : ℝ) - 2) Filter.atTop Filter.atTop :=
    logb10_tendsto_atTop.atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlb
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hge := cut_ge_log10 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog_lt : Real.logb 10 (N : ℝ) < (Nat.log 10 N : ℝ) + 1 := by
    have hlt : (N : ℝ) < (10 : ℝ) ^ (Nat.log 10 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 10) N
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hNpos hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at h1
    push_cast at h1; exact h1
  have hgeR : 9 * (N : ℝ) * (Nat.log 10 N : ℝ) ≤ 9 * (cut N : ℝ) + (N : ℝ) := by exact_mod_cast hge
  rw [le_div_iff₀ hNpos]
  nlinarith

/-- Sharp asymptotic sandwich on average term length: for every `ε > 0`, eventually
`1 - ε ≤ ((cut N : ℝ) / N) / log₁₀ N ≤ 3 / 2 + ε`. -/
theorem avg_len_ratio_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 - ε ≤ ((cut N : ℝ) / (N : ℝ)) / Real.logb 10 (N : ℝ) ∧
      ((cut N : ℝ) / (N : ℝ)) / Real.logb 10 (N : ℝ) ≤ 3 / 2 + ε := by
  have hinv : Filter.Tendsto (fun N : ℕ => 1 / Real.logb 10 (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop logb10_tendsto_atTop
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 2 / Real.logb 10 (N : ℝ) < ε := by
    have h := (hinv.const_mul 2).eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [h] with N hN
    have : 2 / Real.logb 10 (N : ℝ) = 2 * (1 / Real.logb 10 (N : ℝ)) := by ring
    linarith
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      (57 / 2 : ℝ) * (Real.logb 10 (Real.logb 10 (N : ℝ) + 3) / Real.logb 10 (N : ℝ)) +
      110 / Real.logb 10 (N : ℝ) < ε := by
    have hsum : Filter.Tendsto
        (fun N : ℕ => (57 / 2 : ℝ) * (Real.logb 10 (Real.logb 10 (N : ℝ) + 3) / Real.logb 10 (N : ℝ)) +
          110 * (1 / Real.logb 10 (N : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (loglog_div_log_tendsto_zero.const_mul (57 / 2 : ℝ)).add (hinv.const_mul 110)
    filter_upwards [hsum.eventually (gt_mem_nhds hε)] with N hN
    have : 110 / Real.logb 10 (N : ℝ) = 110 * (1 / Real.logb 10 (N : ℝ)) := by ring
    linarith
  filter_upwards [Filter.eventually_ge_atTop 10, hev1, hev2] with N hN h1 h2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ge1 : 1 ≤ Real.logb 10 (N : ℝ) := by
    have h10N : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by norm_num) h10N
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)] at this
  have hlog_pos : 0 < Real.logb 10 (N : ℝ) := by linarith
  have hnat_log_le : (Nat.log 10 N : ℝ) ≤ Real.logb 10 (N : ℝ) := by
    have hpow : (10 : ℝ) ^ Nat.log 10 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 (by omega)
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at this
  have hnat_log_gt : Real.logb 10 (N : ℝ) - 1 < (Nat.log 10 N : ℝ) := by
    have hlt : (N : ℝ) < (10 : ℝ) ^ (Nat.log 10 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 10) N
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hNpos hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at this
    push_cast at this; linarith
  have hloglog_le : (Nat.log 10 (Nat.log 10 N + 2) : ℝ) ≤ Real.logb 10 (Real.logb 10 (N : ℝ) + 3) := by
    have hpow : (10 : ℝ) ^ Nat.log 10 (Nat.log 10 N + 2) ≤ ((Nat.log 10 N + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 10 (by omega)
    have hle3 : ((Nat.log 10 N + 2 : ℕ) : ℝ) ≤ Real.logb 10 (N : ℝ) + 3 := by push_cast; linarith
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) (hpow.trans hle3)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at this
  constructor
  · have hge := cut_ge_log10 (by omega : 1 ≤ N)
    have hgeR : 9 * (N : ℝ) * (Nat.log 10 N : ℝ) ≤ 9 * (cut N : ℝ) + (N : ℝ) := by exact_mod_cast hge
    have havg : Real.logb 10 (N : ℝ) - 2 ≤ (cut N : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]; nlinarith
    rw [le_div_iff₀ hlog_pos]
    have h1' : 2 < ε * Real.logb 10 (N : ℝ) := (div_lt_iff₀ hlog_pos).mp h1
    nlinarith
  · have hle := cut_le_three_halves_log10 N
    have hleR : 2 * (cut N : ℝ) ≤
        (N : ℝ) * (3 * (Nat.log 10 N : ℝ) + 57 * (Nat.log 10 (Nat.log 10 N + 2) : ℝ) + 220) := by
      exact_mod_cast hle
    have havg : (cut N : ℝ) / (N : ℝ) ≤
        (3 / 2 : ℝ) * Real.logb 10 (N : ℝ) +
        (57 / 2 : ℝ) * Real.logb 10 (Real.logb 10 (N : ℝ) + 3) + 110 := by
      rw [div_le_iff₀ hNpos]; nlinarith
    rw [div_le_iff₀ hlog_pos]
    have h2' : (57 / 2 : ℝ) * Real.logb 10 (Real.logb 10 (N : ℝ) + 3) + 110 <
        ε * Real.logb 10 (N : ℝ) := by
      have heq : (57 / 2 : ℝ) * (Real.logb 10 (Real.logb 10 (N : ℝ) + 3) / Real.logb 10 (N : ℝ)) +
          110 / Real.logb 10 (N : ℝ) =
          ((57 / 2 : ℝ) * Real.logb 10 (Real.logb 10 (N : ℝ) + 3) + 110) / Real.logb 10 (N : ℝ) := by
        ring
      rw [heq, div_lt_iff₀ hlog_pos] at h2
      exact h2
    linarith

/-- Helper: `(Real.logb 10 C + E * Real.logb 10 n) / n → 0` as `n → ∞`. -/
private theorem poly_log_div_tendsto_zero (C : ℝ) (E : ℕ) :
    Filter.Tendsto (fun n : ℕ => (Real.logb 10 C + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => Real.logb 10 C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => Real.logb 10 (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have hcomp := (h0.div_const (Real.log 10)).comp tendsto_natCast_atTop_atTop
    rw [zero_div] at hcomp
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_def]; rw [Real.logb, div_right_comm]
  have hsum := h1.add (h2.const_mul (E : ℝ))
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr fun n => ?_; ring

/-- Full logarithmic density `1` for the entire image of OEIS A303462:
`log₁₀ |A(n)| / n → 1` as `n → ∞`. -/
theorem attained_log_density_one :
    Filter.Tendsto (fun n : ℕ => Real.logb 10 (attainedCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hlo : Filter.Tendsto
      (fun n : ℕ => 1 - (Real.logb 10 ((10 : ℝ) ^ 10) + (1 : ℕ) * Real.logb 10 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (poly_log_div_tendsto_zero ((10 : ℝ) ^ 10) 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hbd := dense_image_all hn
    have hA_pos : 0 < attainedCount n := by
      by_contra h0; have : attainedCount n = 0 := by omega
      rw [this, mul_zero] at hbd; have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide); omega
    have hA_posR : (0 : ℝ) < (attainedCount n : ℝ) := by exact_mod_cast hA_pos
    have hbdR : (10 : ℝ) ^ n ≤ (10 : ℝ) ^ 10 * (n : ℝ) * (attainedCount n : ℝ) := by
      exact_mod_cast hbd
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) hbdR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one,
      Real.logb_mul (by positivity) hA_posR.ne',
      Real.logb_mul (by positivity) hn_pos.ne'] at hlg
    rw [le_div_iff₀ hn_pos]
    have hmul : (1 - (Real.logb 10 ((10 : ℝ) ^ 10) + ((1 : ℕ) : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) - Real.logb 10 ((10 : ℝ) ^ 10) - Real.logb 10 (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rw [hmul]; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : attainedCount n ≤ 10 ^ n := by
      unfold attainedCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    by_cases h0 : attainedCount n = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]; norm_num
    · have hA_posR : (0 : ℝ) < (attainedCount n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hA_posR
        (by exact_mod_cast hle : (attainedCount n : ℝ) ≤ (10 : ℝ) ^ n)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at hlg
      exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Full logarithmic density `1` in EVERY decimal residue class `m mod 10^d`:
for every `d ≥ 1` and `m < 10^d`, `log₁₀ |A(n) ∩ (m + 10^d ℤ)| / n → 1` as `n → ∞`. -/
theorem residue_class_log_density_one {d m : ℕ} (hd : 1 ≤ d) (hm : m < 10 ^ d) :
    Filter.Tendsto (fun n : ℕ => Real.logb 10 (attainedModCount n d m : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  let s := (d + 1) / 2
  let E := 8 * s * 10 ^ s + 1
  let C := 1000000 * 10000 ^ (8 * s * 10 ^ s)
  obtain ⟨N₀, hN₀⟩ := residue_class_dense_poly hd hm
  have hC_pos : (0 : ℝ) < (C : ℝ) := by dsimp [C]; positivity
  have hlo : Filter.Tendsto
      (fun n : ℕ => 1 - (Real.logb 10 (C : ℝ) + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (poly_log_div_tendsto_zero (C : ℝ) E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hbd := hN₀ n hnN0
    have hA_pos : 0 < attainedModCount n d m := by
      by_contra h0; have : attainedModCount n d m = 0 := by omega
      rw [this, mul_zero] at hbd; have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide); omega
    have hA_posR : (0 : ℝ) < (attainedModCount n d m : ℝ) := by exact_mod_cast hA_pos
    have hbdR : (10 : ℝ) ^ n ≤ (C : ℝ) * (n : ℝ) ^ E * (attainedModCount n d m : ℝ) := by
      exact_mod_cast hbd
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) hbdR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one,
      Real.logb_mul (by positivity) hA_posR.ne',
      Real.logb_mul hC_pos.ne' (by positivity),
      Real.logb_pow] at hlg
    rw [le_div_iff₀ hn_pos]
    have hmul : (1 - (Real.logb 10 (C : ℝ) + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) - Real.logb 10 (C : ℝ) - (E : ℝ) * Real.logb 10 (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hmul]; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : attainedModCount n d m ≤ 10 ^ n := by
      unfold attainedModCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    by_cases h0 : attainedModCount n d m = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]; norm_num
    · have hA_posR : (0 : ℝ) < (attainedModCount n d m : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hA_posR
        (by exact_mod_cast hle : (attainedModCount n d m : ℝ) ≤ (10 : ℝ) ^ n)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at hlg
      exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Unconditional earliest-appearance lower bound: whenever `a (p + 1) = m` (`m ≥ 1`),
`2 * (Nat.log 10 m + 1) ≤ 3 * Nat.log 10 (p + 1) + 57 * Nat.log 10 (Nat.log 10 (p + 1) + 2) + 220`,
i.e., `p ≥ m^(2/3 - o(1))`. -/
theorem appearance_index_lower_bound {p m : ℕ} (hm : 1 ≤ m) (h : a (p + 1) = m) :
    2 * (Nat.log 10 m + 1) ≤
      3 * Nat.log 10 (p + 1) + 57 * Nat.log 10 (Nat.log 10 (p + 1) + 2) + 220 := by
  have hlen : (W p).length = Nat.log 10 m + 1 := by
    unfold W word
    rw [h, List.length_reverse]
    exact Nat.length_digits 10 m (by decide) (by omega)
  have hbd := length_le_three_halves_log10 (p := p) (N := p + 1) (by omega)
  omega

end
end Suffix303
#print axioms Suffix303.bulk_window_card
#print axioms Suffix303.avg_len_tendsto_atTop
#print axioms Suffix303.avg_len_ratio_bounds
#print axioms Suffix303.attained_log_density_one
#print axioms Suffix303.residue_class_log_density_one
#print axioms Suffix303.appearance_index_lower_bound
