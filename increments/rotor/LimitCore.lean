import GlobalRG

/-!
Convergence of the A402155 energy deficit, the associated price average,
and the capacity excess. Derived from a draft of Liuning Peng with
Antigravity (Gemini) and OpenAI Codex (GPT-6). Apache-2.0.
-/

-- Liuning Peng (@Magicalliuning) with Antigravity (Gemini) and OpenAI Codex. Apache-2.0.
noncomputable section
namespace RotorLog
set_option maxHeartbeats 1800000
open Finset Real Filter OMA.S_oeis_a402155

/-! ### 1. Elementary `log` growth and single-step deficit continuity -/

private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hy4 : y ^ 4 = x := by
    have h1 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt (by linarith)
  rw [← hy4, Real.log_pow]
  have hlog : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  push_cast; linarith

private lemma deficit_step_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |deficit (k + 1) - deficit k| ≤ C * Real.log ((k : ℝ) + 2) := by
  obtain ⟨C0, hC0, hlog⟩ := log_bound_zero
  refine ⟨2 * C0 + 6, by linarith, fun k => ?_⟩
  rw [deficit_step_exact k]
  have hpr := price_close_c k
  have hlogk := hlog k
  have hq0_le : q 0 ≤ 1 := q0_le_one

  have hq0_pos : 0 < q 0 := q0_pos
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log (Real.exp_pos _) (he.trans h2)
  have hp_diff : |(price k : ℝ) - (k : ℝ) * q 0| ≤ C0 * Real.log ((k : ℝ) + 2) + 1 := by
    have h1 : (price k : ℝ) - (k : ℝ) * q 0 =
        ((c k 0 : ℝ) - (k : ℝ) * q 0) + ((price k : ℝ) - (c k 0 : ℝ)) := by ring
    rw [h1]
    have h2 : |(price k : ℝ) - (c k 0 : ℝ)| ≤ 1 := by
      have hZ : (c k 0 : ℤ) - 1 ≤ price k ∧ price k ≤ (c k 0 : ℤ) := by omega
      have hR1 : (c k 0 : ℝ) - 1 ≤ (price k : ℝ) := by exact_mod_cast hZ.1
      have hR2 : (price k : ℝ) ≤ (c k 0 : ℝ) := by exact_mod_cast hZ.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_add_le ((c k 0 : ℝ) - (k : ℝ) * q 0) ((price k : ℝ) - (c k 0 : ℝ))]
  have htri : |-2 * ((price k : ℝ) - (k : ℝ) * q 0) + q 0| ≤
      2 * |(price k : ℝ) - (k : ℝ) * q 0| + q 0 := by
    have h1 := abs_add_le (-2 * ((price k : ℝ) - (k : ℝ) * q 0)) (q 0)
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hq0_pos] at h1
    exact h1
  rw [abs_le] at hp_diff ⊢
  constructor <;> linarith only [hq0_pos,hq0_le,hp_diff,hlog_ge]

private lemma deficit_interval_lip {C : ℝ} (hC : 0 < C)
    (hstep : ∀ k : ℕ, |deficit (k + 1) - deficit k| ≤ C * Real.log ((k : ℝ) + 2))
    {a b : ℕ} (hab : a ≤ b) :
    |deficit b - deficit a| ≤ ((b - a : ℕ) : ℝ) * C * Real.log ((b : ℝ) + 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have htri : |deficit (m + 1) - deficit a| ≤ |deficit (m + 1) - deficit m| + |deficit m - deficit a| := by
      have : deficit (m + 1) - deficit a = (deficit (m + 1) - deficit m) + (deficit m - deficit a) := by ring
      rw [this]; exact abs_add_le _ _
    have hlog_mono : Real.log ((m : ℝ) + 2) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h1 := hstep m
    have hcast : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
      have : m + 1 - a = (m - a) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcast]
    have h2 : ((m - a : ℕ) : ℝ) * C * Real.log ((m : ℝ) + 2) ≤
        ((m - a : ℕ) : ℝ) * C * Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hlog_mono (by positivity)
    have h3 : C * Real.log ((m : ℝ) + 2) ≤ C * Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hlog_mono hC.le
    linarith

/-! ### 2. Unconditional existence of `lim_{n → ∞} deficit n / n = c_*` -/

/-- **Unconditional existence of the asymptotic energy deficit per walker**:
there exists `c_star ∈ [10⁻¹¹, 400]` such that `deficit n / n → c_star` as `n → ∞`. -/
theorem deficit_ratio_tendsto :
    ∃ c_star : ℝ, 1 / (100000000000 : ℝ) ≤ c_star ∧ c_star ≤ 400 ∧
      Filter.Tendsto (fun n : ℕ => deficit n / (n : ℝ)) Filter.atTop (nhds c_star) := by
  let f : ℕ → ℝ := fun n => deficit n / (n : ℝ)
  have hf_lo : ∀ n : ℕ, 1 ≤ n → 1 / (100000000000 : ℝ) ≤ f n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlo := energyDeficit_lower hn
    dsimp [f, deficit]
    rw [le_div_iff₀ hn_pos]
    have h1 : (n : ℝ) / (100000000000 : ℝ) = (1 / (100000000000 : ℝ)) * (n : ℝ) := by ring
    linarith
  have hf_hi : ∀ n : ℕ, 1 ≤ n → f n ≤ 400 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hhi := energyDeficit_sharp_upper hn
    dsimp [f, deficit]
    rw [div_le_iff₀ hn_pos]
    linarith
  let S : Set ℝ := {L : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → L ≤ f n}
  have hS_ne : S.Nonempty := ⟨1 / (100000000000 : ℝ), 1, le_rfl, fun n hn => hf_lo n hn⟩
  have hS_bdd : BddAbove S := by
    refine ⟨400, ?_⟩
    rintro L ⟨N, hN, hLN⟩
    exact (hLN N le_rfl).trans (hf_hi N hN)
  let c_star : ℝ := sSup S
  have hc_lo : 1 / (100000000000 : ℝ) ≤ c_star := le_csSup hS_bdd ⟨1, le_rfl, fun n hn => hf_lo n hn⟩
  have hc_hi : c_star ≤ 400 := csSup_le hS_ne fun L ⟨N, hN, hLN⟩ => (hLN N le_rfl).trans (hf_hi N hN)
  refine ⟨c_star, hc_lo, hc_hi, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: `c_star - ε / 2 < f N` eventually
  have hlt_sup : c_star - ε / 2 < sSup S := by dsimp [c_star]; linarith
  obtain ⟨L0, hL0_mem, hL0_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_sup
  obtain ⟨Nlo, _, hNlo⟩ := hL0_mem
  -- Upper bound: pick large `n` with `f n < c_star + ε / 6` and small RG error `≤ ε / 6`
  obtain ⟨K0, hK0⟩ := exists_nat_gt (((2 * 10 ^ 18 : ℝ) / ε) ^ 2)
  let Kmin : ℕ := max K0 4
  have hKmin4 : 4 ≤ Kmin := le_max_right _ _
  have hKmin_gt : ((2 * 10 ^ 18 : ℝ) / ε) ^ 2 < (Kmin : ℝ) :=
    hK0.trans_le (by exact_mod_cast le_max_left K0 4)
  have hnot_mem : c_star + ε / 6 ∉ S := by
    intro hmem
    have hle := le_csSup hS_bdd hmem
    dsimp [c_star] at hle; linarith
  have hex_n : ∃ n : ℕ, Kmin ^ 3 + 1 ≤ n ∧ f n < c_star + ε / 6 := by
    by_contra hall; push Not at hall
    apply hnot_mem
    refine ⟨Kmin ^ 3 + 1, by omega, fun n hn => hall n hn⟩
  obtain ⟨n, hn_big, hfn_lt⟩ := hex_n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Choose integer cube root `K` of `n` (`K³ ≤ n < (K + 1)³`)
  have hex_cube : ∃ k : ℕ, n < (k + 1) ^ 3 := ⟨n, by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]⟩
  let K : ℕ := Nat.find hex_cube
  have hK_hi : n < (K + 1) ^ 3 := Nat.find_spec hex_cube
  have hK_lo : K ^ 3 ≤ n := by
    by_cases hK0' : K = 0
    · rw [hK0']; simp
    · have hprev := Nat.find_min hex_cube (show K - 1 < K by omega)
      have h1 : K - 1 + 1 = K := by omega
      rw [h1] at hprev; omega
  have hK_ge_min : Kmin ≤ K := by
    by_contra hlt; push Not at hlt
    have h1 : K + 1 ≤ Kmin := by omega
    have h2 : (K + 1) ^ 3 ≤ Kmin ^ 3 := Nat.pow_le_pow_left h1 3
    omega
  have hK4 : 4 ≤ K := le_trans hKmin4 hK_ge_min
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_gt : ((2 * 10 ^ 18 : ℝ) / ε) ^ 2 < (K : ℝ) :=
    hKmin_gt.trans_le (by exact_mod_cast hK_ge_min)
  have hsqrtK_gt : (2 * 10 ^ 18 : ℝ) / ε < Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * 10 ^ 18 : ℝ) / ε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hK_gt
  have hRG_err : (10 ^ 16 : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (K : ℝ) ^ 4 + Real.sqrt (n : ℝ) / (K : ℝ) ^ 2) ≤ ε / 6 := by
    have hK_loR : (K : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hK_lo
    have hK_hiR : (n : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by exact_mod_cast hK_hi.le
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hsqrt_le : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have ht1 : (K : ℝ) ^ 2 / (n : ℝ) ≤ 1 / Real.sqrt (K : ℝ) := by
      calc (K : ℝ) ^ 2 / (n : ℝ) ≤ (K : ℝ) ^ 2 / (K : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hK_loR
        _ = 1 / (K : ℝ) := by field_simp [hK_pos.ne']
        _ ≤ 1 / Real.sqrt (K : ℝ) := div_le_div_of_nonneg_left zero_le_one hsqrt_pos hsqrt_le
    have ht2 : (n : ℝ) / (K : ℝ) ^ 4 ≤ 8 / Real.sqrt (K : ℝ) := by
      have hcube : ((K : ℝ) + 1) ^ 3 ≤ 8 * (K : ℝ) ^ 3 := by nlinarith [sq_nonneg (K : ℝ)]
      calc (n : ℝ) / (K : ℝ) ^ 4 ≤ (8 * (K : ℝ) ^ 3) / (K : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (hK_hiR.trans hcube) (by positivity)
        _ = 8 / (K : ℝ) := by field_simp [hK_pos.ne']
        _ ≤ 8 / Real.sqrt (K : ℝ) := div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    have ht3 : Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 ≤ 4 / Real.sqrt (K : ℝ) := by
      have hnsq : (n : ℝ) ≤ 16 * (K : ℝ) ^ 3 := by nlinarith [sq_nonneg (K : ℝ)]
      have hsn : Real.sqrt (n : ℝ) ≤ 4 * (K : ℝ) * Real.sqrt (K : ℝ) := by
        have hrhs : (4 * (K : ℝ) * Real.sqrt (K : ℝ)) ^ 2 = 16 * (K : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le]; ring
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by linarith⟩
      calc Real.sqrt (n : ℝ) / (K : ℝ) ^ 2 ≤ (4 * (K : ℝ) * Real.sqrt (K : ℝ)) / (K : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsn (by positivity)
        _ = 4 / Real.sqrt (K : ℝ) := by
            have hKeq : (K : ℝ) = Real.sqrt (K : ℝ) ^ 2 := (Real.sq_sqrt hK_pos.le).symm
            field_simp [hK_pos.ne', hsqrt_pos.ne']
            nlinarith [Real.sq_sqrt hK_pos.le]
    have hinv : (13 * 10 ^ 16 : ℝ) / Real.sqrt (K : ℝ) ≤ ε / 6 := by
      rw [div_le_iff₀ hsqrt_pos]
      have h1 := (div_lt_iff₀ hε).mp hsqrtK_gt
      linarith
    calc (10 ^ 16 : ℝ) * ((K : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (K : ℝ) ^ 4 + Real.sqrt (n : ℝ) / (K : ℝ) ^ 2)
        ≤ (10 ^ 16 : ℝ) * (1 / Real.sqrt (K : ℝ) + 8 / Real.sqrt (K : ℝ) + 4 / Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (13 * 10 ^ 16 : ℝ) / Real.sqrt (K : ℝ) := by ring
      _ ≤ ε / 6 := hinv
  have hRG_all : ∀ m : ℕ, 1 ≤ m → f (m ^ 2 * n) ≤ c_star + ε / 3 := by
    intro m hm
    have h1 := deficit_renorm_le hn1 hm hK4
    change f (m ^ 2 * n) ≤ f n + _ at h1
    linarith
  -- Step continuity from `m² n` to any `N`
  obtain ⟨Cs, hCs, hstep⟩ := deficit_step_log_bound
  let B4 : ℝ := (400 * Cs * Real.sqrt (n : ℝ) / ε) ^ 4
  obtain ⟨Nstep0, hNstep0⟩ := exists_nat_gt B4
  let N0 : ℕ := max (max Nlo (n + 2)) (Nstep0 + 2)
  refine ⟨N0, fun N hN => ?_⟩
  have hN_lo : Nlo ≤ N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hN_n : n + 2 ≤ N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hN_step : Nstep0 + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlow : c_star - ε / 2 < f N := lt_of_lt_of_le hL0_gt (hNlo N hN_lo)
  -- Approximate `N` from below by `m² * n`
  let m : ℕ := Nat.sqrt (N / n)
  have hm1 : 1 ≤ m := by
    have hq : 1 ≤ N / n := Nat.div_pos (by omega) (by omega)
    exact Nat.le_sqrt.mpr (by simpa using hq)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmn_le : m ^ 2 * n ≤ N := by
    have h1 : m * m ≤ N / n := Nat.sqrt_le (N / n)
    have h2 : (N / n) * n ≤ N := Nat.div_mul_le_self N n
    calc m ^ 2 * n = (m * m) * n := by ring
      _ ≤ (N / n) * n := Nat.mul_le_mul_right n h1
      _ ≤ N := h2
  have hmn_gt : N < (m + 1) ^ 2 * n := by
    have h1 : N / n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (N / n)
    have h2 : N < (N / n + 1) * n := by
      have := Nat.div_add_mod N n
      have hmod : N % n < n := Nat.mod_lt N (by omega)
      nlinarith
    have h3 : N / n + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc N < (N / n + 1) * n := h2
      _ ≤ (m + 1) ^ 2 * n := Nat.mul_le_mul_right n h3
  have hgap : N - m ^ 2 * n ≤ 3 * m * n := by
    have h1 : (m + 1) ^ 2 * n = m ^ 2 * n + (2 * m + 1) * n := by ring
    have h2 : 2 * m + 1 ≤ 3 * m := by omega
    have z := Nat.mul_le_mul_right n h2
    rw [h1] at hmn_gt
    omega
  have hlip := deficit_interval_lip hCs hstep hmn_le
  have hdef_nn : 0 ≤ deficit (m ^ 2 * n) := (energyDeficit_two_sided (by nlinarith)).1
  have hmain_div : deficit (m ^ 2 * n) / (N : ℝ) ≤ f (m ^ 2 * n) := by
    dsimp [f]
    exact div_le_div_of_nonneg_left hdef_nn (by exact_mod_cast (by nlinarith : 0 < m ^ 2 * n))
      (by exact_mod_cast hmn_le)
  -- Bound `|deficit N - deficit (m² n)| / N ≤ ε / 6`
  have herr_div : |deficit N - deficit (m ^ 2 * n)| / (N : ℝ) ≤ ε / 6 := by
    have hm_lower : Real.sqrt (N : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ (m : ℝ) := by
      have h4 : (N : ℝ) ≤ 4 * (m : ℝ) ^ 2 * (n : ℝ) := by
        have hZ : N ≤ 4 * m ^ 2 * n := by
          have : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
          nlinarith
        exact_mod_cast hZ
      rw [div_le_iff₀ (by positivity)]
      have hsq : (Real.sqrt (N : ℝ)) ^ 2 ≤ ((m : ℝ) * (2 * Real.sqrt (n : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt hN_pos.le, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hlog_bd : Real.log ((N : ℝ) + 2) ≤ 4 * Real.sqrt (Real.sqrt ((N : ℝ) + 2)) :=
      log_le_four_sqrt_sqrt (by linarith)
    have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have h4th : Real.sqrt (Real.sqrt ((N : ℝ) + 2)) ≤ 2 * Real.sqrt (Real.sqrt (N : ℝ)) := by
      have h1 : Real.sqrt ((N : ℝ) + 2) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hsq : Real.sqrt ((N : ℝ) + 2) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hN_pos.le]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have h2 : Real.sqrt (Real.sqrt ((N : ℝ) + 2)) ≤ Real.sqrt (2 * Real.sqrt (N : ℝ)) :=
        Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (2 * Real.sqrt (N : ℝ)) ≤ 2 * Real.sqrt (Real.sqrt (N : ℝ)) := by
        have hsq : Real.sqrt (2 * Real.sqrt (N : ℝ)) ^ 2 ≤ (2 * Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          linarith [Real.sqrt_nonneg (N : ℝ)]
        exact le_of_sq_le_sq hsq (by positivity)
      exact h2.trans h3
    have hqN : 400 * Cs * Real.sqrt (n : ℝ) / ε < Real.sqrt (Real.sqrt (N : ℝ)) := by
      have hN_gt : B4 < (N : ℝ) := hNstep0.trans (by exact_mod_cast (by omega : Nstep0 < N))
      have h1 : (400 * Cs * Real.sqrt (n : ℝ) / ε) ^ 2 < Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (400 * Cs * Real.sqrt (n : ℝ) / ε) ^ 2)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        dsimp [B4] at hN_gt; linarith [show ((400 * Cs * Real.sqrt (n : ℝ) / ε) ^ 2) ^ 2 = (400 * Cs * Real.sqrt (n : ℝ) / ε) ^ 4 by ring]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 400 * Cs * Real.sqrt (n : ℝ) / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hgapR : ((N - m ^ 2 * n : ℕ) : ℝ) ≤ 3 * (m : ℝ) * (n : ℝ) := by exact_mod_cast hgap
    have hmnR : (m : ℝ) ^ 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmn_le
    have hss_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    calc |deficit N - deficit (m ^ 2 * n)| / (N : ℝ)
        ≤ (((N - m ^ 2 * n : ℕ) : ℝ) * Cs * Real.log ((N : ℝ) + 2)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hlip hN_pos.le
      _ ≤ (3 * (m : ℝ) * (n : ℝ) * Cs * (8 * Real.sqrt (Real.sqrt (N : ℝ)))) / ((m : ℝ) ^ 2 * (n : ℝ)) := by
          have hnum : ((N - m ^ 2 * n : ℕ) : ℝ) * Cs * Real.log ((N : ℝ) + 2) ≤
              3 * (m : ℝ) * (n : ℝ) * Cs * (8 * Real.sqrt (Real.sqrt (N : ℝ))) := by
            have h1 : ((N - m ^ 2 * n : ℕ) : ℝ) * Cs ≤ 3 * (m : ℝ) * (n : ℝ) * Cs :=
              mul_le_mul_of_nonneg_right hgapR hCs.le
            have h2 : Real.log ((N : ℝ) + 2) ≤ 8 * Real.sqrt (Real.sqrt (N : ℝ)) := by linarith
            have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
            exact mul_le_mul h1 h2 hlog_nn (by positivity)
          exact (div_le_div_of_nonneg_right hnum hN_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hmnR)
      _ = (24 * Cs * Real.sqrt (Real.sqrt (N : ℝ))) / (m : ℝ) := by
          field_simp [hm_pos.ne', hn_pos.ne']; ring
      _ ≤ (24 * Cs * Real.sqrt (Real.sqrt (N : ℝ))) / (Real.sqrt (N : ℝ) / (2 * Real.sqrt (n : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hm_lower
      _ = (48 * Cs * Real.sqrt (n : ℝ)) / Real.sqrt (Real.sqrt (N : ℝ)) := by
          have hsN : Real.sqrt (N : ℝ) = Real.sqrt (Real.sqrt (N : ℝ)) ^ 2 :=
            (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
          field_simp [hss_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
          nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (N : ℝ))]
      _ ≤ ε / 6 := by
          rw [div_le_iff₀ hss_pos]
          have h1 := (div_lt_iff₀ hε).mp hqN
          linarith only [h1,show (0:ℝ) ≤ Cs*Real.sqrt n by positivity]
  have hhigh : f N ≤ c_star + ε / 2 := by
    have hsplit : f N ≤ deficit (m ^ 2 * n) / (N : ℝ) + |deficit N - deficit (m ^ 2 * n)| / (N : ℝ) := by
      dsimp [f]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      linarith [le_abs_self (deficit N - deficit (m ^ 2 * n))]
    linarith [hRG_all m hm1, hmain_div, herr_div]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Exact Cesàro limit of price discrepancy and linear asymptotic of capacity excess -/

/-- Exact Cesàro limit of price discrepancy `(1/N) ∑_{j<N} (price j - j q(0)) → (q(0) - c_*) / 2`. -/
theorem cesaro_price_tendsto {c_star : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ => deficit n / (n : ℝ)) Filter.atTop (nhds c_star)) :
    Filter.Tendsto (fun N : ℕ => (∑ j ∈ range N, ((price j : ℝ) - (j : ℝ) * q 0)) / (N : ℝ))
      Filter.atTop (nhds ((q 0 - c_star) / 2)) := by
  have hlim : Filter.Tendsto (fun N : ℕ => (q 0 - deficit N / (N : ℝ)) / 2)
      Filter.atTop (nhds ((q 0 - c_star) / 2)) :=
    ((tendsto_const_nhds.sub hc).div_const 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum := price_sum_exact 0 N
  simp only [zero_add, deficit_zero, zero_sub] at hsum
  have heq : ∑ j ∈ Ico 0 N, ((price j : ℝ) - (j : ℝ) * q 0) =
      ∑ j ∈ range N, ((price j : ℝ) - (j : ℝ) * q 0) := by
    congr 1; ext z; simp
  rw [heq] at hsum
  rw [div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0) hN_pos.ne',sub_mul,div_mul_cancel₀ _ hN_pos.ne']
  linarith only [hsum]

/-- Exact linear asymptotic of the pure discrete-geometry integer capacity excess:
`(Phi k - k² / q(0)) / k → c_* / q(0)`. -/
theorem capacity_excess_tendsto {c_star : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ => deficit n / (n : ℝ)) Filter.atTop (nhds c_star)) :
    Filter.Tendsto (fun k : ℕ => ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) / (k : ℝ))
      Filter.atTop (nhds (c_star / q 0)) := by
  have hq0_pos : 0 < q 0 := q0_pos
  obtain ⟨Csl, hCsl, hslope⟩ := capacity_slope_log
  let nk : ℕ → ℕ := fun k => (jumpTime (k : ℤ)).toNat
  have hnk_close : ∀ k : ℕ, |(nk k : ℝ) - (k : ℝ) / q 0| ≤
      (Csl / 2) * Real.log ((k : ℝ) + 2) + 1 / (2 * q 0) := by
    intro k
    have hnk_eq : (nk k : ℤ) = jumpTime (k : ℤ) := Int.toNat_of_nonneg (by linarith [jumpTime_pos k])
    have h1 := hslope k
    have qz := two_mul_jumpTime (k:ℤ)
    rw [← hnk_eq] at qz
    have w : 2*(nk k:ℝ) = (Phi ((k:ℤ)+1):ℝ)-(Phi (k:ℤ):ℝ) := by exact_mod_cast qz
    rw [← w] at h1
    have h2 := h1

    have hrew : (nk k : ℝ) - (k : ℝ) / q 0 =
        (2 * (nk k : ℝ) - (2 * (k : ℝ) + 1) / q 0) / 2 + 1 / (2 * q 0) := by
      field_simp [hq0_pos.ne']; ring
    rw [hrew]
    have htri := abs_add_le ((2 * (nk k : ℝ) - (2 * (k : ℝ) + 1) / q 0) / 2) (1 / (2 * q 0))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < 1 / (2 * q 0))] at htri
    linarith
  have hnk_ratio : Filter.Tendsto (fun k : ℕ => (nk k : ℝ) / (k : ℝ)) Filter.atTop (nhds (1 / q 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K0, hK0⟩ := exists_nat_gt (((8 * Csl + 8 / q 0) / ε) ^ 4)
    refine ⟨max K0 2, fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hrew : (nk k : ℝ) / (k : ℝ) - 1 / q 0 = ((nk k : ℝ) - (k : ℝ) / q 0) / (k : ℝ) := by
      field_simp [hk_pos.ne', hq0_pos.ne']
    rw [Real.dist_eq, hrew, abs_div, abs_of_pos hk_pos]
    have hlog := log_le_four_sqrt_sqrt (x := (k : ℝ) + 2) (by linarith)
    have h4th : Real.sqrt (Real.sqrt ((k : ℝ) + 2)) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
      have hk2R : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith only [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
      have h1 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt (k : ℝ) := by
        have hsq : Real.sqrt ((k : ℝ) + 2) ^ 2 ≤ (2 * Real.sqrt (k : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hk_pos.le]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (2 * Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
        have hsq : Real.sqrt (2 * Real.sqrt (k : ℝ)) ^ 2 ≤ (2 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          linarith [Real.sqrt_nonneg (k : ℝ)]
        exact le_of_sq_le_sq hsq (by positivity)
      exact h2.trans h3
    have hss_pos : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
    have hss_ge1 : 1 ≤ Real.sqrt (Real.sqrt (k : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hk1)
    have hss_gt : (8 * Csl + 8 / q 0) / ε < Real.sqrt (Real.sqrt (k : ℝ)) := by
      have hlt : ((8 * Csl + 8 / q 0) / ε) ^ 4 < (k : ℝ) :=
        hK0.trans_le (by exact_mod_cast le_trans (le_max_left K0 2) hk)
      have h1 : ((8 * Csl + 8 / q 0) / ε) ^ 2 < Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ((8 * Csl + 8 / q 0) / ε) ^ 2)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        linarith [show (((8 * Csl + 8 / q 0) / ε) ^ 2) ^ 2 = ((8 * Csl + 8 / q 0) / ε) ^ 4 by ring]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (8 * Csl + 8 / q 0) / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hnum : |(nk k : ℝ) - (k : ℝ) / q 0| ≤ (4 * Csl + 1 / q 0) * Real.sqrt (Real.sqrt (k : ℝ)) := by
      have h1 := hnk_close k
      have h2 : Real.log ((k : ℝ) + 2) ≤ 8 * Real.sqrt (Real.sqrt (k : ℝ)) := by linarith
      have y1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Csl/2 by positivity)
      have y2 := mul_le_mul_of_nonneg_left hss_ge1 (show (0:ℝ) ≤ 1/q 0 by positivity)
      have y3 : 1 / (2*q 0) = (1/q 0)/2 := by ring
      linarith only [h1,y1,y2,y3,show (0:ℝ) ≤ 1/q 0 by positivity]
    have hden : Real.sqrt (Real.sqrt (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc |(nk k : ℝ) - (k : ℝ) / q 0| / (k : ℝ)
        ≤ ((4 * Csl + 1 / q 0) * Real.sqrt (Real.sqrt (k : ℝ))) / (Real.sqrt (Real.sqrt (k : ℝ)) ^ 2) :=
          (div_le_div_of_nonneg_right hnum hk_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = (4 * Csl + 1 / q 0) / Real.sqrt (Real.sqrt (k : ℝ)) := by field_simp [hss_pos.ne']
      _ < ε := by
          rw [div_lt_iff₀ hss_pos]
          have h1 := (div_lt_iff₀ hε).mp hss_gt
          linarith only [h1,hCsl,show (0:ℝ) < 1/q 0 by positivity,show 8/q 0=8*(1/q 0) by ring]
  have hnk_atTop : Filter.Tendsto nk Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have h1 := Metric.tendsto_atTop.mp hnk_ratio (1 / (2 * q 0)) (by positivity)
    obtain ⟨K1, hK1⟩ := h1
    obtain ⟨K2, hK2⟩ := exists_nat_gt (2 * q 0 * (M : ℝ))
    refine ⟨max (max K1 K2) 1, fun k hk => ?_⟩
    have hk1 : K1 ≤ k := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hk
    have hk2 : K2 ≤ k := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right _ _) hk; omega : 0 < k)
    have hdist := hK1 k hk1
    rw [Real.dist_eq, abs_lt] at hdist
    have hlo : 1 / (2 * q 0) < (nk k : ℝ) / (k : ℝ) := by
      have : 1 / q 0 - 1 / (2 * q 0) = 1 / (2 * q 0) := by field_simp [hq0_pos.ne']; ring
      linarith
    have hnk_gt : (k : ℝ) / (2 * q 0) < (nk k : ℝ) := by
      have := (lt_div_iff₀ hk_pos).mp hlo
      linarith [show 1 / (2 * q 0) * (k : ℝ) = (k : ℝ) / (2 * q 0) by ring]
    have hM_lt : (M : ℝ) < (nk k : ℝ) := by
      have hK2R : 2 * q 0 * (M : ℝ) < (k : ℝ) := hK2.trans_le (by exact_mod_cast hk2)
      have := (lt_div_iff₀ (by positivity : 0 < 2 * q 0)).mpr (by linarith : (M : ℝ) * (2 * q 0) < (k : ℝ))
      linarith
    exact_mod_cast hM_lt.le
  -- Remainder `q 0 * (nk k - k / q 0)^2 / k → 0`
  have hrem_zero : Filter.Tendsto (fun k : ℕ => q 0 * ((nk k : ℝ) - (k : ℝ) / q 0) ^ 2 / (k : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let A : ℝ := 4 * Csl + 1 / q 0
    have hA_pos : 0 < A := by positivity
    obtain ⟨K0, hK0⟩ := exists_nat_gt ((q 0 * A ^ 2 / ε) ^ 2)
    refine ⟨max K0 2, fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hlog := log_le_four_sqrt_sqrt (x := (k : ℝ) + 2) (by linarith)
    have h4th : Real.sqrt (Real.sqrt ((k : ℝ) + 2)) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
      have hk2R : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith only [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
      have h1 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt (k : ℝ) := by
        have hsq : Real.sqrt ((k : ℝ) + 2) ^ 2 ≤ (2 * Real.sqrt (k : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hk_pos.le]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (2 * Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
        have hsq : Real.sqrt (2 * Real.sqrt (k : ℝ)) ^ 2 ≤ (2 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          linarith [Real.sqrt_nonneg (k : ℝ)]
        exact le_of_sq_le_sq hsq (by positivity)
      exact h2.trans h3
    have hss_ge1 : 1 ≤ Real.sqrt (Real.sqrt (k : ℝ)) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ k)))
    have hclose : |(nk k : ℝ) - (k : ℝ) / q 0| ≤ A * Real.sqrt (Real.sqrt (k : ℝ)) := by
      have h1 := hnk_close k
      have h2 : Real.log ((k : ℝ) + 2) ≤ 8 * Real.sqrt (Real.sqrt (k : ℝ)) := by linarith
      dsimp [A]
      have y1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Csl/2 by positivity)
      have y2 := mul_le_mul_of_nonneg_left hss_ge1 (show (0:ℝ) ≤ 1/q 0 by positivity)
      have y3 : 1 / (2*q 0) = (1/q 0)/2 := by ring
      linarith only [h1,y1,y2,y3,show (0:ℝ) ≤ 1/q 0 by positivity]
    have hsq : ((nk k : ℝ) - (k : ℝ) / q 0) ^ 2 ≤ A ^ 2 * Real.sqrt (k : ℝ) := by
      rw [← sq_abs]
      calc |(nk k : ℝ) - (k : ℝ) / q 0| ^ 2 ≤ (A * Real.sqrt (Real.sqrt (k : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hclose 2
        _ = A ^ 2 * Real.sqrt (k : ℝ) := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hs_gt : q 0 * A ^ 2 / ε < Real.sqrt (k : ℝ) := by
      have hlt : (q 0 * A ^ 2 / ε) ^ 2 < (k : ℝ) :=
        hK0.trans_le (by exact_mod_cast le_trans (le_max_left K0 2) hk)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ q 0 * A ^ 2 / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    calc q 0 * ((nk k : ℝ) - (k : ℝ) / q 0) ^ 2 / (k : ℝ)
        ≤ q 0 * (A ^ 2 * Real.sqrt (k : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hq0_pos.le) hk_pos.le
      _ = q 0 * A ^ 2 / Real.sqrt (k : ℝ) := by
          have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
          field_simp [hk_pos.ne', hs_pos.ne']
          nlinarith [Real.sq_sqrt hk_pos.le]
      _ < ε := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hk_pos)]
          have h1 := (div_lt_iff₀ hε).mp hs_gt
          linarith
  have hprod : Filter.Tendsto (fun k : ℕ => (deficit (nk k) / (nk k : ℝ)) * ((nk k : ℝ) / (k : ℝ)) -
      q 0 * ((nk k : ℝ) - (k : ℝ) / q 0) ^ 2 / (k : ℝ)) Filter.atTop (nhds (c_star * (1 / q 0) - 0)) :=
    ((hc.comp hnk_atTop).mul hnk_ratio).sub hrem_zero
  rw [mul_one_div, sub_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < (nk k : ℝ) := by
    have h1 := jumpTime_pos k
    have h2 : (nk k : ℤ) = jumpTime (k : ℤ) := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast (by omega : 0 < nk k)
  have hpyth := capacity_excess_identity k
  change (Phi (k:ℤ):ℝ)-(k:ℝ)^2/q 0 + q 0*((nk k:ℝ)-(k:ℝ)/q 0)^2 = deficit (nk k) at hpyth
  change deficit (nk k) / (nk k:ℝ)*((nk k:ℝ)/k) -
    q 0*((nk k:ℝ)-(k:ℝ)/q 0)^2/k = ((Phi (k:ℤ):ℝ)-(k:ℝ)^2/q 0)/k
  have eq : deficit (nk k) / (nk k:ℝ)*((nk k:ℝ)/k) = deficit (nk k)/k := by field_simp
  rw [eq,← sub_div]
  congr 1
  linarith only [hpyth]


end RotorLog
end
#print axioms RotorLog.deficit_ratio_tendsto
#print axioms RotorLog.cesaro_price_tendsto
#print axioms RotorLog.capacity_excess_tendsto
