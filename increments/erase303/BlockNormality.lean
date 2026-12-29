import Normality
/-!
# Unconditional full base-10 normality of the OEIS A303462 digit stream

Liuning Peng (Magicalliuning), with Antigravity (continuing from OpenAI Codex).
Uses `free_fiber_bound` (`WindowCounts.lean`), `exp_markov_disjoint` and
`simple_normality` (`Normality.lean`) to prove that every finite decimal word
`u : Fin k → Fin 10` occurs in the true greedy digit stream `D` with exact
asymptotic frequency `10^(-k)`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Filter Topology
namespace Suffix303
noncomputable section
open scoped Classical

/-- Count of occurrences of the length-`k` decimal word `u` starting at `i < M`. -/
def wordCount {k : ℕ} (u : Fin k → Fin 10) (M : ℕ) : ℕ :=
  ((Finset.range M).filter fun i => ∀ j : Fin k, D (i + j.val) = (u j).val).card

/-- Forced-lane pattern predicate shifted by `shift ∈ {0, 1}`. -/
def forcedHit {kd : ℕ} (shift : ℕ) (ud : Fin kd → Fin 10) (t : ℕ) : Prop :=
  ∀ b : Fin kd, D (t + shift + b.val) = (ud b).val

/-- Mixed pattern: `uf` on odd positions `2*(t+a)+1` and `ud` on forced positions `t+shift+b`. -/
def mixedHit {kf kd : ℕ} (shift : ℕ) (uf : Fin kf → Fin 10) (ud : Fin kd → Fin 10) (t : ℕ) : Prop :=
  (∀ a : Fin kf, D (2 * (t + a.val) + 1) = (uf a).val) ∧ forcedHit shift ud t

/-- Alignment of `freeDigits p o v` with the absolute odd digit stream. -/
theorem freeDigits_eq_D {p o v : ℕ} (hspace : o + 2 * v ≤ (W p).length) (j : Fin (v - 1)) :
    (freeDigits p o v j).val = D (2 * ((cut p + o + 1) / 2 + j.val + (1 - (cut p + o) % 2)) + 1) := by
  unfold freeDigits
  dsimp only
  rw [← digit p _ (by omega)]
  congr 1
  omega

/-- Alignment of `forcedWindow p o v` with the half-scale stream `D`. -/
theorem forcedWindow_eq_D (p o v : ℕ) (j : Fin v) :
    forcedWindow p o v j = D ((cut p + o + 1) / 2 + j.val) := rfl

private theorem ten_pow_le_two_pow_four' (a : ℕ) : 10 ^ a ≤ 2 ^ (4 * a) := by
  rw [show 2 ^ (4 * a) = (2 ^ 4) ^ a by rw [← pow_mul], show (2 : ℕ) ^ 4 = 16 by decide]
  exact Nat.pow_le_pow_left (by decide) a

/-- Conditional concentration: among `t < M/2` where the forced pattern `ud` matches
at `t + shift .. t + shift + kd - 1`, the free pattern `uf` matches at
`2*t+1, 2*(t+1)+1, ..., 2*(t+kf-1)+1` with asymptotic density `10^(-kf)`. -/
theorem mixed_pattern_close {kf kd : ℕ} (hkf : 0 < kf) (shift : ℕ) (_hshift : shift ≤ 1)
    (uf : Fin kf → Fin 10) (ud : Fin kd → Fin 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M ≥ M₀,
      |(((Finset.range (M / 2)).filter (mixedHit shift uf ud)).card : ℝ) -
        (((Finset.range (M / 2)).filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf| ≤
        ε * ((M / 2 : ℕ) : ℝ) := by
  let Bw : ℕ := max kf (kd + shift) + 2
  have hBw2 : 2 ≤ Bw := by dsimp [Bw]; omega
  have hkf_pos_r : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hkf
  have hεk : 0 < ε / (4 * (kf : ℝ)) := by positivity
  obtain ⟨ρ, ρpos, ρlt, hmarkov⟩ := exp_markov_disjoint (k := kf) uf hεk
  -- Asymptotic smallness terms at dyadic scale `s = Nat.log 2 M`.
  have hbad_small : ∀ᶠ s : ℕ in atTop,
      (880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) *
        ρ ^ (Nat.sqrt s + 1) < ε / 8 := by
    have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * ρ ^ n) atTop (nhds 0) := by
      have hinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.mpr ⟨ρpos, ρlt⟩
      simpa only [inv_pow, inv_inv, div_eq_mul_inv] using
        tendsto_pow_const_div_const_pow_of_one_lt 3 hinv
    have hsqrt : Tendsto (fun s : ℕ => Nat.sqrt s + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨K * K, fun s hs => by have := Nat.le_sqrt.mpr hs; omega⟩
    have hev := (hdec.comp hsqrt).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (8 * (880 * (kf : ℝ)) * 4)))
    filter_upwards [hev, eventually_ge_atTop 16] with s hs hs16
    have hs_le : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
      exact_mod_cast (show s ≤ (Nat.sqrt s + 1) ^ 2 by nlinarith)
    have h2s : 2 * (s : ℝ) + 9 ≤ 4 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ s := by exact_mod_cast hs16
      linarith
    have hlt : ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 3 * ρ ^ (Nat.sqrt s + 1) <
        ε / (8 * (880 * (kf : ℝ)) * 4) := hs
    calc
      (880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) *
          ρ ^ (Nat.sqrt s + 1)
          ≤ (880 : ℝ) * (kf : ℝ) * (4 * ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2) *
            ((Nat.sqrt s + 1 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) := by
            have hnn : (0 : ℝ) ≤ (880 : ℝ) * (kf : ℝ) := by positivity
            have hrnn : (0 : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) * ρ ^ (Nat.sqrt s + 1) := by positivity
            have h1 := mul_le_mul_of_nonneg_left h2s hnn
            have h2 := mul_le_mul_of_nonneg_right h1 hrnn
            linarith
      _ = (880 * (kf : ℝ) * 4) * (((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 3 * ρ ^ (Nat.sqrt s + 1)) := by ring
      _ < (880 * (kf : ℝ) * 4) * (ε / (8 * (880 * (kf : ℝ)) * 4)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 8 := by field_simp
  have hinv_sqrt : ∀ᶠ s : ℕ in atTop,
      ((Bw : ℝ) + 1) / ((Nat.sqrt s + 2 : ℕ) : ℝ) < ε / 32 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (32 * ((Bw : ℝ) + 1) / ε)
    refine eventually_atTop.mpr ⟨K * K, fun s hs => ?_⟩
    have hsq : K ≤ Nat.sqrt s := Nat.le_sqrt.mpr hs
    have hgt : 32 * ((Bw : ℝ) + 1) / ε < ((Nat.sqrt s + 2 : ℕ) : ℝ) := by
      have : (K : ℝ) ≤ Nat.sqrt s := by exact_mod_cast hsq
      push_cast; linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have hshort_ev : ∀ᶠ s : ℕ in atTop,
      (((2 * (Nat.sqrt s + 2) + 2) * 10 ^ (2 * (Nat.sqrt s + 2) + 2) : ℕ) : ℝ) <
        (ε / 64) * (2 : ℝ) ^ s := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun s : ℕ => s / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨2 * K, fun s hs => by omega⟩
    have hev := (hdec.comp h2).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 512))
    have hdom : ∀ᶠ s : ℕ in atTop, 8 * (2 * (Nat.sqrt s + 2) + 2) ≤ s := by
      filter_upwards [eventually_ge_atTop (10000 : ℕ)] with s hs
      have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      have hge : 100 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
      nlinarith
    filter_upwards [hev, hdom, eventually_ge_atTop 100] with s hs_ev hs_dom hs100
    have h10 : 10 ^ (2 * (Nat.sqrt s + 2) + 2) ≤ 2 ^ (s / 2) :=
      (ten_pow_le_two_pow_four' _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2sp : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ s := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hlin : ((2 * (Nat.sqrt s + 2) + 2 : ℕ) : ℝ) ≤ 8 * ((s / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (Nat.sqrt s + 2) + 2 ≤ 8 * (s / 2) by omega)
    have hd : ((s / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s / 2) < ε / 512 := by simpa [pow_one] using hs_ev
    rw [div_lt_iff₀ (by positivity)] at hd
    have h10r : (10 ^ (2 * (Nat.sqrt s + 2) + 2) : ℝ) ≤ (2 : ℝ) ^ (s / 2) := by exact_mod_cast h10
    push_cast
    calc
      (2 * ((Nat.sqrt s : ℝ) + 2) + 2) * (10 : ℝ) ^ (2 * (Nat.sqrt s + 2) + 2)
          ≤ (8 * ((s / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (s / 2) :=
            mul_le_mul (by push_cast at hlin; linarith) h10r (by positivity) (by positivity)
      _ = 8 * (((s / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (s / 2)) := by ring
      _ < 8 * (((ε / 512) * (2 : ℝ) ^ (s / 2)) * (2 : ℝ) ^ (s / 2)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd (by positivity)) (by norm_num)
      _ = (ε / 64) * ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2)) := by ring
      _ ≤ (ε / 64) * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_left h2sp (by positivity)
  have hN_ev : ∀ᶠ s : ℕ in atTop,
      ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ) < (ε / 128) * (2 : ℝ) ^ s ∧
      ((Nat.sqrt s + 4 : ℕ) : ℝ) / ((s / 8 : ℕ) : ℝ) < ε / 128 := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun s : ℕ => s / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun K => ⟨2 * K, fun s hs => by omega⟩
    have hev1 := (hdec.comp h2).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 512))
    obtain ⟨K, hK⟩ := exists_nat_gt (5120 / ε)
    filter_upwards [hev1, eventually_ge_atTop (max (K * K) 100)] with s hs1 hsK
    have hs100 : 100 ≤ s := le_trans (le_max_right _ _) hsK
    have hsqK : K ≤ Nat.sqrt s := Nat.le_sqrt.mpr (le_trans (le_max_left _ _) hsK)
    constructor
    · have h10 : 10 ^ (s / 8) ≤ 2 ^ (s / 2) :=
        (ten_pow_le_two_pow_four' (s / 8)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h2sp : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ s := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hlin : ((Nat.sqrt s + 4 : ℕ) : ℝ) ≤ 4 * ((s / 2 : ℕ) : ℝ) := by
        have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
        have hge : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        have hmul : 10 * Nat.sqrt s ≤ s := (Nat.mul_le_mul_right _ hge).trans hsq
        exact_mod_cast (show Nat.sqrt s + 4 ≤ 4 * (s / 2) by omega)
      have hd : ((s / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s / 2) < ε / 512 := by simpa [pow_one] using hs1
      rw [div_lt_iff₀ (by positivity)] at hd
      have h10r : (10 ^ (s / 8) : ℝ) ≤ (2 : ℝ) ^ (s / 2) := by exact_mod_cast h10
      calc
        ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ)
            ≤ (4 * ((s / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (s / 2) :=
              mul_le_mul hlin h10r (by positivity) (by positivity)
        _ = 4 * (((s / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (s / 2)) := by ring
        _ < 4 * (((ε / 512) * (2 : ℝ) ^ (s / 2)) * (2 : ℝ) ^ (s / 2)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd (by positivity)) (by norm_num)
        _ = (ε / 128) * ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2)) := by ring
        _ ≤ (ε / 128) * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_left h2sp (by positivity)
    · have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      have hs8 : (Nat.sqrt s * Nat.sqrt s) / 16 ≤ s / 8 := by omega
      have hnum : ((Nat.sqrt s + 4 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt s : ℝ) := by
        have hge : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast (show Nat.sqrt s + 4 ≤ 2 * Nat.sqrt s by omega)
      have hden : (Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20 ≤ ((s / 8 : ℕ) : ℝ) := by
        have : Nat.sqrt s * Nat.sqrt s ≤ 20 * (s / 8) := by omega
        have : (Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) ≤ 20 * ((s / 8 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hsq_pos : (0 : ℝ) < Nat.sqrt s := by
        have : 10 ≤ Nat.sqrt s := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast (show 0 < Nat.sqrt s by omega)
      have hgt : 5120 / ε < (Nat.sqrt s : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hsqK)
      have hfrac : 2 * (Nat.sqrt s : ℝ) / ((Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20) < ε / 128 := by
        have heq : 2 * (Nat.sqrt s : ℝ) / ((Nat.sqrt s : ℝ) * (Nat.sqrt s : ℝ) / 20) = 40 / (Nat.sqrt s : ℝ) := by
          field_simp; ring
        rw [heq, div_lt_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 128)]
        have := (div_lt_iff₀ hε).mp hgt
        linarith
      exact lt_of_le_of_lt (div_le_div₀ (by positivity) hnum (by positivity) hden) hfrac
  have htail_ev : ∀ᶠ s : ℕ in atTop,
      ((2 * s + 10 : ℕ) : ℝ) < (ε / 64) * (2 : ℝ) ^ s := by
    have hdec := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have hev := hdec.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 256))
    filter_upwards [hev, eventually_ge_atTop 10] with s hs hs10
    have hd : (s : ℝ) / (2 : ℝ) ^ s < ε / 256 := by simpa [pow_one] using hs
    rw [div_lt_iff₀ (by positivity)] at hd
    have : ((2 * s + 10 : ℕ) : ℝ) ≤ 4 * (s : ℝ) := by
      exact_mod_cast (show 2 * s + 10 ≤ 4 * s by omega)
    linarith
  have hv_big : ∀ᶠ s : ℕ in atTop, Bw + 1 ≤ Nat.sqrt s + 2 := by
    refine eventually_atTop.mpr ⟨Bw * Bw, fun s hs => ?_⟩
    have := Nat.le_sqrt.mpr hs
    omega
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hbad_small.and (hinv_sqrt.and (hshort_ev.and (hN_ev.and (htail_ev.and (hv_big.and (eventually_ge_atTop 100)))))))
  refine ⟨2 ^ S₀, le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by have := (hS₀ S₀ le_rfl).2.2.2.2.2.2; omega)), ?_⟩
  intro M hM
  have h2S_ge : 4 ≤ 2 ^ S₀ := le_trans (by decide : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by have := (hS₀ S₀ le_rfl).2.2.2.2.2.2; omega))
  let s := Nat.log 2 M
  have hS₀s : S₀ ≤ s := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hM
  have h2s_le : 2 ^ s ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) M
  obtain ⟨hbad_s, hinv_s, hshort_s, ⟨hN1_s, hN2_s⟩, htail_s, hv_ge, hs100⟩ := hS₀ s hS₀s
  let v := Nat.sqrt s + 2
  have vpos : 0 < v := by dsimp [v]; omega
  have hBw_le : Bw + 1 ≤ v := hv_ge
  let N := Nat.findGreatest (fun k => cut k ≤ M) M
  have hcutN : cut N ≤ M :=
    Nat.findGreatest_spec (P := fun k => cut k ≤ M) (Nat.zero_le M) (by rw [cut0]; exact Nat.zero_le M)
  have hcutN1 : M < cut (N + 1) := by
    by_contra! h
    have e : N + 1 ≤ M := (longer_tape _).trans h
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest e h)
  have hw_le (p : ℕ) (hp : p ≤ N) : (W p).length ≤ 2 * s + 9 := by
    have ple : p ≤ 2 ^ (s + 1) := hp.trans ((longer_tape N).trans (hcutN.trans hM_lt.le))
    have := width_by_index ple
    omega
  have htail_len : M - cut N ≤ 2 * s + 9 := by
    have := add N
    have := hw_le N le_rfl
    omega
  -- Forced-start set inside `Fin (v - 1)` for parity `par ∈ {0, 1}` and residue class `c < kf`.
  let Tof (par : ℕ) (fwin : Fin v → ℕ) (c : Fin kf) : Finset (Fin (v - 1)) :=
    Finset.univ.filter fun j =>
      j.val % kf = c.val ∧
      let r := j.val + (1 - par)
      1 ≤ r ∧ r + Bw ≤ v ∧
      ∀ b : Fin kd, ∃ h : r + shift + b.val < v, fwin ⟨r + shift + b.val, h⟩ = (ud b).val
  have hTfit (par : ℕ) (fwin : Fin v → ℕ) (c : Fin kf) :
      ∀ j ∈ Tof par fwin c, j.val + kf ≤ v - 1 := by
    intro j hj
    have hspec := (Finset.mem_filter.mp hj).2.2
    dsimp only [Bw] at hspec
    omega
  have hTdisj (par : ℕ) (fwin : Fin v → ℕ) (c : Fin kf) :
      ∀ j₁ ∈ Tof par fwin c, ∀ j₂ ∈ Tof par fwin c, j₁ ≠ j₂ →
        j₁.val + kf ≤ j₂.val ∨ j₂.val + kf ≤ j₁.val := by
    intro j₁ hj₁ j₂ hj₂ hne
    have m1 : j₁.val % kf = c.val := (Finset.mem_filter.mp hj₁).2.1
    have m2 : j₂.val % kf = c.val := (Finset.mem_filter.mp hj₂).2.1
    have hv : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
    have h1 := Nat.div_add_mod j₁.val kf
    have h2 := Nat.div_add_mod j₂.val kf
    rcases lt_or_gt_of_ne (show j₁.val / kf ≠ j₂.val / kf by
      intro he; apply hv; rw [← h1, ← h2, he, m1, m2]) with hlt | hgt
    · left
      have hmul : kf * (j₁.val / kf + 1) ≤ kf * (j₂.val / kf) := Nat.mul_le_mul_left kf hlt
      rw [mul_add, mul_one] at hmul; omega
    · right
      have hmul : kf * (j₂.val / kf + 1) ≤ kf * (j₁.val / kf) := Nat.mul_le_mul_left kf hgt
      rw [mul_add, mul_one] at hmul; omega
  -- Bad window predicate over `(forcedWindow, freeDigits)`.
  let Bad (fwin : Fin v → ℕ) (g : Fin (v - 1) → Fin 10) : Prop :=
    ∃ par : Fin 2, ∃ c : Fin kf,
      (ε / (4 * (kf : ℝ))) * ((v - 1 : ℕ) : ℝ) ≤
        |(blockHit uf (Tof par.val fwin c) (hTfit par.val fwin c) g : ℝ) -
          ((Tof par.val fwin c).card : ℝ) / (10 : ℝ) ^ kf|
  let Mbad : ℕ := ⌊4 * (kf : ℝ) * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1)⌋₊
  have hMbad_le (fwin : Fin v → ℕ) : (Finset.univ.filter fun g => Bad fwin g).card ≤ Mbad := by
    have hsub : (Finset.univ.filter fun g => Bad fwin g) ⊆
        (Finset.univ : Finset (Fin 2 × Fin kf)).biUnion fun pc =>
          Finset.univ.filter fun g : Fin (v - 1) → Fin 10 =>
            (ε / (4 * (kf : ℝ))) * ((v - 1 : ℕ) : ℝ) ≤
              |(blockHit uf (Tof pc.1.val fwin pc.2) (hTfit pc.1.val fwin pc.2) g : ℝ) -
                ((Tof pc.1.val fwin pc.2).card : ℝ) / (10 : ℝ) ^ kf| := by
      intro g hg
      obtain ⟨par, c, hbad⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_biUnion.mpr ⟨(par, c), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
    have hreal : ((Finset.univ.filter fun g => Bad fwin g).card : ℝ) ≤
        4 * (kf : ℝ) * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1) := by
      calc
        ((Finset.univ.filter fun g => Bad fwin g).card : ℝ)
            ≤ ∑ pc : Fin 2 × Fin kf,
                ((Finset.univ.filter fun g : Fin (v - 1) → Fin 10 =>
                  (ε / (4 * (kf : ℝ))) * ((v - 1 : ℕ) : ℝ) ≤
                    |(blockHit uf (Tof pc.1.val fwin pc.2) (hTfit pc.1.val fwin pc.2) g : ℝ) -
                      ((Tof pc.1.val fwin pc.2).card : ℝ) / (10 : ℝ) ^ kf|).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _pc : Fin 2 × Fin kf, (2 * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1)) :=
              Finset.sum_le_sum fun pc _ =>
                hmarkov (v - 1) (Tof pc.1.val fwin pc.2)
                  (hTfit pc.1.val fwin pc.2) (hTdisj pc.1.val fwin pc.2)
        _ = 4 * (kf : ℝ) * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    exact Nat.le_floor hreal
  -- Tiled internal windows `(p, m)` with `p < N`, `o = m * (2 * v)`.
  let winIdx : Finset (ℕ × ℕ) :=
    (Finset.range N).biUnion fun p =>
      (Finset.range (((W p).length - 2) / (2 * v))).image fun m => (p, m)
  let isGoodWin (x : ℕ × ℕ) : Prop :=
    ¬ Bad (forcedWindow x.1 (x.2 * (2 * v)) v) (freeDigits x.1 (x.2 * (2 * v)) v)
  let goodWins : Finset (ℕ × ℕ) := winIdx.filter isGoodWin
  let badWins : Finset (ℕ × ℕ) := winIdx.filter fun x => ¬ isGoodWin x
  let Qof (x : ℕ × ℕ) : ℕ := (cut x.1 + x.2 * (2 * v) + 1) / 2
  let parOf (x : ℕ × ℕ) : ℕ := (cut x.1 + x.2 * (2 * v)) % 2
  let winSet (x : ℕ × ℕ) : Finset ℕ :=
    (Finset.Icc 1 (v - Bw)).image fun r => Qof x + r
  have hwin_room {x} (hx : x ∈ winIdx) :
      x.1 < N ∧ x.2 * (2 * v) + 2 * v + 2 ≤ (W x.1).length := by
    simp only [winIdx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨p, hp, m, hm, rfl⟩ := hx
    refine ⟨hp, ?_⟩
    have hmul : (m + 1) * (2 * v) ≤ (W p).length - 2 :=
      (Nat.mul_le_mul_right (2 * v) hm).trans (Nat.div_mul_le_self _ _)
    have hge : 2 ≤ (W p).length := by
      by_contra! hlt
      have : ((W p).length - 2) / (2 * v) = 0 := by
        rw [show (W p).length - 2 = 0 by omega, Nat.zero_div]
      omega
    rw [add_mul, one_mul] at hmul
    dsimp only
    omega
  have hwinSet_range {x} (hx : x ∈ winIdx) {t : ℕ} (ht : t ∈ winSet x) :
      cut x.1 + x.2 * (2 * v) ≤ 2 * t + 1 ∧
      2 * t + 1 < cut x.1 + x.2 * (2 * v) + 2 * v ∧
      t < M / 2 := by
    obtain ⟨hp, hr⟩ := hwin_room hx
    obtain ⟨r, hrmem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrmem
    have hc1 : cut x.1 + x.2 * (2 * v) + 2 * v < cut (x.1 + 1) := by rw [add]; omega
    have hM' : cut (x.1 + 1) ≤ M := (mono.monotone hp).trans hcutN
    dsimp only [Qof]
    refine ⟨by omega, by omega, by omega⟩
  have hwinSet_pw : (winIdx : Set (ℕ × ℕ)).PairwiseDisjoint winSet := by
    intro x₁ hx₁ x₂ hx₂ hne
    change Disjoint (winSet x₁) (winSet x₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨hp₁, hr₁⟩ := hwin_room hx₁
    obtain ⟨hp₂, hr₂⟩ := hwin_room hx₂
    have b₁ := hwinSet_range hx₁ ht₁
    have b₂ := hwinSet_range hx₂ ht₂
    have hc₁ : cut x₁.1 + x₁.2 * (2 * v) + 2 * v < cut (x₁.1 + 1) := by rw [add]; omega
    have hc₂ : cut x₂.1 + x₂.2 * (2 * v) + 2 * v < cut (x₂.1 + 1) := by rw [add]; omega
    have hp_eq : x₁.1 = x₂.1 := by
      rcases lt_trichotomy x₁.1 x₂.1 with hlt | he | hlt
      · have := mono.monotone (show x₁.1 + 1 ≤ x₂.1 from hlt); omega
      · exact he
      · have := mono.monotone (show x₂.1 + 1 ≤ x₁.1 from hlt); omega
    have hm_eq : x₁.2 = x₂.2 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hmul : (x₁.2 + 1) * (2 * v) ≤ x₂.2 * (2 * v) := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at hmul; rw [hp_eq] at b₁; omega
      · have hmul : (x₂.2 + 1) * (2 * v) ≤ x₁.2 * (2 * v) := Nat.mul_le_mul_right _ hgt
        rw [add_mul, one_mul] at hmul; rw [hp_eq] at b₁; omega
    exact hne (Prod.ext hp_eq hm_eq)
  have hwinSet_card {x} (_hx : x ∈ winIdx) : (winSet x).card = v - Bw := by
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => by omega), Nat.card_Icc]
    omega
  -- Correspondence between `forcedHit` / `mixedHit` on `winSet x` and `Tof` / `blockHit`.
  have hwin_forced_sum {x} (hx : x ∈ winIdx) :
      ((winSet x).filter (forcedHit shift ud)).card =
        ∑ c : Fin kf, (Tof (parOf x) (forcedWindow x.1 (x.2 * (2 * v)) v) c).card := by
    let fwin := forcedWindow x.1 (x.2 * (2 * v)) v
    let U := (Finset.univ : Finset (Fin kf)).biUnion fun c => Tof (parOf x) fwin c
    have hpw : ((Finset.univ : Finset (Fin kf)) : Set (Fin kf)).PairwiseDisjoint fun c => Tof (parOf x) fwin c := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j h₁ h₂
      exact hne (Fin.ext ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1))
    rw [← Finset.card_biUnion hpw]
    apply Finset.card_bij (fun t ht =>
      let r := t - Qof x
      (⟨r - (1 - parOf x), by
        have hmem := (Finset.mem_filter.mp ht).1
        obtain ⟨r', hr', he⟩ := Finset.mem_image.mp hmem
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr'
        dsimp only [parOf]; omega⟩ : Fin (v - 1)))
    · intro t ht
      obtain ⟨htw, hfh⟩ := Finset.mem_filter.mp ht
      obtain ⟨r, hrmem, rfl⟩ := Finset.mem_image.mp htw
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrmem
      let jval := r - (1 - parOf x)
      have hjlt : jval < v - 1 := by dsimp [jval, parOf]; omega
      let c : Fin kf := ⟨jval % kf, Nat.mod_lt _ hkf⟩
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩⟩
      · dsimp only [c, jval]; rw [Nat.add_sub_cancel_left]
      · dsimp only [jval, parOf]; rw [Nat.add_sub_cancel_left]; omega
      · dsimp only [jval, parOf]; rw [Nat.add_sub_cancel_left]; omega
      · intro b
        dsimp only
        rw [Nat.add_sub_cancel_left]
        have hlt_v : jval + (1 - parOf x) + shift + b.val < v := by dsimp only [jval, parOf, Bw] at *; omega
        refine ⟨hlt_v, ?_⟩
        dsimp only [fwin]
        rw [forcedWindow_eq_D]
        have := hfh b
        rwa [show (cut x.1 + x.2 * (2 * v) + 1) / 2 + (jval + (1 - parOf x) + shift + b.val) =
          Qof x + r + shift + b.val by dsimp only [Qof, jval, parOf]; omega]
    · intro t₁ ht₁ t₂ ht₂ he
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht₁).1
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht₂).1
      have h1 := (Finset.mem_Icc.mp hr₁).1
      have h2 := (Finset.mem_Icc.mp hr₂).1
      have hval := congrArg Fin.val he
      dsimp only [parOf] at hval ⊢
      omega
    · intro j hj
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨_, _, hr1, hr2, hf⟩ := Finset.mem_filter.mp hc
      let r := j.val + (1 - parOf x)
      have ht_mem : Qof x + r ∈ (winSet x).filter (forcedHit shift ud) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, rfl⟩, ?_⟩
        intro b
        obtain ⟨hlt_v, heq⟩ := hf b
        dsimp only [fwin] at heq
        rw [forcedWindow_eq_D] at heq
        rwa [show Qof x + r + shift + b.val = (cut x.1 + x.2 * (2 * v) + 1) / 2 + (r + shift + b.val) by
          dsimp [Qof]; omega]
      refine ⟨Qof x + r, ht_mem, ?_⟩
      apply Fin.ext; dsimp only [r, parOf]; omega
  have hwin_mixed_sum {x} (hx : x ∈ winIdx) :
      ((winSet x).filter (mixedHit shift uf ud)).card =
        ∑ c : Fin kf,
          blockHit uf (Tof (parOf x) (forcedWindow x.1 (x.2 * (2 * v)) v) c)
            (hTfit (parOf x) (forcedWindow x.1 (x.2 * (2 * v)) v) c)
            (freeDigits x.1 (x.2 * (2 * v)) v) := by
    obtain ⟨_, hroom⟩ := hwin_room hx
    let fwin := forcedWindow x.1 (x.2 * (2 * v)) v
    let g := freeDigits x.1 (x.2 * (2 * v)) v
    let S (c : Fin kf) := (Tof (parOf x) fwin c).filter fun j =>
      ∀ a : Fin kf, ∃ h : j.val + a.val < v - 1, g ⟨j.val + a.val, h⟩ = uf a
    have hpw : ((Finset.univ : Finset (Fin kf)) : Set (Fin kf)).PairwiseDisjoint S := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j h₁ h₂
      have a₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
      have a₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
      exact hne (Fin.ext (a₁.symm.trans a₂))
    change _ = ∑ c : Fin kf, (S c).card
    rw [← Finset.card_biUnion hpw]
    apply Finset.card_bij (fun t ht =>
      (⟨(t - Qof x) - (1 - parOf x), by
        obtain ⟨r', hr', he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr'
        dsimp only [parOf]; omega⟩ : Fin (v - 1)))
    · intro t ht
      obtain ⟨htw, huf_hit, hud_hit⟩ := Finset.mem_filter.mp ht
      obtain ⟨r, hrmem, rfl⟩ := Finset.mem_image.mp htw
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrmem
      let jval := r - (1 - parOf x)
      have hjlt : jval < v - 1 := by dsimp [jval, parOf]; omega
      let c : Fin kf := ⟨jval % kf, Nat.mod_lt _ hkf⟩
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · dsimp only [c, jval]; rw [Nat.add_sub_cancel_left]
        · dsimp only [jval, parOf]; rw [Nat.add_sub_cancel_left]; omega
        · dsimp only [jval, parOf]; rw [Nat.add_sub_cancel_left]; omega
        · intro b
          dsimp only
          rw [Nat.add_sub_cancel_left]
          have hlt_v : jval + (1 - parOf x) + shift + b.val < v := by dsimp only [jval, parOf, Bw] at *; omega
          refine ⟨hlt_v, ?_⟩
          dsimp only [fwin]
          rw [forcedWindow_eq_D]
          have := hud_hit b
          rwa [show (cut x.1 + x.2 * (2 * v) + 1) / 2 + (jval + (1 - parOf x) + shift + b.val) =
            Qof x + r + shift + b.val by dsimp only [Qof, jval, parOf]; omega]
      · intro a
        dsimp only
        rw [Nat.add_sub_cancel_left]
        have hlt_g : jval + a.val < v - 1 := by dsimp only [jval, parOf, Bw] at *; omega
        refine ⟨hlt_g, Fin.ext ?_⟩
        have he := freeDigits_eq_D (by omega : x.2 * (2 * v) + 2 * v ≤ (W x.1).length) ⟨jval + a.val, hlt_g⟩
        have hpos : (cut x.1 + x.2 * (2 * v) + 1) / 2 + (jval + a.val) +
            (1 - (cut x.1 + x.2 * (2 * v)) % 2) = Qof x + r + a.val := by
          dsimp only [Qof, jval, parOf]; omega
        change (freeDigits x.1 (x.2 * (2 * v)) v ⟨jval + a.val, hlt_g⟩).val = (uf a).val
        rw [he, hpos]
        exact huf_hit a
    · intro t₁ ht₁ t₂ ht₂ he
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht₁).1
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht₂).1
      have h1 := (Finset.mem_Icc.mp hr₁).1
      have h2 := (Finset.mem_Icc.mp hr₂).1
      have hval := congrArg Fin.val he
      dsimp only [parOf] at hval ⊢
      omega
    · intro j hj
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hjT, hjF⟩ := Finset.mem_filter.mp hc
      obtain ⟨_, _, hr1, hr2, hf⟩ := Finset.mem_filter.mp hjT
      let r := j.val + (1 - parOf x)
      have ht_mem : Qof x + r ∈ (winSet x).filter (mixedHit shift uf ud) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, rfl⟩, ?_, ?_⟩
        · intro a
          obtain ⟨hlt_g, hg_eq⟩ := hjF a
          have he := freeDigits_eq_D (by omega : x.2 * (2 * v) + 2 * v ≤ (W x.1).length) ⟨j.val + a.val, hlt_g⟩
          have hg_val := congrArg Fin.val hg_eq
          have hpos : (cut x.1 + x.2 * (2 * v) + 1) / 2 + (j.val + a.val) +
              (1 - (cut x.1 + x.2 * (2 * v)) % 2) = Qof x + r + a.val := by
            dsimp [Qof, r, parOf]; omega
          change (freeDigits x.1 (x.2 * (2 * v)) v ⟨j.val + a.val, hlt_g⟩).val = (uf a).val at hg_val
          rw [he, hpos] at hg_val
          exact hg_val
        · intro b
          obtain ⟨hlt_v, heq⟩ := hf b
          dsimp only [fwin] at heq
          rw [forcedWindow_eq_D] at heq
          rwa [show Qof x + r + shift + b.val = (cut x.1 + x.2 * (2 * v) + 1) / 2 + (r + shift + b.val) by
            dsimp [Qof]; omega]
      refine ⟨Qof x + r, ht_mem, ?_⟩
      apply Fin.ext; dsimp only [r, parOf]; omega
  let covered : Finset ℕ := goodWins.biUnion winSet
  have hcov_sub : covered ⊆ Finset.range (M / 2) := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_range.mpr (hwinSet_range (Finset.mem_filter.mp hx).1 hxt).2.2
  have hcov_card : covered.card = goodWins.card * (v - Bw) := by
    rw [Finset.card_biUnion (hwinSet_pw.subset fun x hx => (Finset.mem_filter.mp hx).1)]
    rw [Finset.sum_congr rfl fun x hx => hwinSet_card (Finset.mem_filter.mp hx).1]
    rw [Finset.sum_const, smul_eq_mul]
  have hcov_err : |(((covered.filter (mixedHit shift uf ud)).card : ℕ) : ℝ) -
      (((covered.filter (forcedHit shift ud)).card : ℕ) : ℝ) / (10 : ℝ) ^ kf| ≤
      (ε / 4) * ((M / 2 : ℕ) : ℝ) := by
    have hbi_eq (P : ℕ → Prop) : covered.filter P = goodWins.biUnion fun x => (winSet x).filter P := by
      ext t
      constructor
      · intro ht
        obtain ⟨hb, hp⟩ := Finset.mem_filter.mp ht
        obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp hb
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hxt, hp⟩⟩
      · intro ht
        obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hxt
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hm⟩, hp⟩
    have hpw_g := hwinSet_pw.subset (Finset.filter_subset isGoodWin winIdx)
    have hmix_sum : ((covered.filter (mixedHit shift uf ud)).card : ℝ) =
        ∑ x ∈ goodWins, (((winSet x).filter (mixedHit shift uf ud)).card : ℝ) := by
      rw [hbi_eq, Finset.card_biUnion (hpw_g.mono fun _ => Finset.filter_subset _ _)]
      push_cast; rfl
    have hfor_sum : ((covered.filter (forcedHit shift ud)).card : ℝ) =
        ∑ x ∈ goodWins, (((winSet x).filter (forcedHit shift ud)).card : ℝ) := by
      rw [hbi_eq, Finset.card_biUnion (hpw_g.mono fun _ => Finset.filter_subset _ _)]
      push_cast; rfl
    rw [hmix_sum, hfor_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc
      |∑ x ∈ goodWins, ((((winSet x).filter (mixedHit shift uf ud)).card : ℝ) -
          (((winSet x).filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf)|
          ≤ ∑ x ∈ goodWins, |(((winSet x).filter (mixedHit shift uf ud)).card : ℝ) -
              (((winSet x).filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ goodWins, (ε / 4) * ((v - 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            have hxw := (Finset.mem_filter.mp hx).1
            have hgood : ¬ Bad (forcedWindow x.1 (x.2 * (2 * v)) v)
                (freeDigits x.1 (x.2 * (2 * v)) v) := (Finset.mem_filter.mp hx).2
            let par : Fin 2 := ⟨parOf x, Nat.mod_lt _ (by decide)⟩
            have hper_c (c : Fin kf) :
                |(blockHit uf (Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                    (hTfit par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                    (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) -
                  ((Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c).card : ℝ) / (10 : ℝ) ^ kf| ≤
                (ε / (4 * (kf : ℝ))) * ((v - 1 : ℕ) : ℝ) := by
              by_contra! hgt
              exact hgood ⟨par, c, hgt.le⟩
            have hm_eq : (((winSet x).filter (mixedHit shift uf ud)).card : ℝ) =
                ∑ c : Fin kf, (blockHit uf (Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                  (hTfit par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                  (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) := by
              exact_mod_cast hwin_mixed_sum hxw
            have hf_eq : (((winSet x).filter (forcedHit shift ud)).card : ℝ) =
                ∑ c : Fin kf, ((Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c).card : ℝ) := by
              exact_mod_cast hwin_forced_sum hxw
            rw [hm_eq, hf_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
            calc
              _ ≤ ∑ c : Fin kf, |(blockHit uf (Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                    (hTfit par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c)
                    (freeDigits x.1 (x.2 * (2 * v)) v) : ℝ) -
                  ((Tof par.val (forcedWindow x.1 (x.2 * (2 * v)) v) c).card : ℝ) / (10 : ℝ) ^ kf| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _c : Fin kf, (ε / (4 * (kf : ℝ))) * ((v - 1 : ℕ) : ℝ) :=
                Finset.sum_le_sum fun c _ => hper_c c
              _ = (ε / 4) * ((v - 1 : ℕ) : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp
      _ = (ε / 4) * ((goodWins.card * (v - 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ (ε / 4) * ((M / 2 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hle : goodWins.card * (v - 1) ≤ M / 2 := by
              have h1 : winIdx.card * (v - 1) ≤ M / 2 := by
                have hsum_q : ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) * (2 * v) ≤ cut N := by
                  calc
                    _ ≤ ∑ p ∈ Finset.range N, (W p).length :=
                      Finset.sum_le_sum fun p _ => (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
                    _ = cut N := by
                      clear hM hcutN1 htail_len
                      induction N with
                      | zero => simp [cut0]
                      | succ k ih => rw [Finset.sum_range_succ, ih, add]
                have hwc : winIdx.card = ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) := by
                  have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint
                      (fun p => (Finset.range (((W p).length - 2) / (2 * v))).image fun m => (p, m)) := by
                    intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
                    intro x h₁ h₂
                    obtain ⟨_, _, e₁⟩ := Finset.mem_image.mp h₁
                    obtain ⟨_, _, e₂⟩ := Finset.mem_image.mp h₂
                    exact hne (congrArg Prod.fst (e₁.trans e₂.symm))
                  rw [show winIdx = _ from rfl, Finset.card_biUnion hpw]
                  apply Finset.sum_congr rfl; intro p _
                  rw [Finset.card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), Finset.card_range]
                have h2mul : 2 * (winIdx.card * (v - 1)) ≤ M := by
                  calc
                    2 * (winIdx.card * (v - 1)) ≤ winIdx.card * (2 * v) := by
                      have : 2 * (v - 1) ≤ 2 * v := by omega
                      calc 2 * (winIdx.card * (v - 1)) = winIdx.card * (2 * (v - 1)) := by ring
                        _ ≤ winIdx.card * (2 * v) := Nat.mul_le_mul_left _ this
                    _ = ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) * (2 * v) := by
                      rw [hwc, Finset.sum_mul]
                    _ ≤ cut N := hsum_q
                    _ ≤ M := hcutN
                omega
              exact (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))).trans h1
            exact_mod_cast hle
  -- Bound uncovered odd positions `M / 2 - covered.card`.
  have hsum_len : ∑ p ∈ Finset.range N, (W p).length = cut N := by
    clear hM hcutN1 htail_len
    induction N with
    | zero => simp [cut0]
    | succ k ih => rw [Finset.sum_range_succ, ih, add]
  have hwin_card : winIdx.card = ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) := by
    have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun p => (Finset.range (((W p).length - 2) / (2 * v))).image fun m => (p, m)) := by
      intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h₁ h₂
      obtain ⟨_, _, e₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, e₂⟩ := Finset.mem_image.mp h₂
      exact hne (congrArg Prod.fst (e₁.trans e₂.symm))
    rw [show winIdx = _ from rfl, Finset.card_biUnion hpw]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h), Finset.card_range]
  have hwin_total_le : winIdx.card * (v - Bw) ≤ M / 2 := by
    have hbi := Finset.card_biUnion hwinSet_pw
    have hsub : winIdx.biUnion winSet ⊆ Finset.range (M / 2) := by
      intro t ht
      obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_range.mpr (hwinSet_range hx hxt).2.2
    have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    rw [hbi, Finset.sum_congr rfl fun x hx => hwinSet_card hx, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  have hgap_all : M / 2 - winIdx.card * (v - Bw) ≤
      (2 * s + 9) + (2 * v + 2) * 10 ^ (2 * v + 2) +
      Bw * (M / (2 * v)) + (v + 2) * N := by
    have hper_p (p : ℕ) : (W p).length ≤
        2 * (((W p).length - 2) / (2 * v)) * (v - Bw) +
        (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
        2 * Bw * (((W p).length - 2) / (2 * v)) +
        2 * (v + 2) := by
      let q := ((W p).length - 2) / (2 * v)
      by_cases hsh : (W p).length < 2 * v + 2
      · rw [if_pos hsh]; omega
      · rw [if_neg hsh]
        have hlt : (W p).length - 2 < 2 * v * (q + 1) := Nat.lt_mul_div_succ _ (by omega)
        have : 2 * q * (v - Bw) + 2 * Bw * q = 2 * v * q := by
          calc
            2 * q * (v - Bw) + 2 * Bw * q = 2 * q * ((v - Bw) + Bw) := by ring
            _ = 2 * v * q := by rw [Nat.sub_add_cancel (by omega : Bw ≤ v)]; ring
        rw [mul_add, mul_one] at hlt
        dsimp only [q] at hlt this ⊢
        omega
    have hsum_q : ∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v) ≤ M / (2 * v) := by
      have h1 : (∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v)) * (2 * v) ≤ M := by
        rw [Finset.sum_mul]
        exact (Finset.sum_le_sum fun p _ => (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)).trans
          (hsum_len.trans_le hcutN)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hshort_sum : ∑ p ∈ Finset.range N, (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) ≤
        (2 * v + 2) * 10 ^ (2 * v + 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (short_terms_card N (2 * v + 2))
    have hcut_le : cut N ≤ 2 * (winIdx.card * (v - Bw)) +
        (2 * v + 2) * 10 ^ (2 * v + 2) + 2 * (Bw * (M / (2 * v))) + 2 * ((v + 2) * N) := by
      calc
        cut N = ∑ p ∈ Finset.range N, (W p).length := hsum_len.symm
        _ ≤ ∑ p ∈ Finset.range N,
            (2 * (((W p).length - 2) / (2 * v)) * (v - Bw) +
            (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
            2 * Bw * (((W p).length - 2) / (2 * v)) + 2 * (v + 2)) :=
              Finset.sum_le_sum fun p _ => hper_p p
        _ = 2 * (winIdx.card * (v - Bw)) +
            ∑ p ∈ Finset.range N, (if (W p).length < 2 * v + 2 then 2 * v + 2 else 0) +
            2 * Bw * winIdx.card + 2 * ((v + 2) * N) := by
              rw [hwin_card]
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
              rw [show ∑ p ∈ Finset.range N, 2 * (((W p).length - 2) / (2 * v)) * (v - Bw) =
                  2 * ((∑ p ∈ Finset.range N, ((W p).length - 2) / (2 * v)) * (v - Bw)) by
                    rw [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring]
              rw [← Finset.mul_sum]
              ring
        _ ≤ _ := by
              have hbq : 2 * Bw * winIdx.card ≤ 2 * (Bw * (M / (2 * v))) := by
                rw [hwin_card]
                calc 2 * Bw * _ = 2 * (Bw * _) := by ring
                  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_q)
              omega
    have : M ≤ cut N + (2 * s + 9) := by omega
    omega
  -- Bound bad windows via `free_fiber_bound`.
  have hbad_card : (badWins.card : ℝ) * ((v - Bw : ℕ) : ℝ) ≤
      (880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) *
        ρ ^ (Nat.sqrt s + 1) * (N : ℝ) := by
    let off := Finset.range (2 * s + 9)
    let piece (o : ℕ) := (Finset.range N).filter fun p =>
      o + 2 * v + 2 ≤ (W p).length ∧ Bad (forcedWindow p o v) (freeDigits p o v)
    have hsub : badWins ⊆ (off.biUnion fun o => (piece o).image fun p => (p, o / (2 * v))) := by
      intro x hx
      have hxw := (Finset.mem_filter.mp hx).1
      have hnb : Bad (forcedWindow x.1 (x.2 * (2 * v)) v) (freeDigits x.1 (x.2 * (2 * v)) v) := by
        simpa [isGoodWin] using (Finset.mem_filter.mp hx).2
      obtain ⟨hp, hr⟩ := hwin_room hxw
      have hw := hw_le x.1 hp.le
      have ho : x.2 * (2 * v) < 2 * s + 9 := by omega
      exact Finset.mem_biUnion.mpr ⟨x.2 * (2 * v), Finset.mem_range.mpr ho,
        Finset.mem_image.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hr, hnb⟩,
          by simp [Nat.mul_div_cancel _ (show 0 < 2 * v by omega)]⟩⟩
    have hnat : badWins.card * 10 ^ (v - 1) ≤ (2 * s + 9) * (220 * N * Mbad) := by
      calc
        badWins.card * 10 ^ (v - 1)
            ≤ (off.biUnion fun o => (piece o).image fun p => (p, o / (2 * v))).card * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ o ∈ off, ((piece o).image fun p => (p, o / (2 * v))).card) * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ ≤ (∑ o ∈ off, (piece o).card) * 10 ^ (v - 1) :=
              Nat.mul_le_mul_right _ (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        _ = ∑ o ∈ off, (piece o).card * 10 ^ (v - 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ _o ∈ off, (220 * N * Mbad) :=
              Finset.sum_le_sum fun o _ => by
                have hfb := free_fiber_bound (N := N) (o := o) (v := v) (M := Mbad) vpos Bad
                  (fun u => by convert hMbad_le u)
                refine (le_of_eq ?_).trans hfb
                congr 1
                apply Finset.card_bij (fun p _ => p)
                · intro p hp
                  simpa only [piece, Finset.mem_filter] using hp
                · intro _ _ _ _ h; exact h
                · intro p hp
                  exact ⟨p, by simpa [piece] using hp, rfl⟩
        _ = (2 * s + 9) * (220 * N * Mbad) := by simp [off, Finset.sum_const, smul_eq_mul]
    have hreal : (badWins.card : ℝ) * (10 : ℝ) ^ (v - 1) ≤
        ((2 * s + 9 : ℕ) : ℝ) * (220 * (N : ℝ) * (Mbad : ℝ)) := by exact_mod_cast hnat
    have hMfloor : (Mbad : ℝ) ≤ 4 * (kf : ℝ) * (10 : ℝ) ^ (v - 1) * ρ ^ (v - 1) :=
      Nat.floor_le (by positivity)
    have hmul := hreal.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hMfloor (by positivity)) (by positivity))
    have hcancel : (badWins.card : ℝ) ≤
        (880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ρ ^ (v - 1) * (N : ℝ) := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (10 : ℝ) ^ (v - 1))
      push_cast at hmul
      linarith only [hmul]
    have hv_le : ((v - Bw : ℕ) : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [v]; omega)
    have hvp : v - 1 = Nat.sqrt s + 1 := rfl
    rw [hvp] at hcancel
    calc
      (badWins.card : ℝ) * ((v - Bw : ℕ) : ℝ)
          ≤ ((880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ρ ^ (Nat.sqrt s + 1) * (N : ℝ)) *
              ((Nat.sqrt s + 1 : ℕ) : ℝ) :=
            mul_le_mul hcancel hv_le (by positivity) (by positivity)
      _ = (880 : ℝ) * (kf : ℝ) * (2 * (s : ℝ) + 9) * ((Nat.sqrt s + 1 : ℕ) : ℝ) *
            ρ ^ (Nat.sqrt s + 1) * (N : ℝ) := by ring
  -- Bound `N` relative to `M`.
  have hN_bound : (N : ℝ) ≤ (M : ℝ) / ((s / 8 : ℕ) : ℝ) + (10 ^ (s / 8) : ℝ) := by
    let Sh := (Finset.range N).filter fun p => (W p).length < s / 8
    have hsh_le : Sh.card ≤ 10 ^ (s / 8) := short_terms_card N (s / 8)
    have hbig : (N - Sh.card) * (s / 8) ≤ cut N := by
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range N) : Sh ⊆ Finset.range N)
      rw [Finset.card_range] at hsub
      change (Finset.range N \ Sh).card + Sh.card = N at hsub
      calc
        (N - Sh.card) * (s / 8) = ((Finset.range N) \ Sh).card * (s / 8) := by
          rw [show N - Sh.card = ((Finset.range N) \ Sh).card by omega]
        _ = ∑ _p ∈ (Finset.range N) \ Sh, (s / 8) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ (Finset.range N) \ Sh, (W p).length :=
              Finset.sum_le_sum fun p hp => by
                have h1 := (Finset.mem_sdiff.mp hp).1
                have h2 := (Finset.mem_sdiff.mp hp).2
                simp only [Sh, Finset.mem_filter, h1, true_and, not_lt] at h2; exact h2
        _ ≤ ∑ p ∈ Finset.range N, (W p).length := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = cut N := hsum_len
    have hnat_r : ((N - Sh.card : ℕ) : ℝ) * ((s / 8 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hbig.trans hcutN
    have hs8_pos : (0 : ℝ) < ((s / 8 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s / 8 by omega)
    have hsub_r : (N : ℝ) - (Sh.card : ℝ) ≤ (M : ℝ) / ((s / 8 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hs8_pos]
      have hle : Sh.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
      rw [← Nat.cast_sub hle]
      exact hnat_r
    have hshr : (Sh.card : ℝ) ≤ (10 ^ (s / 8) : ℝ) := by exact_mod_cast hsh_le
    linarith only [hsub_r, hshr]
  have hM_half : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ 3 * (M / 2) by omega)
  have h2s_M : (2 : ℝ) ^ s ≤ (M : ℝ) := by exact_mod_cast h2s_le
  have hN_half : (N : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by
    have hM_big : 6000 ≤ M := le_trans
      (le_trans (by decide : 6000 ≤ 2 ^ 100) (Nat.pow_le_pow_right (by decide) hs100)) h2s_le
    have : N ≤ M / 2 := by
      have : 3 * N ≤ cut N + 3000 := by
        let Sh3 := (Finset.range N).filter fun p => (W p).length < 3
        have hsh3 : Sh3.card ≤ 1000 := by simpa using short_terms_card N 3
        have hb : (N - Sh3.card) * 3 ≤ cut N := by
          have hsub := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range N) : Sh3 ⊆ Finset.range N)
          rw [Finset.card_range] at hsub
          change (Finset.range N \ Sh3).card + Sh3.card = N at hsub
          calc
            (N - Sh3.card) * 3 = ((Finset.range N) \ Sh3).card * 3 := by
              rw [show N - Sh3.card = ((Finset.range N) \ Sh3).card by omega]
            _ = ∑ _p ∈ (Finset.range N) \ Sh3, 3 := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ p ∈ (Finset.range N) \ Sh3, (W p).length :=
                  Finset.sum_le_sum fun p hp => by
                    have h1 := (Finset.mem_sdiff.mp hp).1
                    have h2 := (Finset.mem_sdiff.mp hp).2
                    simp only [Sh3, Finset.mem_filter, h1, true_and, not_lt] at h2; exact h2
            _ ≤ ∑ p ∈ Finset.range N, (W p).length := Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = cut N := hsum_len
        omega
      omega
    exact_mod_cast this
  have hcov_le : covered.card ≤ M / 2 := (Finset.card_le_card hcov_sub).trans_eq (Finset.card_range _)
  have huncov : ((M / 2 - covered.card : ℕ) : ℝ) ≤ (3 * ε / 8) * ((M / 2 : ℕ) : ℝ) := by
    have hsplit : winIdx.card = goodWins.card + badWins.card :=
      (Finset.card_filter_add_card_filter_not isGoodWin).symm
    have hdiff : ((M / 2 - covered.card : ℕ) : ℝ) =
        ((M / 2 - winIdx.card * (v - Bw) : ℕ) : ℝ) + (badWins.card : ℝ) * ((v - Bw : ℕ) : ℝ) := by
      have h2 : winIdx.card * (v - Bw) = covered.card + badWins.card * (v - Bw) := by
        rw [hsplit, add_mul, hcov_card]
      exact_mod_cast (show M / 2 - covered.card = (M / 2 - winIdx.card * (v - Bw)) + badWins.card * (v - Bw) by omega)
    rw [hdiff]
    have hgap_r : ((M / 2 - winIdx.card * (v - Bw) : ℕ) : ℝ) ≤
        ((2 * s + 9 : ℕ) : ℝ) + ((2 * v + 2) * 10 ^ (2 * v + 2) : ℕ) +
        (Bw : ℝ) * ((M : ℝ) / ((2 * v : ℕ) : ℝ)) + ((v + 2 : ℕ) : ℝ) * (N : ℝ) := by
      have h1 : ((M / 2 - winIdx.card * (v - Bw) : ℕ) : ℝ) ≤
          (((2 * s + 9) + (2 * v + 2) * 10 ^ (2 * v + 2) + Bw * (M / (2 * v)) + (v + 2) * N : ℕ) : ℝ) := by
        exact_mod_cast hgap_all
      push_cast at h1 ⊢
      have hdiv : ((M / (2 * v) : ℕ) : ℝ) ≤ (M : ℝ) / ((2 * v : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (Bw : ℝ))
      linarith only [h1, hmul]
    have h1 : ((2 * s + 9 : ℕ) : ℝ) ≤ (ε / 64) * (M : ℝ) := by
      have hle : ((2 * s + 9 : ℕ) : ℝ) ≤ ((2 * s + 10 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s + 9 ≤ 2 * s + 10 by omega)
      have hmul : (ε / 64) * (2 : ℝ) ^ s ≤ (ε / 64) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left h2s_M (by positivity)
      linarith only [hle, htail_s, hmul]
    have h2 : (((2 * v + 2) * 10 ^ (2 * v + 2) : ℕ) : ℝ) ≤ (ε / 64) * (M : ℝ) :=
      hshort_s.le.trans (mul_le_mul_of_nonneg_left h2s_M (by positivity))
    have h3 : (Bw : ℝ) * ((M : ℝ) / ((2 * v : ℕ) : ℝ)) ≤ (ε / 64) * (M : ℝ) := by
      have heq : (Bw : ℝ) * ((M : ℝ) / ((2 * v : ℕ) : ℝ)) =
          ((Bw : ℝ) / (v : ℝ)) * ((M : ℝ) / 2) := by push_cast; field_simp
      rw [heq]
      have hle : (Bw : ℝ) / (v : ℝ) ≤ ((Bw : ℝ) + 1) / (v : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only []) (by positivity)
      have hv_eq : (v : ℝ) = ((Nat.sqrt s + 2 : ℕ) : ℝ) := rfl
      rw [hv_eq] at hle ⊢
      have hmul := mul_le_mul_of_nonneg_right (hle.trans hinv_s.le) (by positivity : (0 : ℝ) ≤ (M : ℝ) / 2)
      linarith only [hmul]
    have h4 : ((v + 2 : ℕ) : ℝ) * (N : ℝ) ≤ (ε / 64) * (M : ℝ) := by
      have hv4 : ((v + 2 : ℕ) : ℝ) = ((Nat.sqrt s + 4 : ℕ) : ℝ) := rfl
      rw [hv4]
      have hm := mul_le_mul_of_nonneg_left hN_bound (by positivity : (0 : ℝ) ≤ ((Nat.sqrt s + 4 : ℕ) : ℝ))
      rw [mul_add, ← mul_div_assoc] at hm
      have hpart1 : ((Nat.sqrt s + 4 : ℕ) : ℝ) * (M : ℝ) / ((s / 8 : ℕ) : ℝ) ≤ (ε / 128) * (M : ℝ) := by
        rw [show ((Nat.sqrt s + 4 : ℕ) : ℝ) * (M : ℝ) / ((s / 8 : ℕ) : ℝ) =
          (((Nat.sqrt s + 4 : ℕ) : ℝ) / ((s / 8 : ℕ) : ℝ)) * (M : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hN2_s.le (by positivity)
      have hpart2 : ((Nat.sqrt s + 4 : ℕ) : ℝ) * (10 ^ (s / 8) : ℝ) ≤ (ε / 128) * (M : ℝ) :=
        hN1_s.le.trans (mul_le_mul_of_nonneg_left h2s_M (by positivity))
      linarith only [hm, hpart1, hpart2]
    have h5 : (badWins.card : ℝ) * ((v - Bw : ℕ) : ℝ) ≤ (ε / 8) * ((M / 2 : ℕ) : ℝ) :=
      hbad_card.trans ((mul_le_mul_of_nonneg_right hbad_s.le (by positivity)).trans
        (mul_le_mul_of_nonneg_left hN_half (by positivity)))
    have hsum4 : (4 : ℝ) * (ε / 64) * (M : ℝ) ≤ (3 * ε / 16) * ((M / 2 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hM_half (by positivity : (0 : ℝ) ≤ ε / 16)
      linarith only [hm]
    linarith only [hgap_r, h1, h2, h3, h4, h5, hsum4]
  -- Transfer the bound from `covered` to `Finset.range (M / 2)` for both `mixedHit` and `forcedHit`.
  have hdiff_set (P : ℕ → Prop) :
      ((covered.filter P).card : ℝ) ≤ (((Finset.range (M / 2)).filter P).card : ℝ) ∧
      (((Finset.range (M / 2)).filter P).card : ℝ) ≤
        ((covered.filter P).card : ℝ) + ((M / 2 - covered.card : ℕ) : ℝ) := by
    constructor
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hcov_sub)
    · have hsub_all : (Finset.range (M / 2)).filter P ⊆
          (covered.filter P) ∪ ((Finset.range (M / 2)) \ covered) := by
        intro t ht
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp ht
        by_cases hc : t ∈ covered
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hc⟩)
      have h1 := (Finset.card_le_card hsub_all).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_sdiff_add_card_eq_card hcov_sub
      rw [Finset.card_range] at h2
      exact_mod_cast (show ((Finset.range (M / 2)).filter P).card ≤
        (covered.filter P).card + (M / 2 - covered.card) by omega)
  have ⟨hm_lo, hm_hi⟩ := hdiff_set (mixedHit shift uf ud)
  have ⟨hf_lo, hf_hi⟩ := hdiff_set (forcedHit shift ud)
  have ⟨hc_lo, hc_hi⟩ := abs_le.mp hcov_err
  have hq1 : (1 : ℝ) ≤ (10 : ℝ) ^ kf := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
  have hgap_div : ((M / 2 - covered.card : ℕ) : ℝ) / (10 : ℝ) ^ kf ≤
      ((M / 2 - covered.card : ℕ) : ℝ) :=
    div_le_self (by positivity) hq1
  have hdiv_add : (((Finset.range (M / 2)).filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf ≤
      ((covered.filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf +
      ((M / 2 - covered.card : ℕ) : ℝ) / (10 : ℝ) ^ kf := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hf_hi (by positivity)
  have hdiv_lo : ((covered.filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf ≤
      (((Finset.range (M / 2)).filter (forcedHit shift ud)).card : ℝ) / (10 : ℝ) ^ kf :=
    div_le_div_of_nonneg_right hf_lo (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Shifting the starting position by `1` changes a pattern count by at most `1`. -/
private theorem wordCount_shift_one {k : ℕ} (u : Fin k → Fin 10) (L : ℕ) :
    |(((Finset.range L).filter fun t => ∀ j : Fin k, D (t + 1 + j.val) = (u j).val).card : ℝ) -
      (wordCount u L : ℝ)| ≤ 1 := by
  let S₀ := (Finset.range L).filter fun t => ∀ j : Fin k, D (t + j.val) = (u j).val
  let S₁ := (Finset.range L).filter fun t => ∀ j : Fin k, D (t + 1 + j.val) = (u j).val
  have h1 : S₁.card ≤ S₀.card + 1 := by
    have hsub : S₁.image (· + 1) ⊆ S₀ ∪ {L} := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp ht
      have htL := Finset.mem_range.mp hr
      by_cases he : t + 1 = L
      · exact Finset.mem_union_right _ (by simp [he])
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => by omega), Finset.card_singleton] at hcard
    exact hcard
  have h2 : S₀.card ≤ S₁.card + 1 := by
    have hsub : S₀ ⊆ {0} ∪ S₁.image (· + 1) := by
      intro t ht
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp ht
      have htL := Finset.mem_range.mp hr
      by_cases hz : t = 0
      · exact Finset.mem_union_left _ (by simp [hz])
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t - 1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j => ?_⟩, by omega⟩)
        simpa [show t - 1 + 1 = t by omega] using hm j
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => by omega), Finset.card_singleton] at hcard
    exact hcard.trans_eq (add_comm 1 _)
  have h1r : (S₁.card : ℝ) ≤ (S₀.card : ℝ) + 1 := by exact_mod_cast h1
  have h2r : (S₀.card : ℝ) ≤ (S₁.card : ℝ) + 1 := by exact_mod_cast h2
  change |(S₁.card : ℝ) - (S₀.card : ℝ)| ≤ 1
  rw [abs_le]
  constructor <;> linarith only [h1r, h2r]

/-- Splitting `wordCount u M` by start-index parity. -/
private theorem wordCount_split {k : ℕ} (u : Fin k → Fin 10) (M : ℕ) :
    let ke := (k + 1) / 2
    let ko := k / 2
    let ue : Fin ke → Fin 10 := fun r => u ⟨2 * r.val, by omega⟩
    let uo : Fin ko → Fin 10 := fun r => u ⟨2 * r.val + 1, by omega⟩
    let ce := ((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card
    let co := ((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card
    ce + co ≤ wordCount u M ∧ wordCount u M ≤ ce + co + 1 := by
  intro ke ko ue uo ce co
  let E := (Finset.range M).filter fun i => i % 2 = 0 ∧ ∀ j : Fin k, D (i + j.val) = (u j).val
  let O := (Finset.range M).filter fun i => i % 2 = 1 ∧ ∀ j : Fin k, D (i + j.val) = (u j).val
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have a := (Finset.mem_filter.mp hi₁).2.1
    have b := (Finset.mem_filter.mp hi₂).2.1
    omega
  have hunion : (Finset.range M).filter (fun i => ∀ j : Fin k, D (i + j.val) = (u j).val) = E ∪ O := by
    ext i
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hr, hm⟩
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · exact Or.inl ⟨hr, h0, hm⟩
      · exact Or.inr ⟨hr, h1, hm⟩
    · rintro (⟨hr, _, hm⟩ | ⟨hr, _, hm⟩) <;> exact ⟨hr, hm⟩
  have hwc : wordCount u M = E.card + O.card := by
    unfold wordCount; rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hE_ge : ce ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun t => 2 * t)
    · intro t ht
      obtain ⟨hr, huf, hud⟩ := Finset.mem_filter.mp ht
      have htM := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), by dsimp only; omega, fun j => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
      · let r : Fin ke := ⟨j.val / 2, by omega⟩
        have hb := hud r
        rw [show t + 0 + r.val = t + r.val by omega, ← copied (t + r.val),
          show 2 * (t + r.val) = 2 * t + j.val by dsimp [r]; omega] at hb
        simpa [ue, r, show 2 * (j.val / 2) = j.val by omega] using hb
      · let r : Fin ko := ⟨j.val / 2, by omega⟩
        have ha := huf r
        rw [show 2 * (t + r.val) + 1 = 2 * t + j.val by dsimp [r]; omega] at ha
        simpa [uo, r, show 2 * (j.val / 2) + 1 = j.val by omega] using ha
    · intro t₁ _ t₂ _ h; dsimp only at h; omega
  have hO_ge : co ≤ O.card := by
    apply Finset.card_le_card_of_injOn (fun t => 2 * t + 1)
    · intro t ht
      obtain ⟨hr, huf, hud⟩ := Finset.mem_filter.mp ht
      have htM := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), by dsimp only; omega, fun j => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
      · let r : Fin ke := ⟨j.val / 2, by omega⟩
        have ha := huf r
        rw [show 2 * (t + r.val) + 1 = 2 * t + 1 + j.val by dsimp [r]; omega] at ha
        simpa [ue, r, show 2 * (j.val / 2) = j.val by omega] using ha
      · let r : Fin ko := ⟨j.val / 2, by omega⟩
        have hb := hud r
        rw [← copied (t + 1 + r.val),
          show 2 * (t + 1 + r.val) = 2 * t + 1 + j.val by dsimp [r]; omega] at hb
        simpa [uo, r, show 2 * (j.val / 2) + 1 = j.val by omega] using hb
    · intro t₁ _ t₂ _ h; dsimp only at h; omega
  have hE_le : E.card ≤ ce + (M % 2) := by
    let E' := E.filter fun i => i < 2 * (M / 2)
    have hE'_le : E'.card ≤ ce := by
      apply Finset.card_le_card_of_injOn (fun i => i / 2)
      · intro i hi
        obtain ⟨hiE, hilt⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp hiE
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), fun r => ?_, fun r => ?_⟩
        · have := hm ⟨2 * r.val + 1, by omega⟩
          rwa [show i + (2 * r.val + 1) = 2 * (i / 2 + r.val) + 1 by omega] at this
        · have := hm ⟨2 * r.val, by omega⟩
          rw [show i + 2 * r.val = 2 * (i / 2 + r.val) by omega, copied] at this
          simpa [show i / 2 + 0 + r.val = i / 2 + r.val by omega] using this
      · intro i₁ hi₁ i₂ hi₂ h
        have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2.1
        have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2.1
        dsimp only at h; omega
    have hsub : E ⊆ E' ∪ (if M % 2 = 1 then {M - 1} else ∅) := by
      intro i hi
      by_cases hlt : i < 2 * (M / 2)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      · have hM := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hodd : M % 2 = 1 := by omega
        exact Finset.mem_union_right _ (by simp [hodd, show i = M - 1 by omega])
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases hodd : M % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.card_singleton] at hc; omega
    · have h0 : M % 2 = 0 := by omega
      simp only [h0, show ¬(0 = 1) by decide, ↓reduceIte, Finset.card_empty] at hc; omega
  have hO_le : O.card ≤ co := by
    apply Finset.card_le_card_of_injOn (fun i => i / 2)
    · intro i hi
      obtain ⟨hr, ho, hm⟩ := Finset.mem_filter.mp hi
      have hiM := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), fun r => ?_, fun r => ?_⟩
      · have := hm ⟨2 * r.val, by omega⟩
        rwa [show i + 2 * r.val = 2 * (i / 2 + r.val) + 1 by omega] at this
      · have := hm ⟨2 * r.val + 1, by omega⟩
        rwa [show i + (2 * r.val + 1) = 2 * (i / 2 + 1 + r.val) by omega, copied] at this
    · intro i₁ hi₁ i₂ hi₂ h
      have o1 := (Finset.mem_filter.mp hi₁).2.1
      have o2 := (Finset.mem_filter.mp hi₂).2.1
      dsimp only at h; omega
  have hE_le' : E.card ≤ ce + 1 := by omega
  omega

/-- Unconditional full base-10 normality of the true greedy digit stream of OEIS A303462:
every finite decimal word `u : Fin k → Fin 10` occurs with asymptotic frequency `10^(-k)`. -/
theorem base10_normality (k : ℕ) (u : Fin k → Fin 10) :
    Tendsto (fun M : ℕ => (wordCount u M : ℝ) / (M : ℝ)) atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have heq : ∀ M : ℕ, 1 ≤ M → (wordCount u M : ℝ) / (M : ℝ) = 1 / 10 ^ 0 := by
        intro M hM
        have hw : wordCount u M = M := by
          unfold wordCount
          rw [Finset.filter_true_of_mem (fun _ _ j => Fin.elim0 j), Finset.card_range]
        rw [hw, pow_zero, div_one, div_self (by exact_mod_cast (by omega : M ≠ 0))]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with M hM
        exact (heq M hM).symm)
    | 1 =>
      have heq : ∀ M : ℕ, wordCount u M = digitCount (u ⟨0, by decide⟩) M := by
        intro M
        unfold wordCount digitCount
        congr 1; ext i
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hr, hm⟩; exact ⟨hr, by simpa using hm ⟨0, by decide⟩⟩
        · intro ⟨hr, hm⟩; exact ⟨hr, fun j => by fin_cases j; simpa using hm⟩
      simpa only [heq, pow_one] using simple_normality (u ⟨0, by decide⟩)
    | k' + 2 =>
      let k := k' + 2
      let ke := (k + 1) / 2
      let ko := k / 2
      have hke_lt : ke < k := by dsimp [ke, k]; omega
      have hko_lt : ko < k := by dsimp [ko, k]; omega
      have hko_pos : 0 < ko := by dsimp [ko, k]; omega
      have hke_pos : 0 < ke := by dsimp [ke, k]; omega
      have hk_sum : ke + ko = k := by dsimp [ke, ko, k]; omega
      let ue : Fin ke → Fin 10 := fun r => u ⟨2 * r.val, by omega⟩
      let uo : Fin ko → Fin 10 := fun r => u ⟨2 * r.val + 1, by omega⟩
      have hhalf : Tendsto (fun M : ℕ => M / 2) atTop atTop := by
        rw [tendsto_atTop_atTop]
        exact fun K => ⟨2 * K, fun M hM => by omega⟩
      have hih_e : Tendsto (fun M : ℕ => (wordCount ue (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ ke)) := (ih ke hke_lt ue).comp hhalf
      have hih_o : Tendsto (fun M : ℕ => (wordCount uo (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ ko)) := (ih ko hko_lt uo).comp hhalf
      have hhalf_rat : Tendsto (fun M : ℕ => ((M / 2 : ℕ) : ℝ) / (M : ℝ)) atTop (nhds (1 / 2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
        refine ⟨max K 1, fun M hM => ?_⟩
        have hMp : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right K 1) hM))
        have hMK : 1 / ε < M := lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hM)
        have h1 : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * (M / 2) ≤ M by omega)
        have h2 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show M ≤ 2 * (M / 2) + 1 by omega)
        rw [Real.dist_eq, show ((M / 2 : ℕ) : ℝ) / M - 1 / 2 = (2 * ((M / 2 : ℕ) : ℝ) - M) / (2 * M) by field_simp,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M), div_lt_iff₀ (by positivity)]
        have hab : |2 * ((M / 2 : ℕ) : ℝ) - M| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have := (div_lt_iff₀ hε).mp hMK
        linarith
      -- Show `ce / (M/2) → 1 / 10^k` and `co / (M/2) → 1 / 10^k`.
      have hce_lim : Tendsto (fun M : ℕ =>
          (((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
        have htarget : Tendsto (fun M : ℕ => ((wordCount ue (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ko)
            atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
          have hlim : ((1 : ℝ) / (10 : ℝ) ^ ke) / (10 : ℝ) ^ ko = (1 : ℝ) / (10 : ℝ) ^ k := by
            rw [← hk_sum, pow_add]; field_simp
          simpa only [hlim] using hih_e.div_const ((10 : ℝ) ^ ko)
        have hdiff : Tendsto (fun M : ℕ =>
            (((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) -
            ((wordCount ue (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ko)
            atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M₀, hM₀, hcl⟩ := mixed_pattern_close hko_pos 0 (by decide) uo ue (show 0 < ε / 2 by linarith)
          refine ⟨M₀, fun M hM => ?_⟩
          have hpos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M / 2 by omega)
          have hfeq : (Finset.range (M / 2)).filter (forcedHit 0 ue) =
              (Finset.range (M / 2)).filter (fun t => ∀ j : Fin ke, D (t + j.val) = (ue j).val) := by
            ext t; simp [forcedHit]
          have hcl' := hcl M hM
          rw [hfeq] at hcl'
          change |(((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) -
            (wordCount ue (M / 2) : ℝ) / (10 : ℝ) ^ ko| ≤ (ε / 2) * ((M / 2 : ℕ) : ℝ) at hcl'
          rw [Real.dist_eq, sub_zero,
            show (((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) -
              ((wordCount ue (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ko =
              ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) -
                (wordCount ue (M / 2) : ℝ) / (10 : ℝ) ^ ko) / ((M / 2 : ℕ) : ℝ) by field_simp,
            abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
          have h1 : (ε / 2) * ((M / 2 : ℕ) : ℝ) < ε * ((M / 2 : ℕ) : ℝ) := by
            have := mul_pos hε hpos; linarith
          linarith only [hcl', h1]
        simpa using (hdiff.add htarget)
      have hco_lim : Tendsto (fun M : ℕ =>
          (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
        have htarget : Tendsto (fun M : ℕ => ((wordCount uo (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ke)
            atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
          have hlim : ((1 : ℝ) / (10 : ℝ) ^ ko) / (10 : ℝ) ^ ke = (1 : ℝ) / (10 : ℝ) ^ k := by
            rw [← hk_sum, pow_add]; field_simp
          simpa only [hlim] using hih_o.div_const ((10 : ℝ) ^ ke)
        have hdiff : Tendsto (fun M : ℕ =>
            (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ) -
            ((wordCount uo (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ke)
            atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M₀, hM₀, hcl⟩ := mixed_pattern_close hke_pos 1 le_rfl ue uo (show 0 < ε / 2 by linarith)
          obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
          refine ⟨max M₀ (2 * K + 2), fun M hM => ?_⟩
          have hMge : M₀ ≤ M := le_trans (le_max_left _ _) hM
          have hMhalf : K < M / 2 := by
            have := le_trans (le_max_right _ _) hM; omega
          have hpos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M / 2 by omega)
          have hsh := wordCount_shift_one uo (M / 2)
          have hcl' := hcl M hMge
          have htri := abs_sub_le
            ((((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ))
            ((((Finset.range (M / 2)).filter (forcedHit 1 uo)).card : ℝ) / (10 : ℝ) ^ ke)
            ((wordCount uo (M / 2) : ℝ) / (10 : ℝ) ^ ke)
          have hsh' : |(((Finset.range (M / 2)).filter (forcedHit 1 uo)).card : ℝ) -
              (wordCount uo (M / 2) : ℝ)| ≤ 1 := by
            have hfeq : (Finset.range (M / 2)).filter (forcedHit 1 uo) =
                (Finset.range (M / 2)).filter (fun t => ∀ j : Fin ko, D (t + 1 + j.val) = (uo j).val) := by
              ext t; simp [forcedHit]
            rw [hfeq]; exact hsh
          have hsh_div : |(((Finset.range (M / 2)).filter (forcedHit 1 uo)).card : ℝ) / (10 : ℝ) ^ ke -
              (wordCount uo (M / 2) : ℝ) / (10 : ℝ) ^ ke| ≤ 1 := by
            rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ ke)]
            exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))).trans hsh'
          have h1lt : (1 : ℝ) < (ε / 2) * ((M / 2 : ℕ) : ℝ) := by
            have hK' : 2 / ε < ((M / 2 : ℕ) : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hMhalf.le)
            have := (div_lt_iff₀ hε).mp hK'; linarith
          rw [Real.dist_eq, sub_zero,
            show (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ) -
              ((wordCount uo (M / 2) : ℝ) / ((M / 2 : ℕ) : ℝ)) / (10 : ℝ) ^ ke =
              ((((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) -
                (wordCount uo (M / 2) : ℝ) / (10 : ℝ) ^ ke) / ((M / 2 : ℕ) : ℝ) by field_simp,
            abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
          have heps_sum : ε / 2 * ((M / 2 : ℕ) : ℝ) + ε / 2 * ((M / 2 : ℕ) : ℝ) =
              ε * ((M / 2 : ℕ) : ℝ) := by ring
          linarith only [htri, hcl', hsh_div, h1lt, heps_sum]
        simpa using (hdiff.add htarget)
      -- Combine both parities using `wordCount_split`.
      have hsum_lo : Tendsto (fun M : ℕ =>
          ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) +
           (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ)) *
          (((M / 2 : ℕ) : ℝ) / (M : ℝ)))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
        have h := (hce_lim.add hco_lim).mul hhalf_rat
        have heq : ((1 : ℝ) / (10 : ℝ) ^ k + 1 / (10 : ℝ) ^ k) * (1 / 2) = 1 / (10 : ℝ) ^ k := by ring
        rwa [heq] at h
      have hinvM : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hsum_hi : Tendsto (fun M : ℕ =>
          ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) +
           (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ)) *
          (((M / 2 : ℕ) : ℝ) / (M : ℝ)) + (1 : ℝ) / (M : ℝ))
          atTop (nhds ((1 : ℝ) / (10 : ℝ) ^ k)) := by
        simpa using hsum_lo.add hinvM
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_lo hsum_hi ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with M hM
        have ⟨hlo, _⟩ := wordCount_split u M
        have hpos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M / 2 by omega)
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hsimp : ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) +
            (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ)) *
            (((M / 2 : ℕ) : ℝ) / (M : ℝ)) =
            ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card +
              ((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℕ) : ℝ) / (M : ℝ) := by
          push_cast; field_simp
        rw [hsimp]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hMpos.le
      · filter_upwards [eventually_ge_atTop 2] with M hM
        have ⟨_, hhi⟩ := wordCount_split u M
        have hpos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M / 2 by omega)
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hsimp : ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card : ℝ) / ((M / 2 : ℕ) : ℝ) +
            (((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card : ℝ) / ((M / 2 : ℕ) : ℝ)) *
            (((M / 2 : ℕ) : ℝ) / (M : ℝ)) + (1 : ℝ) / (M : ℝ) =
            ((((Finset.range (M / 2)).filter (mixedHit 0 uo ue)).card +
              ((Finset.range (M / 2)).filter (mixedHit 1 ue uo)).card + 1 : ℕ) : ℝ) / (M : ℝ) := by
          push_cast; field_simp
        rw [hsimp]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) hMpos.le

end
end Suffix303
#print axioms Suffix303.mixed_pattern_close
#print axioms Suffix303.base10_normality
