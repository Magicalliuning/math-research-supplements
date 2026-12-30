module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace F382.CurvePeriods

open scoped Real Complex Topology
open Filter MeasureTheory

/-! ### Part 4: `B(1/m, 1/m) ∈ curvePeriodField` for all `m ≥ 2` -/

noncomputable def alphaFermat (m : ℕ) : ℝ := (2 : ℝ) ^ (-(1 / (m : ℝ)))

lemma alphaFermat_pos (m : ℕ) : 0 < alphaFermat m :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma alphaFermat_pow (m : ℕ) (hm : 0 < m) : (alphaFermat m) ^ m = 1 / 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [alphaFermat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -(1 / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hmR]
  rw [hexp, Real.rpow_neg_one, one_div]

lemma real_beta_integral_eq (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m : ℝ) : ℂ) *
      (∫ s in (0 : ℝ)..1,
        ((((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ^ (m - 1)) *
          (alphaFermat m : ℂ)) =
      Complex.betaIntegral (1 / (m : ℂ)) (1 / (m : ℂ)) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  let g : ℝ → ℝ := fun t => t ^ ((1 : ℝ) / m - 1) * (1 - t) ^ ((1 : ℝ) / m - 1)
  let h : ℝ → ℝ := fun s => ((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ)))) ^ (m - 1) * alphaFermat m
  have hh_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h s = (1 - (1 / 2 : ℝ) * s ^ m) ^ ((1 : ℝ) / m - 1) * alphaFermat m := by
    intro s hs
    have hpos : 0 < 1 - (1 / 2 : ℝ) * s ^ m := by
      have hle : s ^ m ≤ 1 := pow_le_one₀ hs.1 hs.2
      linarith
    simp only [h]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    rw [Nat.cast_sub hm0, Nat.cast_one]
    field_simp [hmR.ne']
    ring
  -- Step 1: On [ε, 1] for 0 < ε < 1, change variables t = (1/2) * s^m
  have hsub_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (m : ℝ) * (∫ s in ε..1, h s) = ∫ t in ((1 / 2 : ℝ) * ε ^ m)..(1 / 2 : ℝ), g t := by
    intro ε hε
    let φ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s ^ m
    let φ' : ℝ → ℝ := fun s => ((m : ℝ) / 2) * s ^ (m - 1)
    have hφ_deriv : ∀ s ∈ Set.uIcc ε 1, HasDerivAt φ (φ' s) s := by
      intro s _
      have hd := (hasDerivAt_pow m s).const_mul (1 / 2 : ℝ)
      convert hd using 1
      simp only [φ']
      ring
    have hφ'_cont : ContinuousOn φ' (Set.uIcc ε 1) :=
      ((continuous_pow (m - 1)).const_mul _).continuousOn
    have hg_cont : ContinuousOn g (φ '' Set.uIcc ε 1) := by
      intro t ht
      rw [Set.uIcc_of_le hε.2.le] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have hspos : 0 < s := lt_of_lt_of_le hε.1 hs.1
      have hφ_pos : 0 < φ s := mul_pos (by norm_num) (pow_pos hspos m)
      have hφ_lt1 : φ s < 1 := by
        have hle : s ^ m ≤ 1 := pow_le_one₀ hspos.le hs.2
        dsimp only [φ]; linarith
      have hg_at : ContinuousAt g (φ s) := by
        refine ContinuousAt.mul ?_ ?_
        · exact continuousAt_id.rpow_const (Or.inl hφ_pos.ne')
        · exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hφ_lt1).ne')
      exact hg_at.continuousWithinAt
    have hcov := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
    have hφ1 : φ 1 = 1 / 2 := by simp [φ]
    rw [hφ1] at hcov
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hε.2.le] at hs
    have hspos : 0 < s := lt_of_lt_of_le hε.1 hs.1
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hspos.le, hs.2⟩
    rw [hh_eq s hs01]
    simp only [Function.comp_apply, g, φ, φ']
    have h1 : ((1 / 2 : ℝ) * s ^ m) ^ ((1 : ℝ) / m - 1) * (((m : ℝ) / 2) * s ^ (m - 1)) =
        (m : ℝ) * alphaFermat m := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (pow_nonneg hspos.le m),
        ← Real.rpow_natCast s m, ← Real.rpow_mul hspos.le]
      have hexp1 : (m : ℝ) * ((1 : ℝ) / m - 1) = -((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm0, Nat.cast_one]
        field_simp [hmR.ne']
        ring
      rw [hexp1, Real.rpow_neg hspos.le, Real.rpow_natCast]
      have hhalf : (1 / 2 : ℝ) ^ ((1 : ℝ) / m - 1) = 2 * alphaFermat m := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have : -((1 : ℝ) / m - 1) = 1 + -(1 / (m : ℝ)) := by ring
        rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, alphaFermat]
      rw [hhalf]
      have hspow_ne : s ^ (m - 1) ≠ 0 := pow_ne_zero _ hspos.ne'
      field_simp [hspow_ne]
    linear_combination (1 - (1 / 2 : ℝ) * s ^ m) ^ ((1 : ℝ) / m - 1) * h1.symm
  -- Step 2: Take limit as ε → 0⁺
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun s => (1 - (1 / 2 : ℝ) * s ^ m) ^ ((1 : ℝ) / m - 1) * alphaFermat m)
      ?_ (fun s hs => hh_eq s hs)
    intro s hs
    have hpos : 0 < 1 - (1 / 2 : ℝ) * s ^ m := by
      have hle : s ^ m ≤ 1 := pow_le_one₀ hs.1 hs.2
      linarith
    have hc : ContinuousAt (fun u : ℝ => (1 - (1 / 2 : ℝ) * u ^ m) ^ ((1 : ℝ) / m - 1) * alphaFermat m) s :=
      ((continuousAt_const.sub (continuousAt_const.mul ((continuous_pow m).continuousAt))).rpow_const
        (Or.inl hpos.ne')).mul continuousAt_const
    exact hc.continuousWithinAt
  have hh_int : IntervalIntegrable h volume 0 1 :=
    hh_cont.intervalIntegrable_of_Icc (by norm_num)
  have hg_int_left : IntervalIntegrable g volume 0 (1 / 2) := by
    have hre : 0 < (1 / (m : ℂ)).re := by
      have : (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
      positivity
    have hC := Complex.betaIntegral_convergent_left hre (1 / (m : ℂ))
    have hre_int : IntervalIntegrable (fun x => Complex.reCLM ((x : ℂ) ^ (1 / (m : ℂ) - 1) * (1 - (x : ℂ)) ^ (1 / (m : ℂ) - 1))) volume 0 (1 / 2) := ⟨Complex.reCLM.integrable_comp hC.1, Complex.reCLM.integrable_comp hC.2⟩
    refine hre_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hcast : ((t : ℂ) ^ ((1 / (m : ℂ)) - 1) * (1 - (t : ℂ)) ^ ((1 / (m : ℂ)) - 1)) =
        ((g t : ℝ) : ℂ) := by
      have h1 : (1 / (m : ℂ) - 1) = (((1 : ℝ) / m - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t, ← Complex.ofReal_mul]
    rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]
  have hlim_eq : (m : ℝ) * (∫ s in (0 : ℝ)..1, h s) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
    have hprim_h : ContinuousOn (fun ε => ∫ s in ε..1, h s) (Set.Icc 0 1) := by
      have hOn : IntegrableOn h (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hh_int
      have := intervalIntegral.continuousOn_primitive_interval_left hOn
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
    have hprim_g : ContinuousOn (fun a => ∫ t in a..(1 / 2 : ℝ), g t) (Set.Icc 0 (1 / 2)) := by
      have hOn : IntegrableOn g (Set.uIcc 0 (1 / 2)) volume := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hg_int_left
      have := intervalIntegral.continuousOn_primitive_interval_left hOn
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    have hF1 : Tendsto (fun ε : ℝ => (m : ℝ) * (∫ s in ε..1, h s)) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
        (𝓝 ((m : ℝ) * (∫ s in (0 : ℝ)..1, h s))) := by
      have hcw := (hprim_h 0 ⟨le_refl 0, by norm_num⟩).mono_left
        (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      exact hcw.const_mul (m : ℝ)
    have hφ_tend : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ε ^ m) (𝓝[Set.Ioo (0 : ℝ) 1] 0)
        (𝓝[Set.Icc (0 : ℝ) (1 / 2)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous (fun ε : ℝ => (1 / 2 : ℝ) * ε ^ m) :=
          continuous_const.mul (continuous_pow m)
        simpa [zero_pow hm0.ne'] using (this.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine ⟨mul_nonneg (by norm_num) (pow_nonneg hε.1.le m), ?_⟩
        have hle : ε ^ m ≤ 1 := pow_le_one₀ hε.1.le hε.2.le
        linarith
    have hF2 : Tendsto (fun ε : ℝ => ∫ t in ((1 / 2 : ℝ) * ε ^ m)..(1 / 2 : ℝ), g t)
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t)) :=
      (hprim_g 0 ⟨le_refl 0, by norm_num⟩).tendsto.comp hφ_tend
    have hEqEv : (fun ε : ℝ => (m : ℝ) * (∫ s in ε..1, h s)) =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0]
        (fun ε : ℝ => ∫ t in ((1 / 2 : ℝ) * ε ^ m)..(1 / 2 : ℝ), g t) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hsub_eps ε hε
    have : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; simp)
    exact tendsto_nhds_unique (hF1.congr' hEqEv) hF2
  -- Step 3: Double via symmetry g(1 - t) = g(t)
  have hsymm : (∫ t in (1 / 2 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2) g 1
    have hsub_eq : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g (1 - t)) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [g, sub_sub_cancel, mul_comm]
    rw [hsub_eq] at h1
    norm_num at h1
    exact h1.symm
  have hg_int_right : IntervalIntegrable g volume (1 / 2) 1 := by
    have h1 := (hg_int_left.comp_sub_left (1 : ℝ)).symm
    norm_num at h1
    refine h1.congr_ae ?_
    filter_upwards with t
    simp only [g, sub_sub_cancel, mul_comm]
  have htotal : (2 * m : ℝ) * (∫ s in (0 : ℝ)..1, h s) = ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_left hg_int_right, hsymm]
    linarith [hlim_eq]
  -- Step 4: Cast to ℂ
  have hLHS : (∫ s in (0 : ℝ)..1,
      ((((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ^ (m - 1)) * (alphaFermat m : ℂ)) =
      ((∫ s in (0 : ℝ)..1, h s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h]
    push_cast; rfl
  rw [hLHS, ← Complex.ofReal_mul, htotal, Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have h1 : (1 / (m : ℂ) - 1) = (((1 : ℝ) / m - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t, ← Complex.ofReal_mul]


end F382.CurvePeriods
