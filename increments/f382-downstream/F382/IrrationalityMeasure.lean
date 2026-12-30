module

public import F382.Upstream
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace F382.GammaQuarterMeasure

open scoped Real Complex ENNReal NNReal Topology
open Filter IntermediateField

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Verbatim `Constant7a.irrationalityExponent` (`OptimizationConstants/7a.lean`). -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

/-- Any real number in `curvePeriodField` has `irrationalityExponent ≤ 2`. -/
theorem irrationalityExponent_le_two_of_mem_curvePeriodField
    (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement)
    (x : ℝ) (hx : (x : ℂ) ∈ F382.Upstream.curvePeriodField) :
    irrationalityExponent x ≤ 2 := by
  unfold irrationalityExponent
  rw [sSup_le_iff]
  rintro _ ⟨p, hp, rfl⟩
  by_cases hIrr : Irrational x
  · have hsup := hCurve x hx hIrr
    by_contra hgt
    rw [not_le] at hgt
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
    let q : ℝ := (2 + (p : ℝ)) / 2
    have h2q : (2 : ℝ) < q := by dsimp only [q]; linarith
    have hqp : q < (p : ℝ) := by dsimp only [q]; linarith
    have hfreq := hp.frequently_lt_rpow_neg hqp
    have hle_iSup : (q : EReal) ≤
        ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
          x ≠ m / n ∧ |x - m / n| < n ^ (-w)), (w : EReal) :=
      le_iSup_of_le q (le_iSup_of_le hfreq le_rfl)
    rw [hsup] at hle_iSup
    have hq2 : q ≤ 2 := by
      have h2eq : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
      rw [h2eq] at hle_iSup
      exact EReal.coe_le_coe_iff.mp hle_iSup
    linarith
  · have hp1 : (p : ℝ) ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      exact hIrr (hp.irrational hgt)
    have hp2 : (p : ℝ) ≤ 2 := by linarith
    exact_mod_cast hp2

/-- Roth's theorem bound (`Constant7a.irrationalityExponent_of_algebraic`) as a 2-line corollary. -/
theorem irrationalityExponent_of_algebraic_of_curvePeriod
    (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement)
    {x : ℝ} (hx : IsAlgebraic ℚ x) :
    irrationalityExponent x ≤ 2 := by
  have hxC : (x : ℂ) ∈ ℚ̄ := by
    apply mem_algebraicClosure_iff.mpr
    let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun q => by simp }
    exact hx.algHom f
  exact irrationalityExponent_le_two_of_mem_curvePeriodField hCurve x
    (IntermediateField.algebraMap_mem _ (⟨(x : ℂ), hxC⟩ : ℚ̄))

/-- Power-scaling lemma: for `x ≠ 0` and `k ≥ 1`, `μ(x) ≤ k · μ(x^k)`. -/
theorem irrationalityExponent_le_mul_pow (x : ℝ) (hx : x ≠ 0) (k : ℕ) (hk : 0 < k) :
    irrationalityExponent x ≤ (k : ℝ≥0∞) * irrationalityExponent (x ^ k) := by
  unfold irrationalityExponent
  rw [sSup_le_iff]
  rintro _ ⟨p, hp, rfl⟩
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp0)
  have hpk : LiouvilleWith ((p / (k : ℝ≥0) : ℝ≥0) : ℝ) (x ^ k) := by
    obtain ⟨C, hC_pos, hfreq⟩ := hp.exists_pos
    let M : ℝ := (k : ℝ) * (|x| + 1) ^ (k - 1) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨C * M, ?_⟩
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N₀
    have htend : Tendsto (fun n : ℕ => C / (n : ℝ) ^ (p : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hp_pos).comp tendsto_natCast_atTop_atTop)
    have hsmall : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ (p : ℝ) < min 1 (2 * |x|) := by
      have hmin_pos : 0 < min (1 : ℝ) (2 * |x|) := lt_min zero_lt_one (by positivity)
      exact htend.eventually (gt_mem_nhds hmin_pos)
    rw [Filter.eventually_atTop] at hsmall
    obtain ⟨N₁, hN₁⟩ := hsmall
    obtain ⟨n, hn_ge, hn1, m, hne, hlt⟩ := hfreq (max N₀ N₁)
    have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_N1 : N₁ ≤ n := le_trans (le_max_right _ _) hn_ge
    have hn_le_pow : n ≤ n ^ k := Nat.le_self_pow hk.ne' n
    refine ⟨n ^ k, le_trans hn_N0 hn_le_pow, m ^ k, ?_, ?_⟩
    · intro heq
      have hrat_eq : ((m ^ k : ℤ) : ℝ) / ((n ^ k : ℕ) : ℝ) = ((m : ℝ) / (n : ℝ)) ^ k := by
        push_cast; rw [div_pow]
      rw [hrat_eq] at heq
      have habs : |x| = |(m : ℝ) / (n : ℝ)| := by
        have h1 : |x| ^ k = |(m : ℝ) / (n : ℝ)| ^ k := by
          rw [← abs_pow, ← abs_pow, heq]
        exact (pow_left_inj₀ (abs_nonneg x) (abs_nonneg _) hk.ne').mp h1
      rcases abs_eq_abs.mp habs with hpos | hneg
      · exact hne hpos
      · have hdist : |x - (m : ℝ) / (n : ℝ)| = 2 * |x| := by
          rw [show (m : ℝ) / (n : ℝ) = -x by linarith, sub_neg_eq_add, ← two_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlt_min : |x - (m : ℝ) / (n : ℝ)| < 2 * |x| :=
          hlt.trans ((hN₁ n hn_N1).trans_le (min_le_right _ _))
        linarith
    · have hrat_eq : ((m ^ k : ℤ) : ℝ) / ((n ^ k : ℕ) : ℝ) = ((m : ℝ) / (n : ℝ)) ^ k := by
        push_cast; rw [div_pow]
      rw [hrat_eq]
      let r : ℝ := (m : ℝ) / (n : ℝ)
      have hr_le : |r| ≤ |x| + 1 := by
        have h1 : |x - r| < 1 := hlt.trans ((hN₁ n hn_N1).trans_le (min_le_left _ _))
        have h2 : |r| - |x| ≤ |r - x| := abs_sub_abs_le_abs_sub r x
        rw [abs_sub_comm] at h2
        linarith
      have hgeom : x ^ k - r ^ k = (x - r) * ∑ j ∈ Finset.range k, x ^ j * r ^ (k - 1 - j) := by
        have := geom_sum₂_mul x r k
        linarith [mul_comm (x - r) (∑ j ∈ Finset.range k, x ^ j * r ^ (k - 1 - j))]
      have hsum_le : |∑ j ∈ Finset.range k, x ^ j * r ^ (k - 1 - j)| ≤ M := by
        calc |∑ j ∈ Finset.range k, x ^ j * r ^ (k - 1 - j)|
            ≤ ∑ j ∈ Finset.range k, |x ^ j * r ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range k, (|x| + 1) ^ (k - 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [abs_mul, abs_pow, abs_pow]
              have h1 : |x| ^ j ≤ (|x| + 1) ^ j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
              have h2 : |r| ^ (k - 1 - j) ≤ (|x| + 1) ^ (k - 1 - j) :=
                pow_le_pow_left₀ (abs_nonneg _) hr_le _
              calc |x| ^ j * |r| ^ (k - 1 - j)
                  ≤ (|x| + 1) ^ j * (|x| + 1) ^ (k - 1 - j) :=
                    mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) _)
                _ = (|x| + 1) ^ (k - 1) := by
                    rw [← pow_add]
                    congr 1
                    omega
          _ = (k : ℝ) * (|x| + 1) ^ (k - 1) := by simp
          _ ≤ M := by dsimp only [M]; linarith
      have hden_eq : (((n ^ k : ℕ) : ℝ) ^ (((p / (k : ℝ≥0) : ℝ≥0) : ℝ))) = (n : ℝ) ^ (p : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        simp only [NNReal.coe_div, NNReal.coe_natCast]
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        field_simp [hkR]
      rw [hden_eq, hgeom, abs_mul]
      calc |x - r| * |∑ j ∈ Finset.range k, x ^ j * r ^ (k - 1 - j)|
          ≤ |x - r| * M := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
        _ < (C / (n : ℝ) ^ (p : ℝ)) * M := mul_lt_mul_of_pos_right hlt hM_pos
        _ = C * M / (n : ℝ) ^ (p : ℝ) := by ring
  have hle_sSup : ((p / (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
      sSup ((↑) '' {q : ℝ≥0 | LiouvilleWith q (x ^ k)}) :=
    le_sSup ⟨p / (k : ℝ≥0), hpk, rfl⟩
  have hmul : (p : ℝ≥0∞) = (k : ℝ≥0∞) * ((p / (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hk_ne : ((k : ℝ≥0) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have : p = (k : ℝ≥0) * (p / (k : ℝ≥0)) := (mul_div_cancel₀ p hk_ne).symm
    conv_lhs => rw [this]
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [hmul]
  gcongr

end F382.GammaQuarterMeasure
