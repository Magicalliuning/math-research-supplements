import DipoleProfile

noncomputable section
namespace RotorLog
open Real MeasureTheory

/-- **Sharp `O(1 / r³)` dipole asymptotic for `Ginf`** on the entire upper half-plane `y ≥ 1`. -/
theorem Ginf_dipole_err {x y : ℤ} (hy : 1 ≤ y) :
    |Ginf (x, y) - dipoleH (x : ℝ) (y : ℝ)| ≤
      100000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  -- Express `Ginf (x, y) - dipoleH x y` using `exp(-y α(t)) - exp(-y t)`
  let h : ℝ → ℝ := fun t => Real.exp (-(y : ℝ) * alphaG t) - Real.exp (-(y : ℝ) * t)
  have hcont_h : Continuous h := by
    refine Continuous.sub ?_ (by fun_prop)
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold alphaG
    exact continuous_const.mul (Continuous.log (by fun_prop) fun t => (sin_add_sqrt_pos t).ne')
  have hGinf_eq : Ginf (x, y) =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) * alphaG t) * Real.cos ((x : ℝ) * t) := by
    unfold Ginf; rw [if_neg (by omega)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    rw [← alphaG_exp_neg_eq_lam ht.1 ht.2, ← Real.exp_nat_mul, hyt]
    congr 2; ring
  have hdiff_eq : Ginf (x, y) - dipoleH (x : ℝ) (y : ℝ) =
      (1 / Real.pi) * ((∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)) -
        Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) := by
    rw [hGinf_eq]
    have hftc := integral_exp_cos_pi x hy_pos
    have hsub : ∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t) =
        (∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) * alphaG t) * Real.cos ((x : ℝ) * t)) -
        (∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) * t) * Real.cos ((x : ℝ) * t)) := by
      have hi1 : IntervalIntegrable (fun t => Real.exp (-(y : ℝ) * alphaG t) * Real.cos ((x : ℝ) * t)) volume 0 Real.pi := by
        have hc : Continuous (fun t => Real.exp (-(y : ℝ) * alphaG t)) :=
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.mul (Continuous.log (by fun_prop) fun t => (sin_add_sqrt_pos t).ne')))
        exact (hc.mul (by fun_prop)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => Real.exp (-(y : ℝ) * t) * Real.cos ((x : ℝ) * t)) volume 0 Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ => by dsimp [h]; ring
    rw [hsub, hftc]
    unfold dipoleH; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  by_cases hxy : |(x : ℝ)| ≤ (y : ℝ)
  · -- Case 1: `|x| ≤ y`, so `max |x| y = y`
    rw [max_eq_right hxy]
    have hbdy : |Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)| ≤
        1 / (y : ℝ) ^ 3 := by
      have hden : (y : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by linarith [sq_nonneg (x : ℝ)]
      have he : ((y : ℝ) * Real.pi) ^ 2 ≤ 2 * Real.exp ((y : ℝ) * Real.pi) := pow_le_exp_2 (by positivity)
      have heinv : Real.exp (-(y : ℝ) * Real.pi) ≤ 2 / ((y : ℝ) ^ 2 * Real.pi ^ 2) := by
        rw [show -(y : ℝ) * Real.pi = -((y : ℝ) * Real.pi) by ring, Real.exp_neg]
        have hep : 0 < Real.exp ((y : ℝ) * Real.pi) := Real.exp_pos _
        rw [inv_le_iff_one_le_mul₀ hep]
        have hpi2 : 0 < (y : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hpi2, one_mul]
        nlinarith [he]
      rw [abs_div, abs_of_pos (by positivity : 0 < (x : ℝ) ^ 2 + (y : ℝ) ^ 2), abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos hy_pos]
      calc Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * |Real.cos ((x : ℝ) * Real.pi)| / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)
          ≤ (2 / ((y : ℝ) ^ 2 * Real.pi ^ 2)) * (y : ℝ) * 1 / (y : ℝ) ^ 2 := by
            have hnum : Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * |Real.cos ((x : ℝ) * Real.pi)| ≤
                (2 / ((y : ℝ) ^ 2 * Real.pi ^ 2)) * (y : ℝ) * 1 := by
              have h1 := mul_le_mul_of_nonneg_right heinv hy_pos.le
              exact mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        _ = (2 / Real.pi ^ 2) / (y : ℝ) ^ 3 := by field_simp [hy_pos.ne', Real.pi_ne_zero]
        _ ≤ 1 / (y : ℝ) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            rw [div_le_one (by positivity)]; nlinarith [hpi3]
    have hint : |∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)| ≤ 66000 / (y : ℝ) ^ 3 := by
      have ha : 0 < (y : ℝ) / (2 * Real.pi) := by positivity
      calc |∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)|
          ≤ ∫ t in (0 : ℝ)..Real.pi, |h t * Real.cos ((x : ℝ) * t)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ t in (0 : ℝ)..Real.pi, ((y : ℝ) / 6) * (t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) := by
            apply intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_h.mul (by fun_prop)).abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
            intro t ⟨ht0, ht1⟩
            have ⟨hnn, hle⟩ := exp_alpha_sub_exp_le hy_pos ht0 ht1
            dsimp only [Pi.mul_apply]
            rw [abs_mul, abs_of_nonneg (show 0 ≤ h t from hnn)]
            calc h t * |Real.cos ((x : ℝ) * t)|
                ≤ h t * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hnn
              _ = h t := mul_one _
              _ ≤ (y : ℝ) / 6 * t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) := hle
              _ = (y : ℝ) / 6 * (t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) := by ring
        _ = ((y : ℝ) / 6) * ∫ t in (0 : ℝ)..Real.pi, t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((y : ℝ) / 6) * (96 / ((y : ℝ) / (2 * Real.pi)) ^ 4) :=
            mul_le_mul_of_nonneg_left (int_t3_exp_le ha) (by positivity)
        _ = (256 * Real.pi ^ 4) / (y : ℝ) ^ 3 := by field_simp [hy_pos.ne', Real.pi_ne_zero]; ring
        _ ≤ 66000 / (y : ℝ) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hp2 : Real.pi ^ 2 < 16 := by nlinarith [hpi4, Real.pi_pos]
            have hp4 : Real.pi ^ 4 < 256 := by nlinarith [hp2, sq_nonneg Real.pi]
            linarith
    have htri : |(∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)) -
        Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)| ≤
        66001 / (y : ℝ) ^ 3 := by
      calc _ ≤ |∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)| +
              |Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)| :=
            abs_sub _ _
        _ ≤ 66000 / (y : ℝ) ^ 3 + 1 / (y : ℝ) ^ 3 := add_le_add hint hbdy
        _ = 66001 / (y : ℝ) ^ 3 := by ring
    calc (1 / Real.pi) * _ ≤ (1 / 3) * (66001 / (y : ℝ) ^ 3) := by
          have hpi_inv : 1 / Real.pi ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi3.le
          exact mul_le_mul hpi_inv htri (abs_nonneg _) (by positivity)
      _ ≤ 100000 / (y : ℝ) ^ 3 := by
          have h3 : 0 < (y : ℝ) ^ 3 := by positivity
          rw [show (1 / 3 : ℝ) * (66001 / (y : ℝ) ^ 3) = (66001 / 3) / (y : ℝ) ^ 3 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) h3.le
  · -- Case 2: `y < |x|`, so `max |x| y = |x|` and `x ≠ 0`
    have hlt : (y : ℝ) < |(x : ℝ)| := not_le.mp hxy
    rw [max_eq_left hlt.le]
    have hx_abs_gt1 : (1 : ℝ) < |(x : ℝ)| := by linarith
    have hx_pos : (0 : ℝ) < |(x : ℝ)| := by linarith
    have hx_ne : (x : ℝ) ≠ 0 := abs_pos.mp hx_pos
    -- Derivatives of `h(t) = exp(-y α(t)) - exp(-y t)`
    let h1 : ℝ → ℝ := fun t =>
      -(y : ℝ) * alphaG' t * Real.exp (-(y : ℝ) * alphaG t) + (y : ℝ) * Real.exp (-(y : ℝ) * t)
    let h2 : ℝ → ℝ := fun t =>
      ((y : ℝ) ^ 2 * alphaG' t ^ 2 - (y : ℝ) * alphaG'' t) * Real.exp (-(y : ℝ) * alphaG t) -
        (y : ℝ) ^ 2 * Real.exp (-(y : ℝ) * t)
    let h3 : ℝ → ℝ := fun t =>
      (-(y : ℝ) ^ 3 * alphaG' t ^ 3 + 3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t -
        (y : ℝ) * alphaG''' t) * Real.exp (-(y : ℝ) * alphaG t) +
        (y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * t)
    have hda : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-(y : ℝ) * alphaG s))
        (-(y : ℝ) * alphaG' t * Real.exp (-(y : ℝ) * alphaG t)) t := fun t => by
      have hlin := (hasDerivAt_alphaG t).const_mul (-(y : ℝ))
      refine hasDerivAt_eq hlin.exp ?_; ring
    have hde : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-(y : ℝ) * s))
        (-(y : ℝ) * Real.exp (-(y : ℝ) * t)) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => -(y : ℝ) * s) (-(y : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(y : ℝ))
      refine hasDerivAt_eq hlin.exp ?_; ring
    have hdh : ∀ t : ℝ, HasDerivAt h (h1 t) t := fun t => by
      refine hasDerivAt_eq ((hda t).sub (hde t)) ?_; dsimp only [h1]; ring
    have hdh1 : ∀ t : ℝ, HasDerivAt h1 (h2 t) t := fun t => by
      have hp1 : HasDerivAt (fun s => -(y : ℝ) * alphaG' s * Real.exp (-(y : ℝ) * alphaG s))
          ((-(y : ℝ) * alphaG'' t) * Real.exp (-(y : ℝ) * alphaG t) +
            (-(y : ℝ) * alphaG' t) * (-(y : ℝ) * alphaG' t * Real.exp (-(y : ℝ) * alphaG t))) t :=
        ((hasDerivAt_alphaG' t).const_mul (-(y : ℝ))).mul (hda t)
      have hp2 := (hde t).const_mul (y : ℝ)
      refine hasDerivAt_eq (hp1.add hp2) ?_; dsimp only [h2]; ring
    have hdh2 : ∀ t : ℝ, HasDerivAt h2 (h3 t) t := fun t => by
      have hcoef : HasDerivAt (fun s => (y : ℝ) ^ 2 * alphaG' s ^ 2 - (y : ℝ) * alphaG'' s)
          ((y : ℝ) ^ 2 * (2 * alphaG' t ^ (2 - 1) * alphaG'' t) - (y : ℝ) * alphaG''' t) t :=
        (((hasDerivAt_alphaG' t).pow 2).const_mul ((y : ℝ) ^ 2)).sub
          ((hasDerivAt_alphaG'' t).const_mul (y : ℝ))
      have hp1 := hcoef.mul (hda t)
      have hp2 := (hde t).const_mul ((y : ℝ) ^ 2)
      refine hasDerivAt_eq (hp1.sub hp2) ?_; dsimp only [h3]; ring
    have hcont_h1 : Continuous h1 := continuous_iff_continuousAt.mpr fun t => (hdh1 t).continuousAt
    have hcont_h2 : Continuous h2 := continuous_iff_continuousAt.mpr fun t => (hdh2 t).continuousAt
    have hcont_a''' : Continuous alphaG''' := by
      unfold alphaG'''
      refine Continuous.div (by fun_prop) ?_ fun t => (by
        have := Real.rpow_pos_of_pos (one_add_sin_sq_pos t) ((5 : ℝ) / 2); positivity)
      exact continuous_const.mul (Continuous.rpow_const (by fun_prop) fun t => Or.inl (one_add_sin_sq_pos t).ne')
    have hcont_h3 : Continuous h3 := by
      have hca' : Continuous alphaG' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_alphaG' t).continuousAt
      have hca'' : Continuous alphaG'' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_alphaG'' t).continuousAt
      have hcea : Continuous (fun t => Real.exp (-(y : ℝ) * alphaG t)) :=
        continuous_iff_continuousAt.mpr fun t => (hda t).continuousAt
      dsimp [h3]
      exact ((((continuous_const.mul (hca'.pow 3)).add
        ((continuous_const.mul hca').mul hca'')).sub (continuous_const.mul hcont_a''')).mul hcea).add (by fun_prop)
    -- Three integrations by parts
    have hdv_sin : ∀ t : ℝ, HasDerivAt (fun s => Real.sin ((x : ℝ) * s) / (x : ℝ)) (Real.cos ((x : ℝ) * t)) t := by
      intro t
      have hl : HasDerivAt (fun s : ℝ => (x : ℝ) * s) (x : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (x : ℝ)
      have hsin : HasDerivAt (fun s : ℝ => Real.sin ((x : ℝ) * s)) (Real.cos ((x : ℝ) * t) * (x : ℝ)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin ((x : ℝ) * t)).comp t hl
      refine hasDerivAt_eq (hsin.div_const (x : ℝ)) ?_
      field_simp [hx_ne]
    have hdv_cos : ∀ t : ℝ, HasDerivAt (fun s => -Real.cos ((x : ℝ) * s) / (x : ℝ)) (Real.sin ((x : ℝ) * t)) t := by
      intro t
      have hl : HasDerivAt (fun s : ℝ => (x : ℝ) * s) (x : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (x : ℝ)
      have hcos : HasDerivAt (fun s : ℝ => Real.cos ((x : ℝ) * s)) (-Real.sin ((x : ℝ) * t) * (x : ℝ)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos ((x : ℝ) * t)).comp t hl
      refine hasDerivAt_eq ((hcos.neg).div_const (x : ℝ)) ?_
      field_simp [hx_ne]
    have hibp1 : ∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t) =
        -(1 / (x : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, h1 t * Real.sin ((x : ℝ) * t) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0:ℝ)) (b := Real.pi)
        hcont_h.continuousOn (by fun_prop : Continuous (fun s => Real.sin ((x : ℝ) * s) / (x : ℝ))).continuousOn
        (fun t _ => hdh t) (fun t _ => hdv_sin t)
        (hcont_h1.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [Real.sin_int_mul_pi, zero_div, mul_zero, mul_zero, Real.sin_zero, zero_div, mul_zero, sub_self, zero_sub] at hi
      rw [hi, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have h1_0 : h1 0 = 0 := by
      dsimp [h1, alphaG', alphaG]; simp
    have h1_pi : h1 Real.pi = (y : ℝ) * Real.exp (-(y : ℝ) * Real.pi) := by
      dsimp [h1, alphaG']; simp [Real.cos_pi_div_two]
    have hibp2 : ∫ t in (0 : ℝ)..Real.pi, h1 t * Real.sin ((x : ℝ) * t) =
        -(y : ℝ) * Real.exp (-(y : ℝ) * Real.pi) * Real.cos ((x : ℝ) * Real.pi) / (x : ℝ) +
        (1 / (x : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, h2 t * Real.cos ((x : ℝ) * t) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0:ℝ)) (b := Real.pi)
        hcont_h1.continuousOn (by fun_prop : Continuous (fun s => -Real.cos ((x : ℝ) * s) / (x : ℝ))).continuousOn
        (fun t _ => hdh1 t) (fun t _ => hdv_cos t)
        (hcont_h2.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [h1_pi, h1_0, zero_mul, sub_zero] at hi
      rw [hi]
      have hpull : ∫ t in (0 : ℝ)..Real.pi, h2 t * (-Real.cos ((x : ℝ) * t) / (x : ℝ)) =
          -(1 / (x : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, h2 t * Real.cos ((x : ℝ) * t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hpull]; ring
    have hibp3 : ∫ t in (0 : ℝ)..Real.pi, h2 t * Real.cos ((x : ℝ) * t) =
        -(1 / (x : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t) := by
      have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0:ℝ)) (b := Real.pi)
        hcont_h2.continuousOn (by fun_prop : Continuous (fun s => Real.sin ((x : ℝ) * s) / (x : ℝ))).continuousOn
        (fun t _ => hdh2 t) (fun t _ => hdv_sin t)
        (hcont_h3.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [Real.sin_int_mul_pi, zero_div, mul_zero, mul_zero, Real.sin_zero, zero_div, mul_zero, sub_self, zero_sub] at hi
      rw [hi, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have hexact : (∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)) -
        Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) =
        (y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) * Real.cos ((x : ℝ) * Real.pi) /
          ((x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) +
        (1 / (x : ℝ) ^ 3) * ∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t) := by
      rw [hibp1, hibp2, hibp3]
      have hden : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hx_ne, hden]
      ring
    -- Bound the boundary remainder `≤ 1 / |x|^3`
    have hbdy2 : |(y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) * Real.cos ((x : ℝ) * Real.pi) /
        ((x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))| ≤ 1 / |(x : ℝ)| ^ 3 := by
      have he3 : ((y : ℝ) * Real.pi) ^ 3 ≤ 6 * Real.exp ((y : ℝ) * Real.pi) := pow_le_exp_3 (by positivity)
      have hy3e : (y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) ≤ 6 / Real.pi ^ 3 := by
        rw [show -(y : ℝ) * Real.pi = -((y : ℝ) * Real.pi) by ring, Real.exp_neg]
        have hep : 0 < Real.exp ((y : ℝ) * Real.pi) := Real.exp_pos _
        rw [mul_inv_le_iff₀ hep, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 3)]
        calc (y : ℝ) ^ 3 * Real.pi ^ 3 = ((y : ℝ) * Real.pi) ^ 3 := by ring
          _ ≤ 6 * Real.exp ((y : ℝ) * Real.pi) := he3
      have hden_ge : |(x : ℝ)| ^ 3 ≤ (x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
        have h1 : |(x : ℝ)| ^ 4 = (x : ℝ) ^ 2 * (x : ℝ) ^ 2 := by rw [← sq_abs (x : ℝ)]; ring
        have h2 : |(x : ℝ)| ^ 3 ≤ |(x : ℝ)| ^ 4 := by
          calc |(x : ℝ)| ^ 3 = |(x : ℝ)| ^ 3 * 1 := (mul_one _).symm
            _ ≤ |(x : ℝ)| ^ 3 * |(x : ℝ)| := mul_le_mul_of_nonneg_left hx_abs_gt1.le (by positivity)
            _ = |(x : ℝ)| ^ 4 := by ring
        calc |(x : ℝ)| ^ 3 ≤ |(x : ℝ)| ^ 4 := h2
          _ = (x : ℝ) ^ 2 * (x : ℝ) ^ 2 := h1
          _ ≤ (x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (y : ℝ)]) (sq_nonneg _)
      rw [abs_div, abs_of_pos (by positivity : 0 < (x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)),
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (y : ℝ) ^ 3), abs_of_pos (Real.exp_pos _)]
      have hnum : (y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) * |Real.cos ((x : ℝ) * Real.pi)| ≤ 1 := by
        have h6pi : 6 / Real.pi ^ 3 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [hpi3]
          have hpi3' : (27 : ℝ) ≤ Real.pi ^ 3 := by
            calc (27 : ℝ) = 9 * 3 := by norm_num
              _ ≤ Real.pi ^ 2 * Real.pi := mul_le_mul hpi2.le hpi3.le (by norm_num) (by positivity)
              _ = Real.pi ^ 3 := by ring
          linarith
        calc (y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) * |Real.cos ((x : ℝ) * Real.pi)|
            ≤ (6 / Real.pi ^ 3) * 1 := mul_le_mul hy3e (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ ≤ 1 := by linarith
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge)
    -- Bound `∫_0^π |h3 t| dt ≤ 80000`
    have ha_pos : 0 < (y : ℝ) / (2 * Real.pi) := by positivity
    have hint3 : |∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t)| ≤ 80000 := by
      let B : ℝ → ℝ := fun t =>
        (3 / 2) * (y : ℝ) ^ 3 * (t ^ 2 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) +
        (3 / 2) * (y : ℝ) ^ 2 * (t * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) +
        (y : ℝ) * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) +
        ((y : ℝ) ^ 4 / 6) * (t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t))
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, |h3 t * Real.sin ((x : ℝ) * t)| ≤ B t := by
        intro t ⟨ht0, ht1⟩
        have ⟨ha'0, ha'1, ha'gap⟩ := alphaG'_bounds ht0 ht1
        have ⟨hlo, _, _⟩ := alphaG_gap_bounds ht0 ht1
        have ha'' := alphaG''_abs_le ht0
        have ha''' := alphaG'''_abs_le t
        have ⟨hdiff_nn, hdiff_le⟩ := exp_alpha_sub_exp_le hy_pos ht0 ht1
        have hexp_a : Real.exp (-(y : ℝ) * alphaG t) ≤ Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hlo hy_pos.le
          have hrew : -((y : ℝ) * (t / (2 * Real.pi))) = -((y : ℝ) / (2 * Real.pi)) * t := by ring
          linarith
        have h3_split : h3 t =
            (y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t) +
            3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t * Real.exp (-(y : ℝ) * alphaG t) -
            (y : ℝ) * alphaG''' t * Real.exp (-(y : ℝ) * alphaG t) -
            (y : ℝ) ^ 3 * (Real.exp (-(y : ℝ) * alphaG t) - Real.exp (-(y : ℝ) * t)) := by
          dsimp [h3]; ring
        have ht1' : |(y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t)| ≤
            (3 / 2) * (y : ℝ) ^ 3 * (t ^ 2 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) := by
          have h1ma3 : 0 ≤ 1 - alphaG' t ^ 3 ∧ 1 - alphaG' t ^ 3 ≤ (3 / 2) * t ^ 2 := by
            have hfac : 1 - alphaG' t ^ 3 = (1 - alphaG' t) * (1 + alphaG' t + alphaG' t ^ 2) := by ring
            rw [hfac]
            have hsq : alphaG' t ^ 2 ≤ 1 := by
              calc alphaG' t ^ 2 = alphaG' t * alphaG' t := by ring
                _ ≤ 1 * 1 := mul_le_mul ha'1 ha'1 ha'0 zero_le_one
                _ = 1 := by norm_num
            have h2 : 1 + alphaG' t + alphaG' t ^ 2 ≤ 3 := by linarith
            have h2nn : 0 ≤ 1 + alphaG' t + alphaG' t ^ 2 := by positivity
            refine ⟨mul_nonneg (by linarith) h2nn, ?_⟩
            calc (1 - alphaG' t) * (1 + alphaG' t + alphaG' t ^ 2)
                ≤ (t ^ 2 / 2) * 3 := mul_le_mul ha'gap h2 h2nn (by positivity)
              _ = (3 / 2) * t ^ 2 := by ring
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (y : ℝ) ^ 3),
            abs_of_nonneg h1ma3.1, abs_of_pos (Real.exp_pos _)]
          calc (y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t)
              ≤ (y : ℝ) ^ 3 * ((3 / 2) * t ^ 2) * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) := by
                have h1 := mul_le_mul_of_nonneg_left h1ma3.2 (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ 3)
                exact mul_le_mul h1 hexp_a (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
        have ht2' : |3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t * Real.exp (-(y : ℝ) * alphaG t)| ≤
            (3 / 2) * (y : ℝ) ^ 2 * (t * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * (y : ℝ) ^ 2),
            abs_of_nonneg ha'0, abs_of_pos (Real.exp_pos _)]
          have h1 : alphaG' t * |alphaG'' t| ≤ 1 * (t / 2) :=
            mul_le_mul ha'1 ha'' (abs_nonneg _) zero_le_one
          calc 3 * (y : ℝ) ^ 2 * alphaG' t * |alphaG'' t| * Real.exp (-(y : ℝ) * alphaG t)
              = 3 * (y : ℝ) ^ 2 * (alphaG' t * |alphaG'' t|) * Real.exp (-(y : ℝ) * alphaG t) := by ring
            _ ≤ 3 * (y : ℝ) ^ 2 * (1 * (t / 2)) * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hexp_a (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
        have ht3' : |(y : ℝ) * alphaG''' t * Real.exp (-(y : ℝ) * alphaG t)| ≤
            (y : ℝ) * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) := by
          rw [abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos (Real.exp_pos _)]
          calc (y : ℝ) * |alphaG''' t| * Real.exp (-(y : ℝ) * alphaG t)
              ≤ (y : ℝ) * 1 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left ha''' hy_pos.le) hexp_a (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
        have ht4' : |(y : ℝ) ^ 3 * (Real.exp (-(y : ℝ) * alphaG t) - Real.exp (-(y : ℝ) * t))| ≤
            ((y : ℝ) ^ 4 / 6) * (t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < (y : ℝ) ^ 3), abs_of_nonneg hdiff_nn]
          calc (y : ℝ) ^ 3 * (Real.exp (-(y : ℝ) * alphaG t) - Real.exp (-(y : ℝ) * t))
              ≤ (y : ℝ) ^ 3 * ((y : ℝ) / 6 * t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = _ := by ring
        have hh3_abs : |h3 t| ≤ B t := by
          rw [h3_split]
          have htri1 := abs_sub ((y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t) +
            3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t * Real.exp (-(y : ℝ) * alphaG t) -
            (y : ℝ) * alphaG''' t * Real.exp (-(y : ℝ) * alphaG t))
            ((y : ℝ) ^ 3 * (Real.exp (-(y : ℝ) * alphaG t) - Real.exp (-(y : ℝ) * t)))
          have htri2 := abs_sub ((y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t) +
            3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t * Real.exp (-(y : ℝ) * alphaG t))
            ((y : ℝ) * alphaG''' t * Real.exp (-(y : ℝ) * alphaG t))
          have htri3 := abs_add_le ((y : ℝ) ^ 3 * (1 - alphaG' t ^ 3) * Real.exp (-(y : ℝ) * alphaG t))
            (3 * (y : ℝ) ^ 2 * alphaG' t * alphaG'' t * Real.exp (-(y : ℝ) * alphaG t))
          dsimp only [B]; linarith
        rw [abs_mul]
        calc |h3 t| * |Real.sin ((x : ℝ) * t)| ≤ |h3 t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |h3 t| := mul_one _
          _ ≤ B t := hh3_abs
      have hB_int : ∫ t in (0 : ℝ)..Real.pi, B t ≤ 80000 := by
        have i1 : IntervalIntegrable (fun t => (3 / 2) * (y : ℝ) ^ 3 * (t ^ 2 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t))) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun t => (3 / 2) * (y : ℝ) ^ 2 * (t * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t))) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have i3 : IntervalIntegrable (fun t => (y : ℝ) * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t)) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have i4 : IntervalIntegrable (fun t => ((y : ℝ) ^ 4 / 6) * (t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t))) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        dsimp only [B]
        rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
          intervalIntegral.integral_add (i1.add i2) i3,
          intervalIntegral.integral_add i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hp2 : Real.pi ^ 2 < 16 := by nlinarith [hpi4, Real.pi_pos]
        have hp3 : Real.pi ^ 3 < 64 := by
          calc Real.pi ^ 3 = Real.pi ^ 2 * Real.pi := by ring
            _ < 16 * 4 := mul_lt_mul'' hp2 hpi4 (by positivity) Real.pi_pos.le
            _ = 64 := by norm_num
        have hp4 : Real.pi ^ 4 < 256 := by
          calc Real.pi ^ 4 = Real.pi ^ 2 * Real.pi ^ 2 := by ring
            _ < 16 * 16 := mul_lt_mul'' hp2 hp2 (by positivity) (by positivity)
            _ = 256 := by norm_num
        have b1 : (3 / 2) * (y : ℝ) ^ 3 * ∫ t in (0 : ℝ)..Real.pi, t ^ 2 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) ≤ 12300 := by
          calc _ ≤ (3 / 2) * (y : ℝ) ^ 3 * (16 / ((y : ℝ) / (2 * Real.pi)) ^ 3) :=
                mul_le_mul_of_nonneg_left (int_t2_exp_le ha_pos) (by positivity)
            _ = 192 * Real.pi ^ 3 := by field_simp [hy_pos.ne', Real.pi_ne_zero]; ring
            _ ≤ 12300 := by linarith
        have b2 : (3 / 2) * (y : ℝ) ^ 2 * ∫ t in (0 : ℝ)..Real.pi, t * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) ≤ 400 := by
          calc _ ≤ (3 / 2) * (y : ℝ) ^ 2 * (4 / ((y : ℝ) / (2 * Real.pi)) ^ 2) :=
                mul_le_mul_of_nonneg_left (int_t_exp_le ha_pos) (by positivity)
            _ = 24 * Real.pi ^ 2 := by field_simp [hy_pos.ne', Real.pi_ne_zero]; ring
            _ ≤ 400 := by linarith
        have b3 : (y : ℝ) * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) ≤ 10 := by
          calc _ ≤ (y : ℝ) * (1 / ((y : ℝ) / (2 * Real.pi))) :=
                mul_le_mul_of_nonneg_left (int_exp_neg_le ha_pos) (by positivity)
            _ = 2 * Real.pi := by field_simp [hy_pos.ne', Real.pi_ne_zero]
            _ ≤ 10 := by linarith
        have b4 : ((y : ℝ) ^ 4 / 6) * ∫ t in (0 : ℝ)..Real.pi, t ^ 3 * Real.exp (-((y : ℝ) / (2 * Real.pi)) * t) ≤ 66000 := by
          calc _ ≤ ((y : ℝ) ^ 4 / 6) * (96 / ((y : ℝ) / (2 * Real.pi)) ^ 4) :=
                mul_le_mul_of_nonneg_left (int_t3_exp_le ha_pos) (by positivity)
            _ = 256 * Real.pi ^ 4 := by field_simp [hy_pos.ne', Real.pi_ne_zero]; ring
            _ ≤ 66000 := by linarith
        linarith
      calc |∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t)|
          ≤ ∫ t in (0 : ℝ)..Real.pi, |h3 t * Real.sin ((x : ℝ) * t)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ t in (0 : ℝ)..Real.pi, B t :=
            intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_h3.mul (by fun_prop)).abs.intervalIntegrable _ _)
              ((by dsimp [B]; fun_prop : Continuous _).intervalIntegrable _ _) hpt
        _ ≤ 80000 := hB_int
    have htri : |(∫ t in (0 : ℝ)..Real.pi, h t * Real.cos ((x : ℝ) * t)) -
        Real.exp (-(y : ℝ) * Real.pi) * (y : ℝ) * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)| ≤
        80001 / |(x : ℝ)| ^ 3 := by
      rw [hexact]
      have hterm2 : |(1 / (x : ℝ) ^ 3) * ∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t)| ≤ 80000 / |(x : ℝ)| ^ 3 := by
        rw [abs_mul, abs_div, abs_one, abs_pow, one_div]
        calc (|(x : ℝ)| ^ 3)⁻¹ * |∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t)|
            ≤ (|(x : ℝ)| ^ 3)⁻¹ * 80000 := mul_le_mul_of_nonneg_left hint3 (by positivity)
          _ = 80000 / |(x : ℝ)| ^ 3 := by ring
      calc _ ≤ |(y : ℝ) ^ 3 * Real.exp (-(y : ℝ) * Real.pi) * Real.cos ((x : ℝ) * Real.pi) /
              ((x : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))| +
              |(1 / (x : ℝ) ^ 3) * ∫ t in (0 : ℝ)..Real.pi, h3 t * Real.sin ((x : ℝ) * t)| :=
            abs_add_le _ _
        _ ≤ 1 / |(x : ℝ)| ^ 3 + 80000 / |(x : ℝ)| ^ 3 := add_le_add hbdy2 hterm2
        _ = 80001 / |(x : ℝ)| ^ 3 := by ring
    calc (1 / Real.pi) * _ ≤ (1 / 3) * (80001 / |(x : ℝ)| ^ 3) := by
          have hpi_inv : 1 / Real.pi ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi3.le
          exact mul_le_mul hpi_inv htri (abs_nonneg _) (by positivity)
      _ ≤ 100000 / |(x : ℝ)| ^ 3 := by
          rw [show (1 / 3 : ℝ) * (80001 / |(x : ℝ)| ^ 3) = (80001 / 3) / |(x : ℝ)| ^ 3 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end RotorLog
end
#print axioms RotorLog.Ginf_dipole_err
