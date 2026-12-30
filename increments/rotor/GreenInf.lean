import GreenBounds

noncomputable section
namespace RotorLog
open Finset Real

/-! ## Infinite half-plane Green's function `Ginf` and comparison with `GR R` -/

/-- Fourier kernel `λ(t) = 2 - cos t - √((2 - cos t)² - 1)`. -/
def lam (t : ℝ) : ℝ := 2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)

lemma lam_bounds (t : ℝ) : 0 < lam t ∧ lam t ≤ 1 := by
  have hc : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  set u : ℝ := 2 - Real.cos t
  have hu : 1 ≤ u ∧ u ≤ 3 := ⟨by linarith, by linarith⟩
  have hsq : Real.sqrt (u ^ 2 - 1) ≥ 0 := Real.sqrt_nonneg _
  have hprod : (u - Real.sqrt (u ^ 2 - 1)) * (u + Real.sqrt (u ^ 2 - 1)) = 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  constructor
  · change 0 < u - Real.sqrt (u ^ 2 - 1); nlinarith
  · change u - Real.sqrt (u ^ 2 - 1) ≤ 1; nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]

lemma lam_quad (t : ℝ) : 2 * (2 - Real.cos t) * lam t - (lam t) ^ 2 - 1 = 0 := by
  unfold lam
  set u : ℝ := 2 - Real.cos t
  have h : 0 ≤ u ^ 2 - 1 := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  nlinarith [Real.sq_sqrt h]

/-- Infinite upper half-plane discrete Green's function with pole at `(0, 1)`. -/
def Ginf (p : Pt) : ℝ :=
  if p.2 ≤ 0 then 0
  else (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ p.2.toNat * Real.cos (p.1 * t)

lemma Ginf_zero {p : Pt} (hp : p.2 ≤ 0) : Ginf p = 0 := by simp [Ginf, hp]

lemma Ginf_row1 (m : ℤ) : Ginf (m, 1) = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, lam t * Real.cos (m * t) := by
  simp [Ginf, show (1 : ℤ).toNat = 1 by rfl]

lemma Ginf_lap {p : Pt} (hp : 1 ≤ p.2) :
    lap Ginf p = if p = (0, 1) then 1 else 0 := by
  rcases p with ⟨x, y⟩
  have hcont : ∀ n : ℕ, Continuous (fun t => (lam t) ^ n * Real.cos ((x : ℝ) * t)) := by
    intro n; unfold lam; fun_prop
  have hint : ∀ (n : ℕ) (k : ℤ), IntervalIntegrable (fun t => (lam t) ^ n * Real.cos ((k : ℝ) * t)) MeasureTheory.volume 0 Real.pi :=
    fun n k => (by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _
  have hcos_sum : ∀ t : ℝ, Real.cos (((x + 1 : ℤ) : ℝ) * t) + Real.cos (((x - 1 : ℤ) : ℝ) * t) =
      2 * Real.cos t * Real.cos ((x : ℝ) * t) := by
    intro t
    have e1 : ((x + 1 : ℤ) : ℝ) * t = (x : ℝ) * t + t := by push_cast; ring
    have e2 : ((x - 1 : ℤ) : ℝ) * t = (x : ℝ) * t - t := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  have hcomb_eq : ∀ n : ℕ,
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        (4 * (lam t) ^ (n + 1) * Real.cos (x * t) -
         (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t) -
         (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t) -
         (lam t) ^ (n + 2) * Real.cos (x * t) -
         (lam t) ^ n * Real.cos (x * t)) = 0 := by
    intro n
    have hz : ∀ t : ℝ,
        4 * (lam t) ^ (n + 1) * Real.cos (x * t) -
        (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t) -
        (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t) -
        (lam t) ^ (n + 2) * Real.cos (x * t) -
        (lam t) ^ n * Real.cos (x * t) = 0 := by
      intro t
      linear_combination -(lam t) ^ (n + 1) * hcos_sum t + (lam t) ^ n * Real.cos (x * t) * lam_quad t
    simp_rw [hz]; simp
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - 1 by omega)
  have hy_eq : y = (n : ℤ) + 1 := by omega
  subst hy_eq
  unfold lap
  have hG : ∀ (a : ℤ) (k : ℕ), Ginf (a, (k : ℤ) + 1) =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (k + 1) * Real.cos (a * t) := by
    intro a k; unfold Ginf
    rw [if_neg (by omega)]
    rw [show ((k : ℤ) + 1).toNat = k + 1 by omega]
  have he1 := hG x n
  have he2 := hG (x + 1) n
  have he3 := hG (x - 1) n
  have he4 : Ginf (x, (n : ℤ) + 1 + 1) = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 2) * Real.cos (x * t) := by
    simpa [add_assoc] using hG x (n + 1)
  rw [he1, he2, he3, he4]
  have hlow : Ginf (x, (n : ℤ) + 1 - 1) =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ n * Real.cos (x * t)) -
      (if n = 0 ∧ x = 0 then 1 else 0) := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, sub_self, pow_zero, one_mul, true_and]
      rw [Ginf_zero (p := (x, 0)) le_rfl]
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.pi_ne_zero]
      · rw [if_neg hx0, sub_zero]
        have hx0' : (x : ℝ) ≠ 0 := by exact_mod_cast hx0
        have hint0 : ∫ t in (0 : ℝ)..Real.pi, Real.cos ((x : ℝ) * t) =
            (Real.sin ((x : ℝ) * Real.pi) - Real.sin ((x : ℝ) * 0)) / (x : ℝ) := by
          have := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) hx0'
          simp only [smul_eq_mul, integral_cos] at this
          rw [this]; ring
        rw [hint0, Real.sin_int_mul_pi, mul_zero, Real.sin_zero, sub_self, zero_div, mul_zero]
    | succ k =>
      have hk := hG x k
      push_cast at hk ⊢
      rw [show (k : ℤ) + 1 + 1 - 1 = (k : ℤ) + 1 by omega, hk]
      simp
  rw [hlow]
  have hfull :
      4 * ((1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (x * t))) -
      (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t)) -
      (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t)) -
      (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 2) * Real.cos (x * t)) -
      (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi, (lam t) ^ n * Real.cos (x * t)) = 0 := by
    have hfac : ∀ a b c d e : ℝ,
        4 * ((1 / Real.pi) * a) - (1 / Real.pi) * b - (1 / Real.pi) * c -
          (1 / Real.pi) * d - (1 / Real.pi) * e =
        (1 / Real.pi) * (4 * a - b - c - d - e) := fun _ _ _ _ _ => by ring
    rw [hfac]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hint (n + 1) x).const_mul 4) (hint (n + 1) (x + 1)),
      ← intervalIntegral.integral_sub (((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))) (hint (n + 1) (x - 1)),
      ← intervalIntegral.integral_sub ((((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))).sub (hint (n + 1) (x - 1))) (hint (n + 2) x),
      ← intervalIntegral.integral_sub (((((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))).sub (hint (n + 1) (x - 1))).sub (hint (n + 2) x)) (hint n x)]
    exact (congrArg (fun z => (1 / Real.pi) * z) (intervalIntegral.integral_congr fun t _ => by ring)).trans (hcomb_eq n)
  have hcond : (if (x, (n : ℤ) + 1) = (0, 1) then (1 : ℝ) else 0) = if n = 0 ∧ x = 0 then 1 else 0 := by
    simp [Prod.ext_iff, and_comm]
  rw [hcond]; linarith [hfull]

/-- Elementary decay `λ(t) ≤ exp(-t / (2π))` for `t ∈ [0, π]`. -/
lemma lam_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    lam t ≤ Real.exp (-t / (2 * Real.pi)) := by
  have hc : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcm : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  set u : ℝ := 2 - Real.cos t
  have hprod : lam t * (u + Real.sqrt (u ^ 2 - 1)) = 1 := by
    unfold lam; nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  have h1mc : 2 * (t / Real.pi) ^ 2 ≤ 1 - Real.cos t := by
    have hs := Real.mul_le_sin (show 0 ≤ t / 2 by linarith) (show t / 2 ≤ Real.pi / 2 by linarith)
    have hs' : t / Real.pi ≤ Real.sin (t / 2) := by
      have : 2 / Real.pi * (t / 2) = t / Real.pi := by ring
      linarith
    have hsq : (t / Real.pi) ^ 2 ≤ (Real.sin (t / 2)) ^ 2 := by
      nlinarith [show 0 ≤ t / Real.pi by positivity]
    have hcos : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      rw [this, Real.cos_sq']; ring
    rw [hcos]; linarith
  have hsq_ge : 2 * t / Real.pi ≤ Real.sqrt (u ^ 2 - 1) := by
    have hfac : u ^ 2 - 1 = (1 - Real.cos t) * (3 - Real.cos t) := by dsimp [u]; ring
    rw [hfac]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_eq : (2 * t / Real.pi) ^ 2 = 4 * (t / Real.pi) ^ 2 := by ring
    rw [hsq_eq]
    nlinarith [h1mc, hc, show 0 ≤ (t / Real.pi) ^ 2 by positivity]
  have hexp_le : Real.exp (t / (2 * Real.pi)) ≤ 1 + 2 * t / Real.pi := by
    set s : ℝ := t / (2 * Real.pi)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 / 2 := by dsimp [s]; rw [div_le_iff₀ (by positivity)]; linarith
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun w => 1 + 4 * w - Real.exp w) (4 - Real.exp x) x := fun x => by
      have h1' : HasDerivAt (fun w : ℝ => 1 + 4 * w) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).const_add 1
      exact h1'.sub (Real.hasDerivAt_exp x)
    have hmono : MonotoneOn (fun w => 1 + 4 * w - Real.exp w) (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          have ⟨_, hx1⟩ := interior_subset hx
          have : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          linarith [Real.exp_one_lt_d9])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at this
    dsimp [s] at this
    have h4 : 4 * (t / (2 * Real.pi)) = 2 * t / Real.pi := by ring
    linarith
  have hden : Real.exp (t / (2 * Real.pi)) ≤ u + Real.sqrt (u ^ 2 - 1) := by linarith
  have heq : Real.exp (-t / (2 * Real.pi)) = (Real.exp (t / (2 * Real.pi)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  have hpos := Real.exp_pos (t / (2 * Real.pi))
  have hden_pos : 0 < u + Real.sqrt (u ^ 2 - 1) := lt_of_lt_of_le hpos hden
  calc lam t = (u + Real.sqrt (u ^ 2 - 1))⁻¹ := by
        field_simp [hden_pos.ne'] at hprod ⊢; linarith
    _ ≤ (Real.exp (t / (2 * Real.pi)))⁻¹ := inv_anti₀ hpos hden

/-- Decay of `Ginf` in `y`: `|Ginf (x, y)| ≤ 2 / y`. -/
lemma Ginf_le_y {x y : ℤ} (hy : 1 ≤ y) : |Ginf (x, y)| ≤ 2 / (y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  unfold Ginf; rw [if_neg (by omega)]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hbound : |∫ t in (0 : ℝ)..Real.pi, (lam t) ^ y.toNat * Real.cos (x * t)| ≤
      ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
    calc |∫ t in (0 : ℝ)..Real.pi, (lam t) ^ y.toNat * Real.cos (x * t)|
        ≤ ∫ t in (0 : ℝ)..Real.pi, |(lam t) ^ y.toNat * Real.cos (x * t)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
          apply intervalIntegral.integral_mono_on Real.pi_pos.le
            ((by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
          intro t ⟨ht0, ht1⟩
          have hl := lam_bounds t
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl.1.le _)]
          calc (lam t) ^ y.toNat * |Real.cos (x * t)|
              ≤ (lam t) ^ y.toNat * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hl.1.le _)
            _ = (lam t) ^ y.toNat := mul_one _
            _ ≤ (Real.exp (-t / (2 * Real.pi))) ^ y.toNat := pow_le_pow_left₀ hl.1.le (lam_le_exp ht0 ht1) _
            _ = Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
                rw [← Real.exp_nat_mul]
                have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
                rw [hyt]; congr 1; ring
  have hcomp : ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) ≤
      2 * Real.pi / (y : ℝ) := by
    set c : ℝ := -(y : ℝ) / (2 * Real.pi)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact div_ne_zero (neg_ne_zero.mpr hy_pos.ne') (by positivity)
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (f := Real.exp) hc_ne
    simp only [smul_eq_mul, integral_exp, mul_zero, Real.exp_zero] at h1
    have hval : ∫ t in (0 : ℝ)..Real.pi, Real.exp (c * t) = (Real.exp (c * Real.pi) - 1) / c := by
      rw [h1]; ring
    rw [hval]
    have hcp : c * Real.pi = -(y : ℝ) / 2 := by dsimp [c]; field_simp [Real.pi_ne_zero]
    rw [hcp]
    have he_pos : 0 < Real.exp (-(y : ℝ) / 2) := Real.exp_pos _
    have hinv : (Real.exp (-(y : ℝ) / 2) - 1) / c = (2 * Real.pi / (y : ℝ)) * (1 - Real.exp (-(y : ℝ) / 2)) := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    rw [hinv]
    nlinarith [show 0 < 2 * Real.pi / (y : ℝ) by positivity]
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (2 * Real.pi / (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound.trans hcomp) (by positivity)
    _ = 2 / (y : ℝ) := by field_simp [Real.pi_ne_zero]

/-- Decay of `Ginf` in `x`: `|Ginf (x, y)| ≤ 1 / |x|` for `x ≠ 0, y ≥ 1`. -/
lemma Ginf_le_x {x y : ℤ} (hx : x ≠ 0) (hy : 1 ≤ y) : |Ginf (x, y)| ≤ 1 / |(x : ℝ)| := by
  have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  unfold Ginf; rw [if_neg (by omega)]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  set n : ℕ := y.toNat
  set ε : ℝ := min Real.pi (1 / |(x : ℝ)|)
  have hε0 : 0 < ε := lt_min Real.pi_pos (by positivity)
  have hεpi : ε ≤ Real.pi := min_le_left _ _
  have hεx : ε ≤ 1 / |(x : ℝ)| := min_le_right _ _
  have hint_full : ∀ a b : ℝ, IntervalIntegrable (fun t => (lam t) ^ n * Real.cos (x * t)) MeasureTheory.volume a b :=
    fun a b => (by unfold lam; fun_prop : Continuous _).intervalIntegrable a b
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hint_full 0 ε) (hint_full ε Real.pi)).symm
  rw [hsplit]
  have hpart1 : |∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)| ≤ 1 / |(x : ℝ)| := by
    calc |∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)|
        ≤ ∫ t in (0 : ℝ)..ε, |(lam t) ^ n * Real.cos (x * t)| :=
          intervalIntegral.abs_integral_le_integral_abs hε0.le
      _ ≤ ∫ _t in (0 : ℝ)..ε, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hε0.le
            ((by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _)
            (intervalIntegrable_const)
          intro t _
          have hl := lam_bounds t
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl.1.le _)]
          have hp1 : (lam t) ^ n ≤ 1 := pow_le_one₀ hl.1.le hl.2
          have hc1 : |Real.cos ((x : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
          nlinarith [pow_nonneg hl.1.le n, abs_nonneg (Real.cos ((x : ℝ) * t))]
      _ = ε := by simp
      _ ≤ 1 / |(x : ℝ)| := hεx
  have hpart2 : |∫ t in ε..Real.pi, (lam t) ^ n * Real.cos (x * t)| ≤ 2 / |(x : ℝ)| := by
    by_cases hεeq : ε = Real.pi
    · rw [hεeq, intervalIntegral.integral_same, abs_zero]; positivity
    · have hεlt : ε < Real.pi := lt_of_le_of_ne hεpi hεeq
      have hlam_deriv : ∀ t ∈ Set.uIcc ε Real.pi,
          HasDerivAt lam (-Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le hεlt.le] at ht
        have hc : Real.cos t < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨(lt_of_lt_of_le hε0 ht.1).le, ht.2⟩ (lt_of_lt_of_le hε0 ht.1)
        have hpos : 0 < (2 - Real.cos t) ^ 2 - 1 := by nlinarith [Real.neg_one_le_cos t]
        have hd_u : HasDerivAt (fun s => 2 - Real.cos s) (Real.sin t) t := by
          simpa using (Real.hasDerivAt_cos t).const_sub 2
        have hd_rad : HasDerivAt (fun s => (2 - Real.cos s) ^ 2 - 1) (2 * (2 - Real.cos t) * Real.sin t) t := by
          simpa [pow_one] using (hd_u.pow 2).sub_const 1
        have hd_sq := hd_rad.sqrt hpos.ne'
        have hd := hd_u.sub hd_sq
        change HasDerivAt (fun s => 2 - Real.cos s - Real.sqrt ((2 - Real.cos s) ^ 2 - 1)) _ t
        have hsqrt_ne : Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        refine hd.congr_deriv ?_
        unfold lam; field_simp [hsqrt_ne]; ring
      let u := fun t => (lam t) ^ n
      let u' := fun t => (n : ℝ) * (lam t) ^ (n - 1) * (-Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1))
      let v := fun t => Real.sin ((x : ℝ) * t) / (x : ℝ)
      let v' := fun t => Real.cos ((x : ℝ) * t)
      have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast hx
      have hu : ∀ t ∈ Set.uIcc ε Real.pi, HasDerivAt u (u' t) t := fun t ht => (hlam_deriv t ht).pow n
      have hv : ∀ t ∈ Set.uIcc ε Real.pi, HasDerivAt v (v' t) t := fun t _ => by
        dsimp [v, v']
        have h1 : HasDerivAt (fun s => Real.sin ((x : ℝ) * s) / (x : ℝ))
            (Real.cos ((x : ℝ) * t) * ((x : ℝ) * 1) / (x : ℝ)) t :=
          ((hasDerivAt_id t).const_mul (x : ℝ)).sin.div_const (x : ℝ)
        exact h1.congr_deriv (by field_simp [hx_ne])
      have hu'_int : IntervalIntegrable u' MeasureTheory.volume ε Real.pi := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hεlt.le]
        intro t ht
        have hc : Real.cos t < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨(lt_of_lt_of_le hε0 ht.1).le, ht.2⟩ (lt_of_lt_of_le hε0 ht.1)
        have hpos : 0 < (2 - Real.cos t) ^ 2 - 1 := by nlinarith [Real.neg_one_le_cos t]
        have hcont : ContinuousAt u' t := by
          dsimp [u']; unfold lam
          have hsq : Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          fun_prop (disch := exact hsq)
        exact hcont.continuousWithinAt
      have hv'_int : IntervalIntegrable v' MeasureTheory.volume ε Real.pi :=
        (by dsimp [v']; fun_prop : Continuous _).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      change ∫ t in ε..Real.pi, u t * v' t = _ at hibp
      rw [hibp]
      have hsin_pi : v Real.pi = 0 := by dsimp [v]; rw [Real.sin_int_mul_pi, zero_div]
      rw [hsin_pi, mul_zero, zero_sub]
      have hu'_nonpos : ∀ t ∈ Set.Icc ε Real.pi, u' t ≤ 0 := by
        intro t ht; dsimp [u']
        have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans hε0.le ht.1) ht.2
        have hl := (lam_bounds t).1.le
        have hsq : 0 ≤ Real.sqrt ((2 - Real.cos t) ^ 2 - 1) := Real.sqrt_nonneg _
        have hnum : -Real.sin t * lam t ≤ 0 := by nlinarith
        have hdiv : -Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum hsq
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiv
      have hterm1 : |u ε * v ε| ≤ 1 / |(x : ℝ)| := by
        dsimp [u, v]; rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg (lam_bounds ε).1.le _)]
        have hp1 : (lam ε) ^ n ≤ 1 := pow_le_one₀ (lam_bounds ε).1.le (lam_bounds ε).2
        calc (lam ε) ^ n * (|Real.sin (x * ε)| / |(x : ℝ)|)
            ≤ 1 * (1 / |(x : ℝ)|) := by
              apply mul_le_mul hp1 (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
                (by positivity) (by norm_num)
          _ = 1 / |(x : ℝ)| := one_mul _
      have hterm2 : |∫ t in ε..Real.pi, u' t * v t| ≤ 1 / |(x : ℝ)| := by
        calc |∫ t in ε..Real.pi, u' t * v t|
            ≤ ∫ t in ε..Real.pi, |u' t * v t| := intervalIntegral.abs_integral_le_integral_abs hεlt.le
          _ ≤ ∫ t in ε..Real.pi, (-u' t) / |(x : ℝ)| := by
              apply intervalIntegral.integral_mono_on hεlt.le
                ((hu'_int.mul_continuousOn (by dsimp [v]; fun_prop : Continuous v).continuousOn).abs)
                (hu'_int.neg.div_const _)
              intro t ht
              have hnp := hu'_nonpos t ht
              dsimp [v]; rw [abs_mul, abs_of_nonpos hnp, abs_div]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (by linarith) |>.trans_eq (by ring)
          _ = (∫ t in ε..Real.pi, (-u' t)) / |(x : ℝ)| := intervalIntegral.integral_div _ _
          _ = (u ε - u Real.pi) / |(x : ℝ)| := by
              congr 1
              rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'_int]
              ring
          _ ≤ 1 / |(x : ℝ)| := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have h1 := (lam_bounds ε).2
              have h2 := (lam_bounds Real.pi).1.le
              dsimp [u]
              linarith [pow_le_one₀ (lam_bounds ε).1.le h1 (n := n), pow_nonneg h2 n]
      calc |- (u ε * v ε) - ∫ t in ε..Real.pi, u' t * v t|
          ≤ |u ε * v ε| + |∫ t in ε..Real.pi, u' t * v t| := by
            have := abs_add_le (-(u ε * v ε)) (-(∫ t in ε..Real.pi, u' t * v t))
            simpa [sub_eq_add_neg, abs_neg] using this
        _ ≤ 1 / |(x : ℝ)| + 1 / |(x : ℝ)| := add_le_add hterm1 hterm2
        _ = 2 / |(x : ℝ)| := by ring
  have hsum : |(∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)) +
      ∫ t in ε..Real.pi, (lam t) ^ n * Real.cos (x * t)| ≤ 3 / |(x : ℝ)| := by
    calc _ ≤ |∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)| +
              |∫ t in ε..Real.pi, (lam t) ^ n * Real.cos (x * t)| := abs_add_le _ _
      _ ≤ 1 / |(x : ℝ)| + 2 / |(x : ℝ)| := add_le_add hpart1 hpart2
      _ = 3 / |(x : ℝ)| := by ring
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (3 / |(x : ℝ)|) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 / |(x : ℝ)| := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity),
          div_mul_cancel₀ _ hx_pos.ne']
        linarith [Real.pi_gt_three]

/-- Combined inverse-distance bound on `Ginf`: `|Ginf (x, y)| ≤ 2 / max |x| y`. -/
theorem Ginf_le_inv {x y : ℤ} (hy : 1 ≤ y) :
    |Ginf (x, y)| ≤ 2 / max |(x : ℝ)| (y : ℝ) := by
  by_cases h : |(x : ℝ)| ≤ (y : ℝ)
  · rw [max_eq_right h]; exact Ginf_le_y hy
  · push Not at h; rw [max_eq_left h.le]
    have hx : x ≠ 0 := by intro hz; subst hz; simp at h; omega
    exact (Ginf_le_x hx hy).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Exact comparison between `Ginf (0, 1) = q 0` and finite rectangle `GR R (0, 1)`. -/
theorem Ginf_sub_GR {R : ℕ} (hR : 1 ≤ R) :
    |Ginf (0, 1) - GR R (0, 1)| ≤ 20480 / ((R : ℝ) + 1) ^ 2 := by
  have hrepr := green_repr hR (f := Ginf) (fun x => Ginf_zero le_rfl)
  have hsum_lap : ∑ v ∈ box R, GR R v * lap Ginf v = GR R (0, 1) := by
    have hcongr : ∑ v ∈ box R, GR R v * lap Ginf v =
        ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
      rw [Ginf_lap hy]; by_cases he : v = (0, 1) <;> simp [he]
    rw [hcongr, Finset.sum_ite_eq']
    simp [show ((0 : ℤ), (1 : ℤ)) ∈ box R by simp [box]; omega]
  rw [hsum_lap] at hrepr
  have hdiff : Ginf (0, 1) - GR R (0, 1) = ∑ w ∈ outerPlus R, Ginf w * pR R w := by linarith
  rw [hdiff]
  have hcard : (outerPlus R).card ≤ 5 * (R + 1) := by
    let s1 := (Icc (-(R : ℤ)) R).image (fun x => (x, (R : ℤ) + 1))
    let s2 := (Icc (1 : ℤ) R).image (fun y => ((R : ℤ) + 1, y))
    let s3 := (Icc (1 : ℤ) R).image (fun y => (-(R : ℤ) - 1, y))
    have c1 : s1.card ≤ 2 * R + 1 := card_image_le.trans (by simp [Int.card_Icc]; omega)
    have c2 : s2.card ≤ R := card_image_le.trans (by simp [Int.card_Icc])
    have c3 : s3.card ≤ R := card_image_le.trans (by simp [Int.card_Icc])
    have h12 : (s1 ∪ (s2 ∪ s3)).card ≤ s1.card + (s2 ∪ s3).card := card_union_le s1 (s2 ∪ s3)
    have h23 : (s2 ∪ s3).card ≤ s2.card + s3.card := card_union_le s2 s3
    change (s1 ∪ (s2 ∪ s3)).card ≤ 5 * (R + 1)
    omega
  have hpt : ∀ w ∈ outerPlus R, |Ginf w * pR R w| ≤ 4096 / ((R : ℝ) + 1) ^ 3 := by
    intro w hw
    have ⟨hy, hmax, hy_le⟩ : 1 ≤ w.2 ∧ (R : ℝ) + 1 ≤ max |(w.1 : ℝ)| (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ (R : ℝ) + 1 := by
      simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
      rcases hw with ⟨x, _, rfl⟩ | (⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩)
      · exact ⟨by omega, le_max_of_le_right (by push_cast; rfl), by push_cast; rfl⟩
      · exact ⟨hy'.1, le_max_of_le_left (by push_cast; rw [abs_of_nonneg (by positivity)]), by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
      · exact ⟨hy'.1, le_max_of_le_left (by push_cast; rw [abs_of_nonpos (by linarith)]; linarith), by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
    rw [abs_mul, abs_of_nonneg (pR_nonneg R w)]
    have hG : |Ginf w| ≤ 2 / ((R : ℝ) + 1) :=
      (Ginf_le_inv hy).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmax)
    have hP : pR R w ≤ 2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3 :=
      (pR_le hR hw).trans (by gcongr)
    calc |Ginf w| * pR R w
        ≤ (2 / ((R : ℝ) + 1)) * (2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3) :=
          mul_le_mul hG hP (pR_nonneg R w) (by positivity)
      _ = 4096 / ((R : ℝ) + 1) ^ 3 := by
          have : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
  calc |∑ w ∈ outerPlus R, Ginf w * pR R w|
      ≤ ∑ w ∈ outerPlus R, |Ginf w * pR R w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ outerPlus R, (4096 / ((R : ℝ) + 1) ^ 3) := Finset.sum_le_sum hpt
    _ = ((outerPlus R).card : ℝ) * (4096 / ((R : ℝ) + 1) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * ((R : ℝ) + 1)) * (4096 / ((R : ℝ) + 1) ^ 3) := by
        gcongr; exact_mod_cast hcard
    _ = 20480 / ((R : ℝ) + 1) ^ 2 := by
        have : (R : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]; ring

end RotorLog
end
