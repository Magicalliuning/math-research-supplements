import GreenInf

/-! Base manuscript by Liuning Peng with Antigravity (Gemini). Endpoint,
calculus and error estimates revised by Liuning Peng with OpenAI Codex.
Apache-2.0. The discrete kernel is from Ferudun, A402155, §3. -/

/-!
# Sharp `O(1 / r³)` dipole asymptotic for the infinite half-plane Green's function `Ginf`

We prove the sharp dipole expansion for the infinite upper half-plane discrete Green's function
`Ginf (x, y) = (1 / π) ∫_0^π (lam t)^y cos(x t) dt` (`y ≥ 1`):

  `|Ginf (x, y) - (1 / π) * y / (x² + y²)| ≤ 100000 / (max |x| y)³`.

Key ingredient: the exact globally smooth parametrization
  `α(t) = 2 * log (sin(t/2) + √(1 + sin²(t/2)))`
satisfying `exp(-α(t)) = lam t` for all `t ∈ [0, π]`, with elementary exact derivatives
  `α'(t) = cos(t/2) / √(1 + sin²(t/2))`,
  `α''(t) = -sin(t/2) / (1 + sin²(t/2))^(3/2)`,
  `α'''(t) = -cos(t/2) (1 - 2 sin²(t/2)) / (2 (1 + sin²(t/2))^(5/2))`.
Comparing `exp(-y α(t))` against `exp(-y t)` gives the `y ≥ |x|` bound directly and the
`|x| > y` bound by three elementary integrations by parts with exact boundary cancellation at
both `t = 0` and `t = π`.
-/

noncomputable section
namespace RotorLog
open Real MeasureTheory

/-- Continuum half-plane dipole kernel `H(x, y) = (1 / π) * y / (x² + y²)`. -/
def dipoleH (x y : ℝ) : ℝ :=
  (1 / Real.pi) * y / (x ^ 2 + y ^ 2)

/-- Globally smooth exponent `α(t) = 2 arsinh(sin(t/2))` satisfying `exp(-α(t)) = lam t` on `[0, π]`. -/
def alphaG (t : ℝ) : ℝ :=
  2 * Real.log (Real.sin (t / 2) + Real.sqrt (1 + Real.sin (t / 2) ^ 2))

def alphaG' (t : ℝ) : ℝ :=
  Real.cos (t / 2) / Real.sqrt (1 + Real.sin (t / 2) ^ 2)

def alphaG'' (t : ℝ) : ℝ :=
  -Real.sin (t / 2) / (1 + Real.sin (t / 2) ^ 2) ^ ((3 : ℝ) / 2)

def alphaG''' (t : ℝ) : ℝ :=
  -(Real.cos (t / 2) * (1 - 2 * Real.sin (t / 2) ^ 2)) /
    (2 * (1 + Real.sin (t / 2) ^ 2) ^ ((5 : ℝ) / 2))

lemma one_add_sin_sq_pos (t : ℝ) : 0 < 1 + Real.sin (t / 2) ^ 2 := by positivity

lemma sin_add_sqrt_pos (t : ℝ) :
    0 < Real.sin (t / 2) + Real.sqrt (1 + Real.sin (t / 2) ^ 2) := by
  have h1 : |Real.sin (t / 2)| < Real.sqrt (1 + Real.sin (t / 2) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le (Real.sin (t / 2))]

lemma alphaG_zero : alphaG 0 = 0 := by
  simp [alphaG]

lemma alphaG_exp_neg_eq_lam {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    Real.exp (-alphaG t) = lam t := by
  set s : ℝ := Real.sin (t / 2)
  set r : ℝ := Real.sqrt (1 + s ^ 2)
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < s + r := sin_add_sqrt_pos t
  have hprod : (r - s) * (s + r) = 1 := by nlinarith [hr2]
  have hinv : (s + r)⁻¹ = r - s := by field_simp [hpos.ne'] at hprod ⊢; linarith
  have hexp : Real.exp (-alphaG t) = (r - s) ^ 2 := by
    unfold alphaG
    rw [show -(2 * Real.log (s + r)) = 2 * (-Real.log (s + r)) by ring,
      show (2 : ℝ) * (-Real.log (s + r)) = ((2 : ℕ) : ℝ) * (-Real.log (s + r)) by norm_num,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hpos, hinv]
  rw [hexp]
  have hcos : 2 - Real.cos t = 1 + 2 * s ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this, Real.cos_sq']; ring
  have hrad : (2 - Real.cos t) ^ 2 - 1 = (2 * s * r) ^ 2 := by
    rw [hcos]; nlinarith [hr2]
  have hsqrt : Real.sqrt ((2 - Real.cos t) ^ 2 - 1) = 2 * s * r := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  unfold lam
  rw [hsqrt, hcos]
  nlinarith [hr2]

lemma hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

lemma hasDerivAt_alphaG (t : ℝ) : HasDerivAt alphaG (alphaG' t) t := by
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 : ℝ)⁻¹)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t hhalf
  have hsq : HasDerivAt (fun x : ℝ => 1 + Real.sin (x / 2) ^ 2)
      (2 * Real.sin (t / 2) * (Real.cos (t / 2) * (1 / 2))) t := by
    have h1 := hsin.pow 2
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using h1.const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + Real.sin (x / 2) ^ 2))
      ((2 * Real.sin (t / 2) * (Real.cos (t / 2) * (1 / 2))) / (2 * Real.sqrt (1 + Real.sin (t / 2) ^ 2))) t :=
    hsq.sqrt (one_add_sin_sq_pos t).ne'
  have hsum := hsin.add hsqrt
  have hlog := hsum.log (sin_add_sqrt_pos t).ne'
  have h2 := hlog.const_mul 2
  refine hasDerivAt_eq h2 ?_
  unfold alphaG'
  dsimp only [Pi.add_apply]
  have hr : Real.sqrt (1 + Real.sin (t / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_add_sin_sq_pos t)).ne'
  have hsr : Real.sin (t / 2) + Real.sqrt (1 + Real.sin (t / 2) ^ 2) ≠ 0 := (sin_add_sqrt_pos t).ne'
  field_simp [hr, hsr]
  ring

lemma hasDerivAt_alphaG' (t : ℝ) : HasDerivAt alphaG' (alphaG'' t) t := by
  have hu_pos : 0 < 1 + Real.sin (t / 2) ^ 2 := one_add_sin_sq_pos t
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 : ℝ)⁻¹)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t hhalf
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t hhalf
  have hu : HasDerivAt (fun x : ℝ => 1 + Real.sin (x / 2) ^ 2)
      (Real.sin (t / 2) * Real.cos (t / 2)) t := by
    refine hasDerivAt_eq ((hsin.pow 2).const_add (1 : ℝ)) ?_
    ring
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + Real.sin (x / 2) ^ 2))
      ((Real.sin (t / 2) * Real.cos (t / 2)) / (2 * Real.sqrt (1 + Real.sin (t / 2) ^ 2))) t :=
    hu.sqrt hu_pos.ne'
  have hdiv := hcos.div hsqrt (Real.sqrt_pos.mpr hu_pos).ne'
  refine hasDerivAt_eq hdiv ?_
  unfold alphaG''
  set u : ℝ := 1 + Real.sin (t / 2) ^ 2
  have hr_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hr2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hpow32 : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hu_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow32, hr2]
  have hsc : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
  have hsc2 : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by linarith
  rw [div_eq_div_iff hu_pos.ne' (by positivity)]
  have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
  calc (-Real.sin (t / 2) * (1 / 2) * Real.sqrt u -
        Real.cos (t / 2) * (Real.sin (t / 2) * Real.cos (t / 2) / (2 * Real.sqrt u))) * (u * Real.sqrt u)
      = (-Real.sin (t / 2) * (1 / 2) * u) * (Real.sqrt u * Real.sqrt u) -
        (Real.cos (t / 2) ^ 2 * Real.sin (t / 2) * u / 2) * (Real.sqrt u / Real.sqrt u) := by ring
    _ = (-Real.sin (t / 2) * (1 / 2) * u) * u -
        (Real.cos (t / 2) ^ 2 * Real.sin (t / 2) * u / 2) * 1 := by rw [hmul, div_self hr_pos.ne']
    _ = -Real.sin (t / 2) * u := by dsimp only [u]; rw [hsc2]; ring

lemma hasDerivAt_alphaG'' (t : ℝ) : HasDerivAt alphaG'' (alphaG''' t) t := by
  have hu_pos : 0 < 1 + Real.sin (t / 2) ^ 2 := one_add_sin_sq_pos t
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 : ℝ)⁻¹)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t hhalf
  have hnsin : HasDerivAt (fun x : ℝ => -Real.sin (x / 2)) (-(Real.cos (t / 2) * (1 / 2))) t :=
    hsin.neg
  have hu : HasDerivAt (fun x : ℝ => 1 + Real.sin (x / 2) ^ 2)
      (Real.sin (t / 2) * Real.cos (t / 2)) t := by
    refine hasDerivAt_eq ((hsin.pow 2).const_add (1 : ℝ)) ?_
    ring
  have hupow : HasDerivAt (fun x : ℝ => (1 + Real.sin (x / 2) ^ 2) ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * (1 + Real.sin (t / 2) ^ 2) ^ (((3 : ℝ) / 2) - 1) *
        (Real.sin (t / 2) * Real.cos (t / 2))) t := by
    refine hasDerivAt_eq (hu.rpow_const (p := (3 : ℝ) / 2) (Or.inl hu_pos.ne')) ?_
    ring
  have hdiv := hnsin.div hupow (Real.rpow_pos_of_pos hu_pos _).ne'
  refine hasDerivAt_eq hdiv ?_
  unfold alphaG'''
  set u : ℝ := 1 + Real.sin (t / 2) ^ 2
  set r : ℝ := Real.sqrt u
  have hsq_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hp12 : u ^ (((3 : ℝ) / 2) - 1) = r := by
    rw [show ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hp32 : u ^ ((3 : ℝ) / 2) = u * r := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hu_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hp52 : u ^ ((5 : ℝ) / 2) = u ^ 2 * r := by
    rw [show (5 : ℝ) / 2 = 2 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hu_pos,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hpow32_sq : (u * r) ^ 2 = u ^ 3 := by rw [mul_pow, hr2]; ring
  rw [hp12, hp32, hp52, hpow32_sq]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc (-(Real.cos (t / 2) * (1 / 2)) * (u * r) -
        -Real.sin (t / 2) * (3 / 2 * r * (Real.sin (t / 2) * Real.cos (t / 2)))) * (2 * (u ^ 2 * r))
      = (Real.cos (t / 2) * (3 * Real.sin (t / 2) ^ 2 - u) * u ^ 2) * r ^ 2 := by ring
    _ = (Real.cos (t / 2) * (3 * Real.sin (t / 2) ^ 2 - u) * u ^ 2) * u := by rw [hr2]
    _ = -(Real.cos (t / 2) * (1 - 2 * Real.sin (t / 2) ^ 2)) * u ^ 3 := by dsimp only [u]; ring

lemma alphaG'_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    0 ≤ alphaG' t ∧ alphaG' t ≤ 1 ∧ 1 - alphaG' t ≤ t ^ 2 / 2 := by
  unfold alphaG'
  set s : ℝ := Real.sin (t / 2)
  set c : ℝ := Real.cos (t / 2)
  set r : ℝ := Real.sqrt (1 + s ^ 2)
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hr_pos : 0 < r := by linarith
  have hge0 : 0 ≤ c / r := div_nonneg hc0 hr_pos.le
  have hle1 : c / r ≤ 1 := (div_le_one hr_pos).mpr (hc1.trans hr1)
  have hgap : 1 - c / r ≤ t ^ 2 / 2 := by
    have hprod : (r - c) * (r + c) = 2 * s ^ 2 := by
      have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    have hrc : 1 ≤ r + c := by linarith
    have hrmc : r - c ≤ 2 * s ^ 2 := by nlinarith
    have hsle : |s| ≤ t / 2 := by
      have h0 : |Real.sin (t / 2)| ≤ |t / 2| := by simpa using Real.abs_sin_sub_sin_le (t / 2) 0
      simpa [s, abs_of_nonneg (show 0 ≤ t / 2 by linarith)] using h0
    have hs2 : s ^ 2 ≤ (t / 2) ^ 2 := by
      nlinarith [sq_abs s, hsle, abs_nonneg s]
    have h1 : 1 - c / r = (r - c) / r := by field_simp [hr_pos.ne']
    rw [h1]
    calc (r - c) / r ≤ (r - c) / 1 := div_le_div_of_nonneg_left (by nlinarith [sq_nonneg s]) zero_lt_one hr1
      _ = r - c := div_one _
      _ ≤ 2 * s ^ 2 := hrmc
      _ ≤ 2 * (t / 2) ^ 2 := by linarith
      _ = t ^ 2 / 2 := by ring
  exact ⟨hge0, hle1, hgap⟩

lemma alphaG_gap_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    t / (2 * Real.pi) ≤ alphaG t ∧ alphaG t ≤ t ∧ t - alphaG t ≤ t ^ 3 / 6 := by
  have hlo : t / (2 * Real.pi) ≤ alphaG t := by
    have hle := lam_le_exp h0 h1
    rw [← alphaG_exp_neg_eq_lam h0 h1] at hle
    have := Real.exp_le_exp.mp hle
    rw [neg_div] at this
    linarith
  have hhi : alphaG t ≤ t := by
    have hmono : MonotoneOn (fun x => x - alphaG x) (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (by
          refine continuousOn_id.sub ?_
          intro x _
          exact (hasDerivAt_alphaG x).continuousAt.continuousWithinAt)
        (fun x _ => ((hasDerivAt_id x).sub (hasDerivAt_alphaG x)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hd : HasDerivAt (fun z => z - alphaG z) (1 - alphaG' x) x :=
            (hasDerivAt_id x).sub (hasDerivAt_alphaG x)
          rw [hd.deriv]
          have ⟨hx0, hx1⟩ := interior_subset hx
          linarith [(alphaG'_bounds hx0 hx1).2.1])
    have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
    simp only [alphaG_zero, sub_self] at this
    linarith
  have hgap : t - alphaG t ≤ t ^ 3 / 6 := by
    have hmono : MonotoneOn (fun x => x ^ 3 / 6 - (x - alphaG x)) (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (by
          refine ((continuous_pow 3).div_const 6).continuousOn.sub (continuousOn_id.sub ?_)
          intro x _
          exact (hasDerivAt_alphaG x).continuousAt.continuousWithinAt)
        (fun x _ =>
          ((((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_id x).sub (hasDerivAt_alphaG x)))).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hd : HasDerivAt (fun z => z ^ 3 / 6 - (z - alphaG z)) ((3 * x ^ 2) / 6 - (1 - alphaG' x)) x :=
            ((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_id x).sub (hasDerivAt_alphaG x))
          rw [hd.deriv]
          have ⟨hx0, hx1⟩ := interior_subset hx
          have hb := (alphaG'_bounds hx0 hx1).2.2
          have : (3 * x ^ 2) / 6 = x ^ 2 / 2 := by ring
          linarith)
    have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
    simp only [alphaG_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at this
    linarith
  exact ⟨hlo, hhi, hgap⟩

lemma alphaG''_abs_le {t : ℝ} (h0 : 0 ≤ t) : |alphaG'' t| ≤ t / 2 := by
  unfold alphaG''
  have hu : 1 ≤ 1 + Real.sin (t / 2) ^ 2 := by linarith [sq_nonneg (Real.sin (t / 2))]
  have hden : 1 ≤ (1 + Real.sin (t / 2) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hu (by norm_num)
  rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < (1 + Real.sin (t / 2) ^ 2) ^ ((3 : ℝ) / 2))]
  calc |Real.sin (t / 2)| / (1 + Real.sin (t / 2) ^ 2) ^ ((3 : ℝ) / 2)
      ≤ |Real.sin (t / 2)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
    _ = |Real.sin (t / 2)| := div_one _
    _ ≤ |t / 2| := by simpa using Real.abs_sin_sub_sin_le (t / 2) 0
    _ = t / 2 := abs_of_nonneg (by linarith)

lemma alphaG'''_abs_le (t : ℝ) : |alphaG''' t| ≤ 1 := by
  unfold alphaG'''
  have hu : 1 ≤ 1 + Real.sin (t / 2) ^ 2 := by linarith [sq_nonneg (Real.sin (t / 2))]
  have hden : 2 ≤ 2 * (1 + Real.sin (t / 2) ^ 2) ^ ((5 : ℝ) / 2) := by
    have := Real.one_le_rpow hu (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
    linarith
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 + Real.sin (t / 2) ^ 2) ^ ((5 : ℝ) / 2))]
  have hc : |Real.cos (t / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hs2 : 0 ≤ Real.sin (t / 2) ^ 2 ∧ Real.sin (t / 2) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have h2 : |1 - 2 * Real.sin (t / 2) ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum : |Real.cos (t / 2)| * |1 - 2 * Real.sin (t / 2) ^ 2| ≤ 1 := by nlinarith [abs_nonneg (Real.cos (t / 2)), abs_nonneg (1 - 2 * Real.sin (t / 2) ^ 2)]
  calc |Real.cos (t / 2)| * |1 - 2 * Real.sin (t / 2) ^ 2| / (2 * (1 + Real.sin (t / 2) ^ 2) ^ ((5 : ℝ) / 2))
      ≤ 1 / 2 := by
        calc _ ≤ 1 / (2 * (1 + Real.sin (t / 2) ^ 2) ^ ((5 : ℝ) / 2)) :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    _ ≤ 1 := by norm_num

/-- Elementary exponential power bounds `u^k ≤ k! * exp u` for `u ≥ 0`, `k = 1, 2, 3`. -/
lemma pow_le_exp_1 {u : ℝ} (_ : 0 ≤ u) : u ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

lemma pow_le_exp_2 {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ 2 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma pow_le_exp_3 {u : ℝ} (hu : 0 ≤ u) : u ^ 3 ≤ 6 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h0 : 0 ≤ u ^ 2 / 2 := by positivity
  linarith

/-- Integral of `exp(-a t)` on `[0, π]` is bounded by `1 / a` for `a > 0`. -/
lemma int_exp_neg_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t) ≤ 1 / a := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (f := Real.exp) (neg_ne_zero.mpr ha.ne')
  simp only [smul_eq_mul, integral_exp, mul_zero, Real.exp_zero] at h1
  have heq : ∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t) = (1 - Real.exp (-a * Real.pi)) / a := by
    have : (-a)⁻¹ * (Real.exp (-a * Real.pi) - 1) = (1 - Real.exp (-a * Real.pi)) / a := by
      field_simp [ha.ne']; ring
    linarith
  rw [heq]
  have hp : 0 < Real.exp (-a * Real.pi) := Real.exp_pos _
  exact div_le_div_of_nonneg_right (by linarith) ha.le

lemma int_t_exp_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..Real.pi, t * Real.exp (-a * t) ≤ 4 / a ^ 2 := by
  calc ∫ t in (0 : ℝ)..Real.pi, t * Real.exp (-a * t)
      ≤ ∫ t in (0 : ℝ)..Real.pi, (2 / a) * Real.exp (-(a / 2) * t) := by
        apply intervalIntegral.integral_mono_on Real.pi_pos.le
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro t ⟨ht0, _⟩
        have h1 : (a / 2) * t ≤ Real.exp ((a / 2) * t) := pow_le_exp_1 (by positivity)
        have h2 : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-((a / 2) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2, Real.exp_neg]
        have he : 0 < Real.exp ((a / 2) * t) := Real.exp_pos _
        have h3 : (a / 2) * t * (Real.exp ((a / 2) * t))⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ he, one_mul]; exact h1
        have h4 : t * (Real.exp ((a / 2) * t))⁻¹ ≤ 2 / a := by
          have : t * (Real.exp ((a / 2) * t))⁻¹ = (2 / a) * ((a / 2) * t * (Real.exp ((a / 2) * t))⁻¹) := by
            field_simp [ha.ne']
          rw [this]; nlinarith [show 0 < 2 / a by positivity]
        nlinarith [Real.exp_pos (-(a / 2) * t)]
    _ = (2 / a) * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(a / 2) * t) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 / a) * (1 / (a / 2)) :=
        mul_le_mul_of_nonneg_left (int_exp_neg_le (by linarith)) (by positivity)
    _ = 4 / a ^ 2 := by field_simp [ha.ne']; ring

lemma int_t2_exp_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..Real.pi, t ^ 2 * Real.exp (-a * t) ≤ 16 / a ^ 3 := by
  calc ∫ t in (0 : ℝ)..Real.pi, t ^ 2 * Real.exp (-a * t)
      ≤ ∫ t in (0 : ℝ)..Real.pi, (8 / a ^ 2) * Real.exp (-(a / 2) * t) := by
        apply intervalIntegral.integral_mono_on Real.pi_pos.le
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro t ⟨ht0, _⟩
        have h1 : ((a / 2) * t) ^ 2 ≤ 2 * Real.exp ((a / 2) * t) := pow_le_exp_2 (by positivity)
        have h2 : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-((a / 2) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2, Real.exp_neg]
        have he : 0 < Real.exp ((a / 2) * t) := Real.exp_pos _
        have h3 : ((a / 2) * t) ^ 2 * (Real.exp ((a / 2) * t))⁻¹ ≤ 2 := by
          rw [mul_inv_le_iff₀ he]; exact h1
        have h4 : t ^ 2 * (Real.exp ((a / 2) * t))⁻¹ ≤ 8 / a ^ 2 := by
          have : t ^ 2 * (Real.exp ((a / 2) * t))⁻¹ = (4 / a ^ 2) * (((a / 2) * t) ^ 2 * (Real.exp ((a / 2) * t))⁻¹) := by
            field_simp [ha.ne']; ring
          rw [this]
          have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / a ^ 2)
          exact hmul.trans_eq (by ring)
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(a / 2) * t)).le
        calc t ^ 2 * (Real.exp (-(a / 2) * t) * (Real.exp ((a / 2) * t))⁻¹)
            = (t ^ 2 * (Real.exp ((a / 2) * t))⁻¹) * Real.exp (-(a / 2) * t) := by ring
          _ ≤ (8 / a ^ 2) * Real.exp (-(a / 2) * t) := hmul
    _ = (8 / a ^ 2) * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(a / 2) * t) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (8 / a ^ 2) * (1 / (a / 2)) :=
        mul_le_mul_of_nonneg_left (int_exp_neg_le (by linarith)) (by positivity)
    _ = 16 / a ^ 3 := by field_simp [ha.ne']; ring

lemma int_t3_exp_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..Real.pi, t ^ 3 * Real.exp (-a * t) ≤ 96 / a ^ 4 := by
  calc ∫ t in (0 : ℝ)..Real.pi, t ^ 3 * Real.exp (-a * t)
      ≤ ∫ t in (0 : ℝ)..Real.pi, (48 / a ^ 3) * Real.exp (-(a / 2) * t) := by
        apply intervalIntegral.integral_mono_on Real.pi_pos.le
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro t ⟨ht0, _⟩
        have h1 : ((a / 2) * t) ^ 3 ≤ 6 * Real.exp ((a / 2) * t) := pow_le_exp_3 (by positivity)
        have h2 : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-((a / 2) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2, Real.exp_neg]
        have he : 0 < Real.exp ((a / 2) * t) := Real.exp_pos _
        have h3 : ((a / 2) * t) ^ 3 * (Real.exp ((a / 2) * t))⁻¹ ≤ 6 := by
          rw [mul_inv_le_iff₀ he]; exact h1
        have h4 : t ^ 3 * (Real.exp ((a / 2) * t))⁻¹ ≤ 48 / a ^ 3 := by
          have : t ^ 3 * (Real.exp ((a / 2) * t))⁻¹ = (8 / a ^ 3) * (((a / 2) * t) ^ 3 * (Real.exp ((a / 2) * t))⁻¹) := by
            field_simp [ha.ne']; ring
          rw [this]
          have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 / a ^ 3)
          exact hmul.trans_eq (by ring)
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(a / 2) * t)).le
        calc t ^ 3 * (Real.exp (-(a / 2) * t) * (Real.exp ((a / 2) * t))⁻¹)
            = (t ^ 3 * (Real.exp ((a / 2) * t))⁻¹) * Real.exp (-(a / 2) * t) := by ring
          _ ≤ (48 / a ^ 3) * Real.exp (-(a / 2) * t) := hmul
    _ = (48 / a ^ 3) * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(a / 2) * t) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (48 / a ^ 3) * (1 / (a / 2)) :=
        mul_le_mul_of_nonneg_left (int_exp_neg_le (by linarith)) (by positivity)
    _ = 96 / a ^ 4 := by field_simp [ha.ne']; ring

/-- Exact FTC identity for `∫_0^π exp(-y t) cos(x t) dt` with integer `x` and `y > 0`. -/
lemma integral_exp_cos_pi (x : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ t in (0 : ℝ)..Real.pi, Real.exp (-y * t) * Real.cos ((x : ℝ) * t) =
      y / ((x : ℝ) ^ 2 + y ^ 2) - Real.exp (-y * Real.pi) * y * Real.cos ((x : ℝ) * Real.pi) / ((x : ℝ) ^ 2 + y ^ 2) := by
  have hden : 0 < (x : ℝ) ^ 2 + y ^ 2 := by positivity
  let F : ℝ → ℝ := fun t =>
    Real.exp (-y * t) * ((x : ℝ) * Real.sin ((x : ℝ) * t) - y * Real.cos ((x : ℝ) * t)) / ((x : ℝ) ^ 2 + y ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-y * t) * Real.cos ((x : ℝ) * t)) t := by
    intro t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-y * s)) (Real.exp (-y * t) * (-y)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -y * s) (-y) t := by simpa using (hasDerivAt_id t).const_mul (-y)
      simpa [mul_comm] using hlin.exp
    have hlinx : HasDerivAt (fun s : ℝ => (x : ℝ) * s) (x : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (x : ℝ)
    have hsin : HasDerivAt (fun s : ℝ => Real.sin ((x : ℝ) * s)) (Real.cos ((x : ℝ) * t) * (x : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((x : ℝ) * t)).comp t hlinx
    have hcos : HasDerivAt (fun s : ℝ => Real.cos ((x : ℝ) * s)) (-Real.sin ((x : ℝ) * t) * (x : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((x : ℝ) * t)).comp t hlinx
    have hcomb := (hsin.const_mul (x : ℝ)).sub (hcos.const_mul y)
    have hmul := (he.mul hcomb).div_const ((x : ℝ) ^ 2 + y ^ 2)
    refine hasDerivAt_eq hmul ?_
    dsimp only [Pi.sub_apply]
    field_simp [hden.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  dsimp only [F]
  rw [Real.sin_int_mul_pi, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, Real.exp_zero]
  field_simp [hden.ne']
  ring

/-- Difference bound `0 ≤ exp(-y α(t)) - exp(-y t) ≤ (y / 6) t³ exp(-y t / (2 π))` on `[0, π]`. -/
lemma exp_alpha_sub_exp_le {y : ℝ} (hy : 0 < y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    0 ≤ Real.exp (-y * alphaG t) - Real.exp (-y * t) ∧
    Real.exp (-y * alphaG t) - Real.exp (-y * t) ≤ (y / 6) * t ^ 3 * Real.exp (-(y / (2 * Real.pi)) * t) := by
  have ⟨hlo, hhi, hgap⟩ := alphaG_gap_bounds h0 h1
  have h1' : Real.exp (-y * t) ≤ Real.exp (-y * alphaG t) := Real.exp_le_exp.mpr (by nlinarith)
  have hdiff_nn : 0 ≤ Real.exp (-y * alphaG t) - Real.exp (-y * t) := sub_nonneg.mpr h1'
  have hfac : Real.exp (-y * alphaG t) - Real.exp (-y * t) =
      Real.exp (-y * alphaG t) * (1 - Real.exp (-y * (t - alphaG t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1me : 1 - Real.exp (-y * (t - alphaG t)) ≤ y * (t - alphaG t) := by
    have := Real.add_one_le_exp (-y * (t - alphaG t))
    linarith
  have hexp_lo : Real.exp (-y * alphaG t) ≤ Real.exp (-(y / (2 * Real.pi)) * t) := by
    apply Real.exp_le_exp.mpr
    have : -(y * (t / (2 * Real.pi))) = -(y / (2 * Real.pi)) * t := by ring
    nlinarith
  have hle : Real.exp (-y * alphaG t) - Real.exp (-y * t) ≤
      (y / 6) * t ^ 3 * Real.exp (-(y / (2 * Real.pi)) * t) := by
    rw [hfac]
    have hnn1 : 0 ≤ 1 - Real.exp (-y * (t - alphaG t)) := by
      have : Real.exp (-y * (t - alphaG t)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      simpa using sub_nonneg.mpr this
    calc Real.exp (-y * alphaG t) * (1 - Real.exp (-y * (t - alphaG t)))
        ≤ Real.exp (-(y / (2 * Real.pi)) * t) * (y * (t - alphaG t)) :=
          mul_le_mul hexp_lo h1me hnn1 (Real.exp_pos _).le
      _ ≤ Real.exp (-(y / (2 * Real.pi)) * t) * (y * (t ^ 3 / 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hy.le) (Real.exp_pos _).le
      _ = (y / 6) * t ^ 3 * Real.exp (-(y / (2 * Real.pi)) * t) := by ring
  exact ⟨hdiff_nn, hle⟩


end RotorLog
end
