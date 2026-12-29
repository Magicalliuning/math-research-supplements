import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Exact One-Point Tail Quadrature for At Most Two Vertices Beyond a Plane

Formalizes the quadrature formula (8) and its second-level refinement from
`0thomas-2` ("A quadrature formula for the last two vertices"), together with
the exact 3D simplex cross-sectional area identity proving that any finite
collection of tetrahedra (e.g. a coned boundary triangulation of a convex
polyhedron in `ℝ³`) with at most two distinct vertex levels strictly beyond `a`
satisfies the exact one-point quadrature rule `∫ t in a..d, t * g t = w * g f`.
-/

noncomputable section
namespace Lean13.TailQuad

open Real Set MeasureTheory intervalIntegral

/-- Auxiliary convex increasing function `F(a, s) = √((s - a)³ (s + 3a))`. -/
def quadF (a s : ℝ) : ℝ :=
  Real.sqrt ((s - a) ^ 3 * (s + 3 * a))

theorem quadF_nonneg (a s : ℝ) : 0 ≤ quadF a s := Real.sqrt_nonneg _

theorem quadF_sq {a s : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) :
    quadF a s ^ 2 = (s - a) ^ 3 * (s + 3 * a) := by
  apply Real.sq_sqrt
  have h1 : 0 ≤ s - a := sub_nonneg.mpr hs
  have h2 : 0 ≤ s + 3 * a := by linarith
  exact mul_nonneg (pow_nonneg h1 3) h2

theorem quadF_self (a : ℝ) : quadF a a = 0 := by simp [quadF]

theorem quadF_pos {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) : 0 < quadF a s := by
  apply Real.sqrt_pos.mpr
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  exact mul_pos (pow_pos h1 3) h2

/-- Tangent intercept `s - F(a, s) / F'(a, s)` for `s > a`. -/
def tangIntercept (a s : ℝ) : ℝ :=
  s - (s - a) * (s + 3 * a) / (2 * (s + 2 * a))

/-- Secant intercept of `quadF a` through `E` and `D`, collapsing to the tangent intercept
when `E = D`. -/
def secIntercept (a E D : ℝ) : ℝ :=
  if E < D then (E * quadF a D - D * quadF a E) / (quadF a D - quadF a E)
  else tangIntercept a D

/-- Quadrature weight `w` matching `∫ t in a..d, t * g t = w * g f`. -/
def quadWeight (a E D : ℝ) : ℝ :=
  if a < D then quadF a D ^ 2 / (12 * (D - secIntercept a E D) ^ 2) else 0

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hr : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 2)) ((1 / 2 : ℝ) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hfn := hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.sqrt_eq_rpow t)
  refine hfn.congr_deriv ?_
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hx).ne']

/-- Exact quadratic moment identity: `∫ t in a..s, t * (s - t)² = F(a, s)² / 12`. -/
theorem integral_t_mul_sq {a s : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) :
    ∫ t in a..s, t * (s - t) ^ 2 = quadF a s ^ 2 / 12 := by
  let P : ℝ → ℝ := fun t => s ^ 2 * t ^ 2 / 2 - 2 * s * t ^ 3 / 3 + t ^ 4 / 4
  have hderiv : ∀ t ∈ uIcc a s, HasDerivAt P (t * (s - t) ^ 2) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      rw [show (fun x : ℝ => x ^ 2) = fun x => x * x by funext x; ring]
      exact (ht.mul ht).congr_deriv (by ring)
    have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      rw [show (fun x : ℝ => x ^ 3) = fun x => x ^ 2 * x by funext x; ring,
          show 3 * t ^ 2 = 2 * t * t + t ^ 2 * 1 by ring]; exact ht2.mul ht
    have ht4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
      rw [show (fun x : ℝ => x ^ 4) = fun x => x ^ 3 * x by funext x; ring,
          show 4 * t ^ 3 = 3 * t ^ 2 * t + t ^ 3 * 1 by ring]; exact ht3.mul ht
    have h1 : HasDerivAt (fun x : ℝ => s ^ 2 * x ^ 2 / 2) (s ^ 2 * t) t := by
      rw [show (fun x : ℝ => s ^ 2 * x ^ 2 / 2) = fun x => s ^ 2 * x ^ 2 * (2 : ℝ)⁻¹ by funext x; ring,
          show s ^ 2 * t = s ^ 2 * (2 * t) * (2 : ℝ)⁻¹ by ring]
      exact (ht2.const_mul (s ^ 2)).mul_const (2 : ℝ)⁻¹
    have h2 : HasDerivAt (fun x : ℝ => 2 * s * x ^ 3 / 3) (2 * s * t ^ 2) t := by
      rw [show (fun x : ℝ => 2 * s * x ^ 3 / 3) = fun x => 2 * s * x ^ 3 * (3 : ℝ)⁻¹ by funext x; ring,
          show 2 * s * t ^ 2 = 2 * s * (3 * t ^ 2) * (3 : ℝ)⁻¹ by ring]
      exact (ht3.const_mul (2 * s)).mul_const (3 : ℝ)⁻¹
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
      rw [show (fun x : ℝ => x ^ 4 / 4) = fun x => x ^ 4 * (4 : ℝ)⁻¹ by funext x; ring,
          show t ^ 3 = 4 * t ^ 3 * (4 : ℝ)⁻¹ by ring]
      exact ht4.mul_const (4 : ℝ)⁻¹
    rw [show t * (s - t) ^ 2 = s ^ 2 * t - 2 * s * t ^ 2 + t ^ 3 by ring]
    exact (h1.sub h2).add h3
  have hint : IntervalIntegrable (fun t => t * (s - t) ^ 2) volume a s :=
    (by fun_prop : Continuous (fun t => t * (s - t) ^ 2)).intervalIntegrable a s
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, quadF_sq ha hs]
  dsimp [P]; ring

/-- Truncated quadratic moment identity on `[a, d]` for `a ≤ E ≤ d`. -/
theorem integral_t_mul_posSq {a E d : ℝ} (ha : 0 ≤ a) (haE : a ≤ E) (hEd : E ≤ d) :
    ∫ t in a..d, t * (max 0 (E - t)) ^ 2 = quadF a E ^ 2 / 12 := by
  have hc : Continuous (fun t : ℝ => t * (max 0 (E - t)) ^ 2) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a E) (hc.intervalIntegrable E d)]
  have hzero : ∫ t in E..d, t * (max 0 (E - t)) ^ 2 = 0 := by
    have hcongr : EqOn (fun t : ℝ => t * (max 0 (E - t)) ^ 2) (fun _ => 0) (uIcc E d) := by
      intro t ht
      rw [uIcc_of_le hEd] at ht
      have hle : E - t ≤ 0 := sub_nonpos.mpr ht.1
      simp [max_eq_left hle]
    rw [integral_congr hcongr, intervalIntegral.integral_zero]
  have hleft : EqOn (fun t : ℝ => t * (max 0 (E - t)) ^ 2) (fun t => t * (E - t) ^ 2) (uIcc a E) := by
    intro t ht
    rw [uIcc_of_le haE] at ht
    have hge : 0 ≤ E - t := sub_nonneg.mpr ht.2
    simp [max_eq_right hge]
  rw [hzero, add_zero, integral_congr hleft, integral_t_mul_sq ha haE]

/-- Exact linear moment identity: `∫ t in a..D, t * (D - t) = (D - a)² (D + 2a) / 6`. -/
theorem integral_t_mul_lin (a D : ℝ) :
    ∫ t in a..D, t * (D - t) = (D - a) ^ 2 * (D + 2 * a) / 6 := by
  let P : ℝ → ℝ := fun t => D * t ^ 2 / 2 - t ^ 3 / 3
  have hderiv : ∀ t ∈ uIcc a D, HasDerivAt P (t * (D - t)) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      rw [show (fun x : ℝ => x ^ 2) = fun x => x * x by funext x; ring,
          show 2 * t = 1 * t + t * 1 by ring]; exact ht.mul ht
    have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      rw [show (fun x : ℝ => x ^ 3) = fun x => x ^ 2 * x by funext x; ring,
          show 3 * t ^ 2 = 2 * t * t + t ^ 2 * 1 by ring]; exact ht2.mul ht
    have h1 : HasDerivAt (fun x : ℝ => D * x ^ 2 / 2) (D * t) t := by
      rw [show (fun x : ℝ => D * x ^ 2 / 2) = fun x => D * x ^ 2 * (2 : ℝ)⁻¹ by funext x; ring,
          show D * t = D * (2 * t) * (2 : ℝ)⁻¹ by ring]
      exact (ht2.const_mul D).mul_const (2 : ℝ)⁻¹
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      rw [show (fun x : ℝ => x ^ 3 / 3) = fun x => x ^ 3 * (3 : ℝ)⁻¹ by funext x; ring,
          show t ^ 2 = 3 * t ^ 2 * (3 : ℝ)⁻¹ by ring]
      exact ht3.mul_const (3 : ℝ)⁻¹
    rw [show t * (D - t) = D * t - t ^ 2 by ring]
    exact h1.sub h2
  have hint : IntervalIntegrable (fun t => t * (D - t)) volume a D :=
    (by fun_prop : Continuous (fun t => t * (D - t))).intervalIntegrable a D
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [P]; ring

/-- Closed-form derivative formula `F'(a, s) = 2 √(s - a) (s + 2a) / √(s + 3a)` for `s > a`. -/
def quadFDeriv (a s : ℝ) : ℝ :=
  2 * Real.sqrt (s - a) * (s + 2 * a) / Real.sqrt (s + 3 * a)

theorem hasDerivAt_quadF {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) :
    HasDerivAt (quadF a) (quadFDeriv a s) s := by
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  have hp : 0 < (s - a) ^ 3 * (s + 3 * a) := mul_pos (pow_pos h1 3) h2
  have hinner : HasDerivAt (fun x => (x - a) ^ 3 * (x + 3 * a))
      (4 * (s - a) ^ 2 * (s + 2 * a)) s := by
    have ha1 : HasDerivAt (fun x => x - a) 1 s := (hasDerivAt_id s).sub_const a
    have ha1_2 : HasDerivAt (fun x => (x - a) ^ 2) (2 * (s - a)) s := by
      rw [show (fun x => (x - a) ^ 2) = fun x => (x - a) * (x - a) by funext x; ring,
          show 2 * (s - a) = 1 * (s - a) + (s - a) * 1 by ring]; exact ha1.mul ha1
    have ha1_3 : HasDerivAt (fun x => (x - a) ^ 3) (3 * (s - a) ^ 2) s := by
      rw [show (fun x => (x - a) ^ 3) = fun x => (x - a) ^ 2 * (x - a) by funext x; ring,
          show 3 * (s - a) ^ 2 = 2 * (s - a) * (s - a) + (s - a) ^ 2 * 1 by ring]; exact ha1_2.mul ha1
    have ha2 : HasDerivAt (fun x => x + 3 * a) 1 s := (hasDerivAt_id s).add_const (3 * a)
    have hm := ha1_3.mul ha2
    rw [show 4 * (s - a) ^ 2 * (s + 2 * a) = 3 * (s - a) ^ 2 * (s + 3 * a) + (s - a) ^ 3 * 1 by ring]
    exact hm
  have hs_deriv : HasDerivAt (quadF a)
      ((1 / (2 * Real.sqrt ((s - a) ^ 3 * (s + 3 * a)))) * (4 * (s - a) ^ 2 * (s + 2 * a))) s :=
    (hasDerivAt_sqrt_pos hp).comp s hinner
  have hval : (1 / (2 * Real.sqrt ((s - a) ^ 3 * (s + 3 * a)))) * (4 * (s - a) ^ 2 * (s + 2 * a)) =
      quadFDeriv a s := by
    unfold quadFDeriv
    have hsq1 : Real.sqrt ((s - a) ^ 3 * (s + 3 * a)) =
        (s - a) * Real.sqrt (s - a) * Real.sqrt (s + 3 * a) := by
      rw [Real.sqrt_mul (pow_nonneg h1.le 3), show (s - a) ^ 3 = (s - a) ^ 2 * (s - a) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
    rw [hsq1]
    have hn1 : Real.sqrt (s - a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hn2 : Real.sqrt (s + 3 * a) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    have hn3 : s - a ≠ 0 := h1.ne'
    have hsqa : Real.sqrt (s - a) ^ 2 = s - a := Real.sq_sqrt h1.le
    field_simp [hn1, hn2, hn3]
    rw [hsqa]; ring
  exact hval ▸ hs_deriv

theorem quadFDeriv_pos {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) : 0 < quadFDeriv a s := by
  unfold quadFDeriv
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  have h3 : 0 < s + 2 * a := by linarith
  positivity

theorem tangIntercept_eq_sub_div {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) :
    tangIntercept a s = s - quadF a s / quadFDeriv a s := by
  unfold tangIntercept quadFDeriv quadF
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  have h3 : 0 < s + 2 * a := by linarith
  have hsq1 : Real.sqrt ((s - a) ^ 3 * (s + 3 * a)) =
      (s - a) * Real.sqrt (s - a) * Real.sqrt (s + 3 * a) := by
    rw [Real.sqrt_mul (pow_nonneg h1.le 3), show (s - a) ^ 3 = (s - a) ^ 2 * (s - a) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
  rw [hsq1]
  have hn1 : Real.sqrt (s - a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hn2 : Real.sqrt (s + 3 * a) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hn3 : s + 2 * a ≠ 0 := h3.ne'
  field_simp [hn1, hn2, hn3]
  rw [Real.sq_sqrt (by linarith : 0 ≤ s + a * 3)]

theorem hasDerivAt_quadFDeriv {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) :
    HasDerivAt (quadFDeriv a)
      (2 * (s ^ 2 + 4 * a * s + a ^ 2) /
        (Real.sqrt (s - a) * Real.sqrt (s + 3 * a) ^ 3)) s := by
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  have hsr1 : HasDerivAt (fun x => Real.sqrt (x - a)) ((1 / (2 * Real.sqrt (s - a))) * 1) s :=
    (hasDerivAt_sqrt_pos h1).comp s ((hasDerivAt_id s).sub_const a)
  have hsr2 : HasDerivAt (fun x => Real.sqrt (x + 3 * a)) ((1 / (2 * Real.sqrt (s + 3 * a))) * 1) s :=
    (hasDerivAt_sqrt_pos h2).comp s ((hasDerivAt_id s).add_const (3 * a))
  have hnum : HasDerivAt (fun x => 2 * Real.sqrt (x - a) * (x + 2 * a))
      (2 * ((1 / (2 * Real.sqrt (s - a))) * 1) * (s + 2 * a) + 2 * Real.sqrt (s - a) * 1) s :=
    (hsr1.const_mul 2).mul ((hasDerivAt_id s).add_const (2 * a))
  have hdiv := hnum.div hsr2 (Real.sqrt_pos.mpr h2).ne'
  have hval :
      ((2 * (1 / (2 * Real.sqrt (s - a)) * 1) * (s + 2 * a) + 2 * Real.sqrt (s - a) * 1) *
          Real.sqrt (s + 3 * a) -
        2 * Real.sqrt (s - a) * (s + 2 * a) * (1 / (2 * Real.sqrt (s + 3 * a)) * 1)) /
        Real.sqrt (s + 3 * a) ^ 2 =
      2 * (s ^ 2 + 4 * a * s + a ^ 2) / (Real.sqrt (s - a) * Real.sqrt (s + 3 * a) ^ 3) := by
    have hn1 : Real.sqrt (s - a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hn2 : Real.sqrt (s + 3 * a) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    have hsq1 : Real.sqrt (s - a) ^ 2 = s - a := Real.sq_sqrt h1.le
    have hsq2 : Real.sqrt (s + 3 * a) ^ 2 = s + 3 * a := Real.sq_sqrt h2.le
    have hsq2' : Real.sqrt (s + a * 3) ^ 2 = s + a * 3 := Real.sq_sqrt (by linarith)
    rw [show Real.sqrt (s + 3 * a) ^ 3 = Real.sqrt (s + 3 * a) ^ 2 * Real.sqrt (s + 3 * a) by ring]
    field_simp [hn1, hn2]
    rw [hsq1, hsq2']; ring
  exact hval ▸ hdiv

theorem quadFDeriv_strictMonoOn {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (quadFDeriv a) (Ioi a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi a)
  · intro s hs
    exact (hasDerivAt_quadFDeriv ha hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_quadFDeriv ha hs).deriv]
    have h1 : 0 < s - a := sub_pos.mpr hs
    have h2 : 0 < s + 3 * a := by linarith
    have hnum : 0 < 2 * (s ^ 2 + 4 * a * s + a ^ 2) := by nlinarith
    positivity

theorem quadF_strictMonoOn {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (quadF a) (Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici a)
  · exact (by unfold quadF; fun_prop : Continuous (quadF a)).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_quadF ha hs).deriv]
    exact quadFDeriv_pos ha hs

theorem quadF_slope_mono_adjacent {a x y z : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (quadF a y - quadF a x) / (y - x) ≤ (quadF a z - quadF a y) / (z - y) := by
  have hc : Continuous (quadF a) := by unfold quadF; fun_prop
  obtain ⟨c₁, ⟨hxc1, hc1y⟩, hmv1⟩ := exists_deriv_eq_slope (quadF a) hxy hc.continuousOn
    (fun s hs => (hasDerivAt_quadF ha (hax.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, ⟨hyc2, hc2z⟩, hmv2⟩ := exists_deriv_eq_slope (quadF a) hyz hc.continuousOn
    (fun s hs => (hasDerivAt_quadF ha ((hax.trans hxy.le).trans_lt hs.1)).differentiableAt.differentiableWithinAt)
  rw [← hmv1, ← hmv2,
    (hasDerivAt_quadF ha (hax.trans_lt hxc1)).deriv,
    (hasDerivAt_quadF ha ((hax.trans hxy.le).trans_lt hyc2)).deriv]
  exact (quadFDeriv_strictMonoOn ha).monotoneOn
    (hax.trans_lt hxc1) ((hax.trans hxy.le).trans_lt hyc2) (hc1y.le.trans hyc2.le)

theorem quadF_slope_mono_left_end {a x y z : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (quadF a y - quadF a x) / (y - x) ≤ (quadF a z - quadF a x) / (z - x) := by
  have h := quadF_slope_mono_adjacent ha hax hxy hyz
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < z - y := sub_pos.mpr hyz
  have h3 : 0 < z - x := by linarith
  rw [div_le_div_iff₀ h1 h2] at h
  rw [div_le_div_iff₀ h1 h3]
  linarith

theorem quadF_slope_mono_right_end {a x y z : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (quadF a z - quadF a x) / (z - x) ≤ (quadF a z - quadF a y) / (z - y) := by
  have h := quadF_slope_mono_adjacent ha hax hxy hyz
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < z - y := sub_pos.mpr hyz
  have h3 : 0 < z - x := by linarith
  rw [div_le_div_iff₀ h1 h2] at h
  rw [div_le_div_iff₀ h3 h2]
  linarith

/-- Secant slope monotonicity from convexity: for `a ≤ E < D`, the secant slope is at most `F'(D)`. -/
theorem secant_le_deriv {a E D : ℝ} (ha : 0 ≤ a) (haE : a ≤ E) (hED : E < D) :
    (quadF a D - quadF a E) / (D - E) ≤ quadFDeriv a D := by
  have haD : a < D := haE.trans_lt hED
  obtain ⟨c, ⟨hEc, hcD⟩, hmv⟩ := exists_deriv_eq_slope (quadF a) hED
    (by unfold quadF; fun_prop : Continuous (quadF a)).continuousOn
    (fun s hs => (hasDerivAt_quadF ha (haE.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
  rw [← hmv, (hasDerivAt_quadF ha (haE.trans_lt hEc)).deriv]
  exact (quadFDeriv_strictMonoOn ha).monotoneOn (haE.trans_lt hEc) haD hcD.le

/-- `a ≤ tangIntercept a s < s` for `0 ≤ a < s`. -/
theorem tangIntercept_mem_Ico {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) :
    a ≤ tangIntercept a s ∧ tangIntercept a s < s := by
  unfold tangIntercept
  have h1 : 0 < s - a := sub_pos.mpr hs
  have h2 : 0 < s + 3 * a := by linarith
  have h3 : 0 < s + 2 * a := by linarith
  constructor
  · have : (s - a) * (s + 3 * a) / (2 * (s + 2 * a)) ≤ s - a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have : 0 < (s - a) * (s + 3 * a) / (2 * (s + 2 * a)) := by positivity
    linarith

theorem tangIntercept_mono {a D d : ℝ} (ha : 0 ≤ a) (hD : a < D) (hDd : D ≤ d) :
    tangIntercept a D ≤ tangIntercept a d := by
  unfold tangIntercept
  have hd : a < d := hD.trans_le hDd
  have h1 : 0 < 2 * (D + 2 * a) := by linarith
  have h2 : 0 < 2 * (d + 2 * a) := by linarith
  have hden_ne : 2 * (D + 2 * a) * (d + 2 * a) ≠ 0 :=
    mul_ne_zero h1.ne' (by linarith)
  have hsub :
      (d - (d - a) * (d + 3 * a) / (2 * (d + 2 * a))) -
      (D - (D - a) * (D + 3 * a) / (2 * (D + 2 * a))) =
      (d - D) * ((D - a) * (d - a) + 3 * a * (d - a) + 3 * a * (D - a) + 6 * a ^ 2) /
        (2 * (D + 2 * a) * (d + 2 * a)) := by
    apply mul_left_cancel₀ hden_ne
    have hD1 : D + 2 * a ≠ 0 := by linarith
    have hd1 : d + 2 * a ≠ 0 := by linarith
    have hD2 : a * 2 + D ≠ 0 := by linarith
    have hd2 : d + a * 2 ≠ 0 := by linarith
    field_simp [hD1, hd1, hD2, hd2]
    ring
  have hnn : 0 ≤ (d - D) * ((D - a) * (d - a) + 3 * a * (d - a) + 3 * a * (D - a) + 6 * a ^ 2) /
      (2 * (D + 2 * a) * (d + 2 * a)) := by
    apply div_nonneg
    · apply mul_nonneg (sub_nonneg.mpr hDd)
      have t1 : 0 ≤ (D - a) * (d - a) := mul_nonneg (sub_nonneg.mpr hD.le) (sub_nonneg.mpr hd.le)
      have t2 : 0 ≤ 3 * a * (d - a) := mul_nonneg (by linarith) (sub_nonneg.mpr hd.le)
      have t3 : 0 ≤ 3 * a * (D - a) := mul_nonneg (by linarith) (sub_nonneg.mpr hD.le)
      have t4 : 0 ≤ 6 * a ^ 2 := by positivity
      linarith
    · exact (mul_pos h1 (by linarith : 0 < d + 2 * a)).le
  linarith

/-- For `a ≤ E ≤ D` with `a < D`, the secant intercept lies in `[a, tangIntercept a D]`. -/
theorem secIntercept_mem_Icc {a E D : ℝ} (ha : 0 ≤ a) (haE : a ≤ E) (hED : E ≤ D) (haD : a < D) :
    a ≤ secIntercept a E D ∧ secIntercept a E D ≤ tangIntercept a D := by
  by_cases hlt : E < D
  · unfold secIntercept
    rw [if_pos hlt]
    have hFpos : 0 < quadF a D - quadF a E :=
      sub_pos.mpr (quadF_strictMonoOn ha haE haD.le hlt)
    constructor
    · rw [le_div_iff₀ hFpos]
      suffices quadF a E * (D - a) ≤ quadF a D * (E - a) by linarith
      have hsq : (quadF a E * (D - a)) ^ 2 ≤ (quadF a D * (E - a)) ^ 2 := by
        rw [mul_pow, mul_pow, quadF_sq ha haE, quadF_sq ha haD.le]
        have hdiff : (D - a) ^ 3 * (D + 3 * a) * (E - a) ^ 2 -
            (E - a) ^ 3 * (E + 3 * a) * (D - a) ^ 2 =
            (E - a) ^ 2 * (D - a) ^ 2 * (D - E) * (D + E + 2 * a) := by ring
        have hnn : 0 ≤ (E - a) ^ 2 * (D - a) ^ 2 * (D - E) * (D + E + 2 * a) := by
          have : 0 ≤ D + E + 2 * a := by linarith
          positivity
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (quadF_nonneg a D) (sub_nonneg.mpr haE))
    · rw [tangIntercept_eq_sub_div ha haD, div_le_iff₀ hFpos]
      have hslope := secant_le_deriv ha haE hlt
      have hfd := quadFDeriv_pos ha haD
      have hDE : 0 < D - E := sub_pos.mpr hlt
      rw [div_le_iff₀ hDE] at hslope
      have hkey : (quadF a D - quadF a E) * (D - quadF a D / quadFDeriv a D) =
          D * (quadF a D - quadF a E) - quadF a D * ((quadF a D - quadF a E) / quadFDeriv a D) := by
        ring
      have hdiv : (quadF a D - quadF a E) / quadFDeriv a D ≤ D - E :=
        (div_le_iff₀ hfd).mpr (by linarith)
      have hmul : quadF a D * ((quadF a D - quadF a E) / quadFDeriv a D) ≤ quadF a D * (D - E) :=
        mul_le_mul_of_nonneg_left hdiv (quadF_nonneg a D)
      linarith
  · have hEq : E = D := le_antisymm hED (not_lt.mp hlt)
    subst hEq
    unfold secIntercept
    rw [if_neg (lt_irrefl _)]
    exact ⟨(tangIntercept_mem_Ico ha haD).1, le_rfl⟩

/-- `secIntercept a a D = a` whenever `0 ≤ a < D` (one-vertex tail case). -/
theorem secIntercept_eq_left {a D : ℝ} (ha : 0 ≤ a) (haD : a < D) : secIntercept a a D = a := by
  unfold secIntercept
  rw [if_pos haD, quadF_self]
  have hpos : quadF a D ≠ 0 := (quadF_pos ha haD).ne'
  simp [hpos]

/-- Symmetry of `secIntercept` when `E ≠ D`. -/
theorem secIntercept_symm {a E D : ℝ} :
    (E * quadF a D - D * quadF a E) / (quadF a D - quadF a E) =
    (D * quadF a E - E * quadF a D) / (quadF a E - quadF a D) := by
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

/-- Monotonicity of `secIntercept` in `D` for fixed `E` (`a ≤ E ≤ D₁ ≤ D₂`, `a < D₁`). -/
theorem secIntercept_mono_right {a E D₁ D₂ : ℝ} (ha : 0 ≤ a) (haE : a ≤ E)
    (hED₁ : E ≤ D₁) (hD : D₁ ≤ D₂) (haD₁ : a < D₁) :
    secIntercept a E D₁ ≤ secIntercept a E D₂ := by
  by_cases hEq : D₁ = D₂
  · subst hEq; rfl
  have hlt : D₁ < D₂ := lt_of_le_of_ne hD hEq
  have haD₂ : a < D₂ := haD₁.trans hlt
  have hED₂ : E < D₂ := hED₁.trans_lt hlt
  by_cases hE1 : E < D₁
  · unfold secIntercept
    rw [if_pos hE1, if_pos hED₂]
    have hF1 : 0 < quadF a D₁ - quadF a E :=
      sub_pos.mpr (quadF_strictMonoOn ha haE haD₁.le hE1)
    have hF2 : 0 < quadF a D₂ - quadF a E :=
      sub_pos.mpr (quadF_strictMonoOn ha haE haD₂.le hED₂)
    rw [div_le_div_iff₀ hF1 hF2]
    suffices quadF a E * ((quadF a D₁ - quadF a E) * (D₂ - E)) ≤
        quadF a E * ((quadF a D₂ - quadF a E) * (D₁ - E)) by linarith
    apply mul_le_mul_of_nonneg_left _ (quadF_nonneg a E)
    -- By convexity, the secant slope from E is monotone nondecreasing in the right endpoint
    have hslope : (quadF a D₁ - quadF a E) / (D₁ - E) ≤ (quadF a D₂ - quadF a E) / (D₂ - E) :=
      quadF_slope_mono_left_end ha haE hE1 hlt
    exact (div_le_div_iff₀ (sub_pos.mpr hE1) (sub_pos.mpr hED₂)).mp hslope
  · have hEqE : E = D₁ := le_antisymm hED₁ (not_lt.mp hE1)
    subst hEqE
    unfold secIntercept
    rw [if_neg (lt_irrefl _), if_pos hlt]
    have hF2 : 0 < quadF a D₂ - quadF a E :=
      sub_pos.mpr (quadF_strictMonoOn ha haE haD₂.le hlt)
    rw [tangIntercept_eq_sub_div ha haD₁, le_div_iff₀ hF2]
    have hslope : quadFDeriv a E ≤ (quadF a D₂ - quadF a E) / (D₂ - E) := by
      obtain ⟨c, ⟨hEc, _⟩, hmv⟩ := exists_deriv_eq_slope (quadF a) hlt
        (by unfold quadF; fun_prop : Continuous (quadF a)).continuousOn
        (fun s hs => (hasDerivAt_quadF ha (haD₁.trans hs.1)).differentiableAt.differentiableWithinAt)
      rw [← hmv, (hasDerivAt_quadF ha (haD₁.trans hEc)).deriv]
      exact (quadFDeriv_strictMonoOn ha).monotoneOn haD₁ (haD₁.trans hEc) hEc.le
    have hfd := quadFDeriv_pos ha haD₁
    have hDE : 0 < D₂ - E := sub_pos.mpr hlt
    rw [le_div_iff₀ hDE] at hslope
    have hdiv : D₂ - E ≤ (quadF a D₂ - quadF a E) / quadFDeriv a E :=
      (le_div_iff₀ hfd).mpr (by linarith)
    have hmul : quadF a E * (D₂ - E) ≤ quadF a E * ((quadF a D₂ - quadF a E) / quadFDeriv a E) :=
      mul_le_mul_of_nonneg_left hdiv (quadF_nonneg a E)
    have hrearr : quadF a E * ((quadF a D₂ - quadF a E) / quadFDeriv a E) =
        (quadF a E / quadFDeriv a E) * (quadF a D₂ - quadF a E) := by ring
    linarith

/-- Monotonicity of `secIntercept` in `E` for fixed `D` (`a ≤ E₁ ≤ E₂ ≤ D`, `a < D`). -/
theorem secIntercept_mono_left {a E₁ E₂ D : ℝ} (ha : 0 ≤ a) (haE₁ : a ≤ E₁)
    (hE : E₁ ≤ E₂) (hE₂D : E₂ ≤ D) (haD : a < D) :
    secIntercept a E₁ D ≤ secIntercept a E₂ D := by
  by_cases hEq : E₁ = E₂
  · subst hEq; rfl
  have hlt : E₁ < E₂ := lt_of_le_of_ne hE hEq
  have haE₂ : a < E₂ := haE₁.trans_lt hlt
  have hE₁D : E₁ < D := hlt.trans_le hE₂D
  by_cases hE2 : E₂ < D
  · unfold secIntercept
    rw [if_pos hE₁D, if_pos hE2]
    have hF1 : 0 < quadF a D - quadF a E₁ :=
      sub_pos.mpr (quadF_strictMonoOn ha haE₁ haD.le hE₁D)
    have hF2 : 0 < quadF a D - quadF a E₂ :=
      sub_pos.mpr (quadF_strictMonoOn ha haE₂.le haD.le hE2)
    rw [div_le_div_iff₀ hF1 hF2]
    -- Equivalent to slope(E₁, D) ≤ slope(E₂, D) using convexity of quadF
    suffices quadF a D * ((quadF a D - quadF a E₁) * (D - E₂)) ≤
        quadF a D * ((quadF a D - quadF a E₂) * (D - E₁)) by linarith
    apply mul_le_mul_of_nonneg_left _ (quadF_nonneg a D)
    have hslope : (quadF a D - quadF a E₁) / (D - E₁) ≤ (quadF a D - quadF a E₂) / (D - E₂) :=
      quadF_slope_mono_right_end ha haE₁ hlt hE2
    exact (div_le_div_iff₀ (sub_pos.mpr hE₁D) (sub_pos.mpr hE2)).mp hslope
  · have hEqD : E₂ = D := le_antisymm hE₂D (not_lt.mp hE2)
    subst hEqD
    exact (secIntercept_mem_Icc ha haE₁ hE₁D.le haD).2.trans (by
      unfold secIntercept; simp)

/-- Combined monotonicity of `secIntercept` in both endpoints. -/
theorem secIntercept_mono {a E₁ E₂ D₁ D₂ : ℝ} (ha : 0 ≤ a)
    (haE₁ : a ≤ E₁) (hE₁D₁ : E₁ ≤ D₁) (haD₁ : a < D₁)
    (hE : E₁ ≤ E₂) (hD : D₁ ≤ D₂) (hE₂D₂ : E₂ ≤ D₂) :
    secIntercept a E₁ D₁ ≤ secIntercept a E₂ D₂ := by
  calc secIntercept a E₁ D₁
      ≤ secIntercept a E₁ D₂ := secIntercept_mono_right ha haE₁ hE₁D₁ hD haD₁
    _ ≤ secIntercept a E₂ D₂ := secIntercept_mono_left ha haE₁ hE hE₂D₂ (haD₁.trans_le hD)

/-- At fixed `f ≤ tangIntercept a D`, the function `s ↦ F(a, s) / (s - f)` is nondecreasing on `[D, ∞)`. -/
theorem quadF_div_sub_mono {a f D d : ℝ} (ha : 0 ≤ a) (haD : a < D)
    (hf_le : f ≤ tangIntercept a D) (hDd : D ≤ d) :
    quadF a D / (D - f) ≤ quadF a d / (d - f) := by
  have hmono : MonotoneOn (fun s => quadF a s / (s - f)) (Ici D) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici D)
    · intro s hs
      have hDs : D ≤ s := hs
      have hsf : 0 < s - f := by
        have := (tangIntercept_mem_Ico ha haD).2; linarith
      exact ((by unfold quadF; fun_prop : Continuous (quadF a)).continuousAt.div
        (continuousAt_id.sub continuousAt_const) hsf.ne').continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hDs : D < s := hs
      have haS : a < s := haD.trans hDs
      have hsf : 0 < s - f := by
        have := (tangIntercept_mem_Ico ha haD).2; linarith
      have hd : HasDerivAt (fun x => quadF a x / (x - f))
          ((quadFDeriv a s * (s - f) - quadF a s * 1) / (s - f) ^ 2) s :=
        (hasDerivAt_quadF ha haS).div ((hasDerivAt_id s).sub_const f) hsf.ne'
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hDs : D < s := hs
      have haS : a < s := haD.trans hDs
      have hsf : 0 < s - f := by
        have := (tangIntercept_mem_Ico ha haD).2; linarith
      have hd : HasDerivAt (fun x => quadF a x / (x - f))
          ((quadFDeriv a s * (s - f) - quadF a s * 1) / (s - f) ^ 2) s :=
        (hasDerivAt_quadF ha haS).div ((hasDerivAt_id s).sub_const f) hsf.ne'
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hfd := quadFDeriv_pos ha haS
      have ht : f ≤ tangIntercept a s := hf_le.trans (tangIntercept_mono ha haD hDs.le)
      rw [tangIntercept_eq_sub_div ha haS] at ht
      have hmul : quadFDeriv a s * (f - s) ≤ -quadF a s := by
        have : quadF a s / quadFDeriv a s ≤ s - f := by linarith
        have := (div_le_iff₀ hfd).mp this
        linarith
      linarith
  exact hmono (by simp : D ∈ Ici D) hDd hDd

/-- **Main Inequality (Equation (8) of `0thomas-2`)**: bounds on `(f, w, z)` for any actual
top levels `a ≤ E ≤ D ≤ d` with `a < d`. -/
theorem quadRule_bounds {a E D d : ℝ} (ha : 0 ≤ a) (haE : a ≤ E) (hED : E ≤ D) (hDd : D ≤ d)
    (had : a < d) :
    let f := secIntercept a E D
    let w := quadWeight a E D
    let z := (d - a) / (d - f)
    a ≤ f ∧ f < d ∧
    1 ≤ z ∧ z ≤ 2 * (d + 2 * a) / (d + 3 * a) ∧
    0 ≤ 12 * w ∧ 12 * w ≤ (d - a) * (d + 3 * a) * z ^ 2 := by
  intro f w z
  by_cases haD : a < D
  · have hmem := secIntercept_mem_Icc ha haE hED haD
    have ht_lt : tangIntercept a D < d := (tangIntercept_mem_Ico ha haD).2.trans_le hDd
    have hfd : f < d := hmem.2.trans_lt ht_lt
    have hdf : 0 < d - f := sub_pos.mpr hfd
    have hda : 0 < d - a := sub_pos.mpr had
    have hfa : a ≤ f := hmem.1
    have hz1 : 1 ≤ z := (one_le_div hdf).mpr (by linarith)
    have hftd : f ≤ tangIntercept a d := hmem.2.trans (tangIntercept_mono ha haD hDd)
    have hz2 : z ≤ 2 * (d + 2 * a) / (d + 3 * a) := by
      change (d - a) / (d - f) ≤ 2 * (d + 2 * a) / (d + 3 * a)
      unfold tangIntercept at hftd
      have hden : 0 < 2 * (d + 2 * a) := by linarith
      have hlow : (d - a) * (d + 3 * a) / (2 * (d + 2 * a)) ≤ d - f := by linarith
      have hpos3 : 0 < d + 3 * a := by linarith
      rw [div_le_div_iff₀ hdf hpos3]
      rw [div_le_iff₀ hden] at hlow
      nlinarith
    have hDf_pos : 0 < D - f := sub_pos.mpr (hmem.2.trans_lt (tangIntercept_mem_Ico ha haD).2)
    have hw_eq : 12 * w = (quadF a D / (D - f)) ^ 2 := by
      change 12 * (if a < D then quadF a D ^ 2 / (12 * (D - f) ^ 2) else 0) = _
      rw [if_pos haD, div_pow]
      field_simp [hDf_pos.ne']
    have hratio : quadF a D / (D - f) ≤ quadF a d / (d - f) :=
      quadF_div_sub_mono ha haD hmem.2 hDd
    have hw_ub : 12 * w ≤ (d - a) * (d + 3 * a) * z ^ 2 := by
      rw [hw_eq]
      have hsq : (quadF a D / (D - f)) ^ 2 ≤ (quadF a d / (d - f)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (quadF_nonneg a D) hDf_pos.le) hratio 2
      rw [div_pow (quadF a d), quadF_sq ha had.le] at hsq
      have hrhs : (d - a) ^ 3 * (d + 3 * a) / (d - f) ^ 2 = (d - a) * (d + 3 * a) * z ^ 2 := by
        change _ = (d - a) * (d + 3 * a) * ((d - a) / (d - f)) ^ 2
        rw [div_pow]; ring
      linarith
    exact ⟨hfa, hfd, hz1, hz2, by rw [hw_eq]; exact sq_nonneg _, hw_ub⟩
  · have hDEq : D = a := le_antisymm (not_lt.mp haD) (haE.trans hED)
    have hEEq : E = a := le_antisymm (hED.trans_eq hDEq) haE
    have hf_eq : f = tangIntercept a a := by
      change secIntercept a E D = _; rw [hEEq, hDEq]; unfold secIntercept; simp
    have hta : tangIntercept a a = a := by unfold tangIntercept; simp
    rw [hta] at hf_eq
    have hda : 0 < d - a := sub_pos.mpr had
    have hw0 : w = 0 := by change quadWeight a E D = 0; unfold quadWeight; simp [haD]
    have hz_eq : z = 1 := by change (d - a) / (d - f) = 1; rw [hf_eq, div_self hda.ne']
    have hpos3 : 0 < d + 3 * a := by linarith
    refine ⟨by linarith, by linarith, by linarith, ?_, by rw [hw0]; norm_num, ?_⟩
    · rw [hz_eq, one_le_div hpos3]; linarith
    · rw [hw0, hz_eq]; nlinarith

/-- One-vertex specialization: if `E ≤ a` (at most one vertex beyond `a`), `z = 1` and
`12 * w ≤ (d - a) * (d + 3 * a)`. -/
theorem quadRule_one_vertex {a D d : ℝ} (ha : 0 ≤ a) (haD : a ≤ D) (hDd : D ≤ d) (had : a < d) :
    let f := secIntercept a a D
    let w := quadWeight a a D
    f = a ∧ (d - a) / (d - f) = 1 ∧ 0 ≤ 12 * w ∧ 12 * w ≤ (d - a) * (d + 3 * a) := by
  intro f w
  have hf_eq : f = a := by
    by_cases hlt : a < D
    · exact secIntercept_eq_left ha hlt
    · have hEq : D = a := le_antisymm (not_lt.mp hlt) haD
      change secIntercept a a D = a; rw [hEq]; unfold secIntercept tangIntercept; simp
  have hb := quadRule_bounds ha le_rfl haD hDd had
  refine ⟨hf_eq, ?_, hb.2.2.2.2.1, ?_⟩
  · rw [hf_eq, div_self (sub_pos.mpr had).ne']
  · have h := hb.2.2.2.2.2
    change 12 * w ≤ (d - a) * (d + 3 * a) * ((d - a) / (d - f)) ^ 2 at h
    rw [hf_eq, div_self (sub_pos.mpr had).ne'] at h
    linarith

/-- **Second-Level Refinement** of `0thomas-2`: if `a < E₀ < d` bounds the second largest level
`E ≤ E₀` (and `D ≤ d`), then `z ≤ (d - a) / (d - E₀) * (1 - F(a, E₀) / F(a, d))`. -/
theorem quadRule_second_level_bound {a E D E₀ d : ℝ} (ha : 0 ≤ a)
    (haE : a ≤ E) (hED : E ≤ D) (hEE₀ : E ≤ E₀) (hDd : D ≤ d)
    (haE₀ : a < E₀) (hE₀d : E₀ < d) :
    let f := secIntercept a E D
    (d - a) / (d - f) ≤ (d - a) / (d - E₀) * (1 - quadF a E₀ / quadF a d) := by
  intro f
  have had : a < d := haE₀.trans hE₀d
  have hfm : f ≤ secIntercept a E₀ d := by
    by_cases haD : a < D
    · exact secIntercept_mono ha haE hED haD hEE₀ hDd hE₀d.le
    · have hDEq : D = a := le_antisymm (not_lt.mp haD) (haE.trans hED)
      have hEEq : E = a := le_antisymm (hED.trans_eq hDEq) haE
      have hf_eq : f = a := by
        change secIntercept a E D = a; rw [hEEq, hDEq]; unfold secIntercept tangIntercept; simp
      rw [hf_eq]
      exact (secIntercept_mem_Icc ha haE₀.le hE₀d.le had).1
  have hfd_pos : 0 < d - secIntercept a E₀ d :=
    sub_pos.mpr ((secIntercept_mem_Icc ha haE₀.le hE₀d.le had).2.trans_lt (tangIntercept_mem_Ico ha had).2)
  have h1 : (d - a) / (d - f) ≤ (d - a) / (d - secIntercept a E₀ d) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr had.le) hfd_pos (by linarith)
  have h2 : (d - a) / (d - secIntercept a E₀ d) =
      (d - a) / (d - E₀) * (1 - quadF a E₀ / quadF a d) := by
    unfold secIntercept
    rw [if_pos hE₀d]
    have hFdiff : quadF a d - quadF a E₀ ≠ 0 :=
      (sub_pos.mpr (quadF_strictMonoOn ha haE₀.le had.le hE₀d)).ne'
    have hFd : quadF a d ≠ 0 := (quadF_pos ha had).ne'
    have hdE₀ : d - E₀ ≠ 0 := (sub_pos.mpr hE₀d).ne'
    have hdenom : d - (E₀ * quadF a d - d * quadF a E₀) / (quadF a d - quadF a E₀) =
        (d - E₀) * quadF a d / (quadF a d - quadF a E₀) := by
      field_simp [hFdiff]; ring
    rw [hdenom]
    field_simp [hFdiff, hFd, hdE₀]
  linarith

/-- Exact one-point quadrature for any function of the distinct-level form
`g(t) = α (D - t)² + β (max 0 (E - t))²` on `[a, d]` (vanishing past `D`). -/
theorem quadRule_exact_distinct {a E D d α β : ℝ} (ha : 0 ≤ a)
    (haE : a ≤ E) (hED : E < D) (hDd : D ≤ d) :
    let g := fun t => if t ≤ D then α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2 else 0
    ∫ t in a..d, t * g t = quadWeight a E D * g (secIntercept a E D) := by
  intro g
  have had : a < d := (haE.trans_lt hED).trans_le hDd
  have haD : a < D := haE.trans_lt hED
  have hmem := secIntercept_mem_Icc ha haE hED.le haD
  have hf_le_D : secIntercept a E D ≤ D := hmem.2.trans (tangIntercept_mem_Ico ha haD).2.le
  -- Show f ≤ E directly from the secant formula
  have hf_le_E : secIntercept a E D ≤ E := by
    unfold secIntercept; rw [if_pos hED]
    have hFp : 0 < quadF a D - quadF a E := sub_pos.mpr (quadF_strictMonoOn ha haE haD.le hED)
    rw [div_le_iff₀ hFp]
    have : 0 ≤ (D - E) * quadF a E := mul_nonneg (sub_nonneg.mpr hED.le) (quadF_nonneg a E)
    linarith
  have hsplit : ∫ t in a..d, t * g t = ∫ t in a..D, t * (α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2) := by
    have h1 : IntervalIntegrable (fun t => t * g t) volume a D := by
      have hc : Continuous (fun t => t * (α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2)) := by fun_prop
      apply (hc.intervalIntegrable a D).congr
      intro t ht
      rw [uIoc_of_le haD.le] at ht
      simp [g, ht.2]
    have h2 : IntervalIntegrable (fun t => t * g t) volume D d := by
      apply (intervalIntegrable_const (c := (0 : ℝ))).congr
      intro t ht
      rw [uIoc_of_le hDd] at ht
      have : ¬(t ≤ D) := not_le.mpr ht.1
      simp [g, this]
    rw [← integral_add_adjacent_intervals h1 h2]
    have hz : ∫ t in D..d, t * g t = 0 := by
      have hcongr : ∫ t in D..d, t * g t = ∫ _ in D..d, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le hDd] at ht
        simp [g, not_le.mpr ht.1]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hz, add_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le haD.le] at ht
    simp [g, ht.2]
  rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => α * (t * (D - t) ^ 2)) := by fun_prop
  have hc2 : Continuous (fun t : ℝ => β * (t * (max 0 (E - t)) ^ 2)) := by fun_prop
  have heq_fun : (fun t => t * (α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2)) =
      (fun t => α * (t * (D - t) ^ 2) + β * (t * (max 0 (E - t)) ^ 2)) := by funext t; ring
  rw [heq_fun, integral_add (hc1.intervalIntegrable a D) (hc2.intervalIntegrable a D),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_t_mul_sq ha haD.le, integral_t_mul_posSq ha haE hED.le]
  -- Now verify the algebraic matching at f = secIntercept a E D
  set f := secIntercept a E D
  have hmax : max 0 (E - f) = E - f := max_eq_right (sub_nonneg.mpr hf_le_E)
  simp only [g, if_pos hf_le_D, hmax]
  unfold quadWeight
  rw [if_pos haD]
  have hFp : quadF a D - quadF a E ≠ 0 :=
    (sub_pos.mpr (quadF_strictMonoOn ha haE haD.le hED)).ne'
  have hDf : D - f ≠ 0 := (sub_pos.mpr (hmem.2.trans_lt (tangIntercept_mem_Ico ha haD).2)).ne'
  have hmatch : quadF a D * (E - f) = quadF a E * (D - f) := by
    change quadF a D * (E - secIntercept a E D) = quadF a E * (D - secIntercept a E D)
    unfold secIntercept; rw [if_pos hED]
    field_simp [hFp]; ring
  have hsq_match : quadF a D ^ 2 * (E - f) ^ 2 = quadF a E ^ 2 * (D - f) ^ 2 := by
    have := congrArg (· ^ 2) hmatch
    simpa [mul_pow] using this
  have hDf_eq : D - secIntercept a E D = D - f := rfl
  rw [hDf_eq]
  field_simp [hDf]
  linear_combination -β * hsq_match

/-- Exact one-point quadrature for the equal-level (edge-top) case
`g(t) = α (D - t) + β (D - t)²` on `[a, d]` (vanishing past `D`). -/
theorem quadRule_exact_equal {a D d α β : ℝ} (ha : 0 ≤ a) (haD : a < D) (hDd : D ≤ d) :
    let g := fun t => if t ≤ D then α * (D - t) + β * (D - t) ^ 2 else 0
    ∫ t in a..d, t * g t = quadWeight a D D * g (secIntercept a D D) := by
  intro g
  have hf_eq : secIntercept a D D = tangIntercept a D := by
    unfold secIntercept; simp
  have hf_le_D : secIntercept a D D ≤ D := by
    rw [hf_eq]; exact (tangIntercept_mem_Ico ha haD).2.le
  have hsplit : ∫ t in a..d, t * g t = ∫ t in a..D, t * (α * (D - t) + β * (D - t) ^ 2) := by
    have h1 : IntervalIntegrable (fun t => t * g t) volume a D := by
      have hc : Continuous (fun t => t * (α * (D - t) + β * (D - t) ^ 2)) := by fun_prop
      apply (hc.intervalIntegrable a D).congr
      intro t ht
      rw [uIoc_of_le haD.le] at ht
      simp [g, ht.2]
    have h2 : IntervalIntegrable (fun t => t * g t) volume D d := by
      apply (intervalIntegrable_const (c := (0 : ℝ))).congr
      intro t ht
      rw [uIoc_of_le hDd] at ht
      simp [g, not_le.mpr ht.1]
    rw [← integral_add_adjacent_intervals h1 h2]
    have hz : ∫ t in D..d, t * g t = 0 := by
      have hcongr : ∫ t in D..d, t * g t = ∫ _ in D..d, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le hDd] at ht
        simp [g, not_le.mpr ht.1]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hz, add_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le haD.le] at ht
    simp [g, ht.2]
  rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => α * (t * (D - t))) := by fun_prop
  have hc2 : Continuous (fun t : ℝ => β * (t * (D - t) ^ 2)) := by fun_prop
  have heq_fun : (fun t => t * (α * (D - t) + β * (D - t) ^ 2)) =
      (fun t => α * (t * (D - t)) + β * (t * (D - t) ^ 2)) := by funext t; ring
  rw [heq_fun, integral_add (hc1.intervalIntegrable a D) (hc2.intervalIntegrable a D),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_t_mul_lin a D, integral_t_mul_sq ha haD.le]
  have hf_le_D' : tangIntercept a D ≤ D := (tangIntercept_mem_Ico ha haD).2.le
  simp only [g, hf_eq, if_pos hf_le_D']
  unfold quadWeight
  rw [if_pos haD, hf_eq, quadF_sq ha haD.le]
  unfold tangIntercept
  have hden : D + 2 * a ≠ 0 := by linarith
  have hda : D - a ≠ 0 := (sub_pos.mpr haD).ne'
  have h3a : D + 3 * a ≠ 0 := by linarith
  have hden' : D + a * 2 ≠ 0 := by linarith
  have h3a' : D + a * 3 ≠ 0 := by linarith
  field_simp [hden, hda, h3a, hden', h3a']
  ring

/-! ### Exact 2D Area of the Barycentric Slice of a 3-Simplex

For a 3-simplex with sorted vertex heights `t₀ ≤ t₁ ≤ t₂ ≤ t₃` and `t₀ < t₃`,
eliminating `λ₃ = ((t - t₀) - λ₁(t₁ - t₀) - λ₂(t₂ - t₀)) / (t₃ - t₀)` expresses
the cross-section at height `t` as the affine image (with Jacobian `|det₃| / (t₃ - t₀)`)
of the planar region `stdSlice t₀ t₁ t₂ t₃ t ⊆ ℝ × ℝ`.
We compute its exact `MeasureTheory.volume.real` directly via Fubini's theorem!
-/

/-- Planar barycentric slice of the standard 3-simplex at level `t`. -/
def stdSlice (t₀ t₁ t₂ t₃ t : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        p.1 * (t₁ - t₀) + p.2 * (t₂ - t₀) ≤ t - t₀ ∧
        p.1 * (t₃ - t₁) + p.2 * (t₃ - t₂) ≤ t₃ - t }

private lemma volume_real_right_triangle {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    volume.real { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ b * (1 - p.1 / u) } =
      u * b / 2 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hsub : { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ b * (1 - p.1 / 0) } ⊆
        ({0} : Set ℝ) ×ˢ Set.univ := fun p hp => ⟨le_antisymm hp.2.1 hp.1, trivial⟩
    have hnull : volume ({0} ×ˢ (Set.univ : Set ℝ) : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    have h0 : volume { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ b * (1 - p.1 / 0) } = 0 :=
      measure_mono_null hsub hnull
    have h0' : volume { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ b } = 0 := by
      simpa using h0
    simp [Measure.real, h0']
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  let S : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ b * (1 - p.1 / u) }
  have hmeas : MeasurableSet S := by
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_fst measurable_const) ?_
    exact MeasurableSet.inter (measurableSet_le measurable_const measurable_snd)
      (measurableSet_le measurable_snd (measurable_const.mul (measurable_const.sub (measurable_fst.div_const u))))
  have hint : ∫⁻ p : ℝ × ℝ, S.indicator (fun _ => (1 : ENNReal)) p = ENNReal.ofReal (u * b / 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_const.indicator hmeas).aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, y) =
        if 0 ≤ x ∧ x ≤ u then ENNReal.ofReal (b * (1 - x / u)) else 0 := by
      intro x
      by_cases hx : 0 ≤ x ∧ x ≤ u
      · rw [if_pos hx]
        have heq : (fun y => S.indicator (fun _ => (1 : ENNReal)) (x, y)) =
            (Icc (0 : ℝ) (b * (1 - x / u))).indicator (fun _ => 1) := by
          funext y
          by_cases hy : 0 ≤ y ∧ y ≤ b * (1 - x / u)
          · simp [S, Set.indicator_of_mem, hx.1, hx.2, hy.1, hy.2]
          · simp [S, Set.indicator_of_notMem, hx.1, hx.2, hy]
        rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc, sub_zero]
      · rw [if_neg hx]
        have : (fun y => S.indicator (fun _ => (1 : ENNReal)) (x, y)) = 0 := by
          funext y
          have hnm : (x, y) ∉ S := fun hm => hx ⟨hm.1, hm.2.1⟩
          simp [Set.indicator_of_notMem hnm]
        rw [this]; change ∫⁻ _, (0 : ENNReal) = 0; simp
    simp_rw [hinner]
    have hcond : (fun x : ℝ => if 0 ≤ x ∧ x ≤ u then ENNReal.ofReal (b * (1 - x / u)) else 0) =
        (Icc 0 u).indicator (fun x => ENNReal.ofReal (b * (1 - x / u))) := by
      funext x
      by_cases hx : x ∈ Icc 0 u
      · rw [if_pos (show 0 ≤ x ∧ x ≤ u from hx), Set.indicator_of_mem hx]
      · rw [if_neg (show ¬(0 ≤ x ∧ x ≤ u) from hx), Set.indicator_of_notMem hx]
    rw [hcond, lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun x => b * (1 - x / u))).continuousOn.integrableOn_compact isCompact_Icc)]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
      let P : ℝ → ℝ := fun x => b * (x - x ^ 2 / (2 * u))
      have hder : ∀ x ∈ uIcc 0 u, HasDerivAt P (b * (1 - x / u)) x := by
        intro x _
        have hxid : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
        have hx2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
          rw [show (fun z : ℝ => z ^ 2) = fun z => z * z by funext z; ring]
          exact (hxid.mul hxid).congr_deriv (by ring)
        have hdiv : HasDerivAt (fun z : ℝ => z ^ 2 / (2 * u)) (x / u) x := by
          rw [show (fun z : ℝ => z ^ 2 / (2 * u)) = fun z => z ^ 2 * (2 * u)⁻¹ by funext z; ring]
          exact (hx2.mul_const (2 * u)⁻¹).congr_deriv (by field_simp [hu0])
        exact ((hxid.sub hdiv).const_mul b).congr_deriv (by ring)
      rw [integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous (fun x => b * (1 - x / u))).intervalIntegrable 0 u)]
      congr 1; dsimp [P]; field_simp [hu0]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      apply mul_nonneg hb
      rw [sub_nonneg, div_le_one hup]
      exact hx.2
  have hvol : volume S = ENNReal.ofReal (u * b / 2) := by
    rw [← setLIntegral_one S, ← lintegral_indicator hmeas]
    exact hint
  change (volume S).toReal = u * b / 2
  rw [hvol, ENNReal.toReal_ofReal (by positivity : 0 ≤ u * b / 2)]

private lemma volume_real_under_linear {u c d : ℝ} (hu : 0 ≤ u)
    (hnn : ∀ x ∈ Icc 0 u, 0 ≤ c + d * x) :
    volume.real { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ c + d * p.1 } =
      u * (c + d * u / 2) := by
  let S : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ c + d * p.1 }
  have hmeas : MeasurableSet S := by
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_fst measurable_const) ?_
    exact MeasurableSet.inter (measurableSet_le measurable_const measurable_snd)
      (measurableSet_le measurable_snd (measurable_const.add (measurable_const.mul measurable_fst)))
  have hint : ∫⁻ p : ℝ × ℝ, S.indicator (fun _ => (1 : ENNReal)) p =
      ENNReal.ofReal (u * (c + d * u / 2)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_const.indicator hmeas).aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, S.indicator (fun _ => (1 : ENNReal)) (x, y) =
        if 0 ≤ x ∧ x ≤ u then ENNReal.ofReal (c + d * x) else 0 := by
      intro x
      by_cases hx : 0 ≤ x ∧ x ≤ u
      · rw [if_pos hx]
        have heq : (fun y => S.indicator (fun _ => (1 : ENNReal)) (x, y)) =
            (Icc (0 : ℝ) (c + d * x)).indicator (fun _ => 1) := by
          funext y
          by_cases hy : 0 ≤ y ∧ y ≤ c + d * x
          · simp [S, Set.indicator_of_mem, hx.1, hx.2, hy.1, hy.2]
          · simp [S, Set.indicator_of_notMem, hx.1, hx.2, hy]
        rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc, sub_zero]
      · rw [if_neg hx]
        have : (fun y => S.indicator (fun _ => (1 : ENNReal)) (x, y)) = 0 := by
          funext y; have : (x, y) ∉ S := fun hm => hx ⟨hm.1, hm.2.1⟩
          simp [Set.indicator_of_notMem this]
        rw [this]; change ∫⁻ _, (0 : ENNReal) = 0; simp
    simp_rw [hinner]
    have hcond : (fun x : ℝ => if 0 ≤ x ∧ x ≤ u then ENNReal.ofReal (c + d * x) else 0) =
        (Icc 0 u).indicator (fun x => ENNReal.ofReal (c + d * x)) := by
      funext x
      by_cases hx : x ∈ Icc 0 u
      · rw [if_pos (show 0 ≤ x ∧ x ≤ u from hx), Set.indicator_of_mem hx]
      · rw [if_neg (show ¬(0 ≤ x ∧ x ≤ u) from hx), Set.indicator_of_notMem hx]
    rw [hcond, lintegral_indicator measurableSet_Icc]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun x => c + d * x)).continuousOn.integrableOn_compact isCompact_Icc)]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
      let P : ℝ → ℝ := fun x => c * x + d * x ^ 2 / 2
      have hder : ∀ x ∈ uIcc 0 u, HasDerivAt P (c + d * x) x := by
        intro x _
        have hxid : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
        have hx2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
          rw [show (fun z : ℝ => z ^ 2) = fun z => z * z by funext z; ring]
          exact (hxid.mul hxid).congr_deriv (by ring)
        have h1 : HasDerivAt (fun z : ℝ => c * z) c x :=
          (hxid.const_mul c).congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℝ => d * z ^ 2 / 2) (d * x) x := by
          rw [show (fun z : ℝ => d * z ^ 2 / 2) = fun z => d * z ^ 2 * (2 : ℝ)⁻¹ by funext z; ring]
          exact ((hx2.const_mul d).mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
        exact h1.add h2
      rw [integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous (fun x => c + d * x)).intervalIntegrable 0 u)]
      congr 1; dsimp [P]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hnn x hx
  have hvol : volume S = ENNReal.ofReal (u * (c + d * u / 2)) := by
    rw [← setLIntegral_one S, ← lintegral_indicator hmeas]
    exact hint
  have hrhs_nn : 0 ≤ u * (c + d * u / 2) := by
    have h0 := hnn 0 ⟨le_rfl, hu⟩
    have h1 := hnn u ⟨hu, le_rfl⟩
    nlinarith
  change (volume S).toReal = u * (c + d * u / 2)
  rw [hvol, ENNReal.toReal_ofReal hrhs_nn]

/-- Exact slice area of the standard 3-simplex in the **upper** interval `t ∈ [t₂, t₃]`
(with `t₀ ≤ t₁ ≤ t₂ < t₃`). -/
theorem stdSlice_area_upper {t₀ t₁ t₂ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ < t₃)
    (htl : t₂ ≤ t) (htr : t ≤ t₃) :
    volume.real (stdSlice t₀ t₁ t₂ t₃ t) =
      (t₃ - t) ^ 2 / (2 * (t₃ - t₁) * (t₃ - t₂)) := by
  have hd1 : 0 < t₃ - t₁ := by linarith
  have hd2 : 0 < t₃ - t₂ := by linarith
  have hseq : stdSlice t₀ t₁ t₂ t₃ t =
      { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (t₃ - t) / (t₃ - t₁) ∧
        0 ≤ p.2 ∧ p.2 ≤ ((t₃ - t) / (t₃ - t₂)) * (1 - p.1 / ((t₃ - t) / (t₃ - t₁))) } := by
    ext ⟨x, y⟩
    simp only [stdSlice, mem_setOf_eq]
    constructor
    · rintro ⟨hx, hy, _, hup⟩
      have hx_ub : x ≤ (t₃ - t) / (t₃ - t₁) := by
        rw [le_div_iff₀ hd1]; nlinarith
      refine ⟨hx, hx_ub, hy, ?_⟩
      by_cases hteq : t = t₃
      · subst hteq
        have hx0 : x = 0 := by nlinarith
        have hy0 : y = 0 := by nlinarith
        simp [hx0, hy0]
      · have htp : t₃ - t ≠ 0 := (sub_pos.mpr (lt_of_le_of_ne htr hteq)).ne'
        have hrhs : (t₃ - t) / (t₃ - t₂) * (1 - x / ((t₃ - t) / (t₃ - t₁))) =
            (t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂) := by
          field_simp [hd1.ne', hd2.ne', htp]
        rw [hrhs, le_div_iff₀ hd2]; linarith
    · rintro ⟨hx, hx_ub, hy, hy_ub⟩
      have hup : x * (t₃ - t₁) + y * (t₃ - t₂) ≤ t₃ - t := by
        by_cases hteq : t = t₃
        · subst hteq
          have hx0 : x = 0 := by simp at hx_ub; linarith
          have hy0 : y = 0 := by simp at hy_ub; linarith
          simp [hx0, hy0]
        · have htp : t₃ - t ≠ 0 := (sub_pos.mpr (lt_of_le_of_ne htr hteq)).ne'
          have hrhs : (t₃ - t) / (t₃ - t₂) * (1 - x / ((t₃ - t) / (t₃ - t₁))) =
              (t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂) := by
            field_simp [hd1.ne', hd2.ne', htp]
          rw [hrhs, le_div_iff₀ hd2] at hy_ub; linarith
      have hlo : x * (t₁ - t₀) + y * (t₂ - t₀) ≤ t - t₀ := by
        have h1 : x * (t₁ - t₀) * (t₃ - t₂) ≤ x * (t₃ - t₁) * (t₂ - t₀) := by
          have : (t₁ - t₀) * (t₃ - t₂) ≤ (t₃ - t₁) * (t₂ - t₀) := by nlinarith
          nlinarith
        have h2 : (x * (t₁ - t₀) + y * (t₂ - t₀)) * (t₃ - t₂) ≤
            (x * (t₃ - t₁) + y * (t₃ - t₂)) * (t₂ - t₀) := by linarith
        have h3 : (t₃ - t) * (t₂ - t₀) ≤ (t - t₀) * (t₃ - t₂) := by nlinarith
        have h4 : (x * (t₃ - t₁) + y * (t₃ - t₂)) * (t₂ - t₀) ≤ (t₃ - t) * (t₂ - t₀) :=
          mul_le_mul_of_nonneg_right hup (by linarith)
        nlinarith
      exact ⟨hx, hy, hlo, hup⟩
  rw [hseq, volume_real_right_triangle (div_nonneg (sub_nonneg.mpr htr) hd1.le)
    (div_nonneg (sub_nonneg.mpr htr) hd2.le)]
  field_simp [hd1.ne', hd2.ne']

/-- Exact slice area of the standard 3-simplex in the **middle** interval `t ∈ [t₁, t₂]`
(with `t₀ ≤ t₁ < t₂ < t₃`). -/
theorem stdSlice_area_middle {t₀ t₁ t₂ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (htl : t₁ ≤ t) (htr : t ≤ t₂) :
    volume.real (stdSlice t₀ t₁ t₂ t₃ t) =
      (t₃ - t) ^ 2 / (2 * (t₃ - t₁) * (t₃ - t₂)) -
      (t₂ - t) ^ 2 * (t₃ - t₀) / (2 * (t₂ - t₀) * (t₂ - t₁) * (t₃ - t₂)) := by
  have hd0 : 0 < t₂ - t₀ := by linarith
  have hd12 : 0 < t₂ - t₁ := by linarith
  have hd31 : 0 < t₃ - t₁ := by linarith
  have hd32 : 0 < t₃ - t₂ := by linarith
  have hd30 : 0 < t₃ - t₀ := by linarith
  let T : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (t₃ - t₁) + p.2 * (t₃ - t₂) ≤ t₃ - t }
  let E : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      p.1 * (t₃ - t₁) + p.2 * (t₃ - t₂) ≤ t₃ - t ∧
      t - t₀ < p.1 * (t₁ - t₀) + p.2 * (t₂ - t₀) }
  have hT_eq : T = { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (t₃ - t) / (t₃ - t₁) ∧
      0 ≤ p.2 ∧ p.2 ≤ ((t₃ - t) / (t₃ - t₂)) * (1 - p.1 / ((t₃ - t) / (t₃ - t₁))) } := by
    ext ⟨x, y⟩; simp only [T, mem_setOf_eq]
    have htp : t₃ - t ≠ 0 := (by linarith : 0 < t₃ - t).ne'
    constructor
    · rintro ⟨hx, hy, hup⟩
      refine ⟨hx, (le_div_iff₀ hd31).mpr (by nlinarith), hy, ?_⟩
      have hrhs : (t₃ - t) / (t₃ - t₂) * (1 - x / ((t₃ - t) / (t₃ - t₁))) =
          (t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂) := by field_simp [hd31.ne', hd32.ne', htp]
      rw [hrhs, le_div_iff₀ hd32]; linarith
    · rintro ⟨hx, _, hy, hy_ub⟩
      have hrhs : (t₃ - t) / (t₃ - t₂) * (1 - x / ((t₃ - t) / (t₃ - t₁))) =
          (t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂) := by field_simp [hd31.ne', hd32.ne', htp]
      rw [hrhs, le_div_iff₀ hd32] at hy_ub
      exact ⟨hx, hy, by linarith⟩
  have hT_area : volume.real T = (t₃ - t) ^ 2 / (2 * (t₃ - t₁) * (t₃ - t₂)) := by
    rw [hT_eq, volume_real_right_triangle (div_nonneg (by linarith) hd31.le)
      (div_nonneg (by linarith) hd32.le)]
    field_simp [hd31.ne', hd32.ne']
  have hE_area : volume.real E =
      (t₂ - t) ^ 2 * (t₃ - t₀) / (2 * (t₂ - t₀) * (t₂ - t₁) * (t₃ - t₂)) := by
    have hmeasE : MeasurableSet E := by
      refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
      refine MeasurableSet.inter (measurableSet_le measurable_const measurable_snd) ?_
      exact MeasurableSet.inter
        (measurableSet_le ((measurable_fst.mul measurable_const).add (measurable_snd.mul measurable_const)) measurable_const)
        (measurableSet_lt measurable_const ((measurable_fst.mul measurable_const).add (measurable_snd.mul measurable_const)))
    let u := (t₂ - t) / (t₂ - t₁)
    let b := (t₂ - t) * (t₃ - t₀) / ((t₂ - t₀) * (t₃ - t₂))
    have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr htr) hd12.le
    have hb_nn : 0 ≤ b := by positivity
    have hlint : ∫⁻ p : ℝ × ℝ, E.indicator (fun _ => (1 : ENNReal)) p = ENNReal.ofReal (u * b / 2) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_const.indicator hmeasE).aemeasurable]
      have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, E.indicator (fun _ => (1 : ENNReal)) (x, y) =
          if 0 ≤ x ∧ x < u then ENNReal.ofReal (b * (1 - x / u)) else 0 := by
        intro x
        by_cases hx : 0 ≤ x ∧ x < u
        · rw [if_pos hx]
          have hlo_val : 0 ≤ (t - t₀ - x * (t₁ - t₀)) / (t₂ - t₀) := by
            apply div_nonneg _ hd0.le
            have hxle : x * (t₂ - t₁) ≤ t₂ - t := (le_div_iff₀ hd12).mp hx.2.le
            nlinarith
          have heq_Ioc : (fun y => E.indicator (fun _ => (1 : ENNReal)) (x, y)) =
              (Ioc ((t - t₀ - x * (t₁ - t₀)) / (t₂ - t₀))
                   ((t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂))).indicator (fun _ => 1) := by
            funext y
            by_cases hy : (x, y) ∈ E
            · have hy1 : (t - t₀ - x * (t₁ - t₀)) / (t₂ - t₀) < y :=
                (div_lt_iff₀ hd0).mpr (by linarith [hy.2.2.2])
              have hy2 : y ≤ (t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂) :=
                (le_div_iff₀ hd32).mpr (by linarith [hy.2.2.1])
              rw [Set.indicator_of_mem hy,
                Set.indicator_of_mem (show y ∈ Ioc ((t - t₀ - x * (t₁ - t₀)) / (t₂ - t₀))
                  ((t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂)) from ⟨hy1, hy2⟩)]
            · rw [Set.indicator_of_notMem hy]
              by_cases hy' : y ∈ Ioc ((t - t₀ - x * (t₁ - t₀)) / (t₂ - t₀))
                                     ((t₃ - t - x * (t₃ - t₁)) / (t₃ - t₂))
              · exfalso; apply hy
                have hgt : t - t₀ < x * (t₁ - t₀) + y * (t₂ - t₀) := by
                  have := (div_lt_iff₀ hd0).mp hy'.1; linarith
                have hle : x * (t₃ - t₁) + y * (t₃ - t₂) ≤ t₃ - t := by
                  have := (le_div_iff₀ hd32).mp hy'.2; linarith
                exact ⟨hx.1, hlo_val.trans hy'.1.le, hle, hgt⟩
              · rw [Set.indicator_of_notMem hy']
          rw [heq_Ioc, lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc]
          congr 1
          have htp : t₂ - t ≠ 0 := by intro hz; simp [u, hz] at hx; linarith
          dsimp [u, b]
          field_simp [hd0.ne', hd12.ne', hd32.ne', htp]; ring
        · rw [if_neg hx]
          have : (fun y => E.indicator (fun _ => (1 : ENNReal)) (x, y)) = 0 := by
            funext y
            have hnm : (x, y) ∉ E := by
              intro ⟨hx0, hy0, hup, hlo⟩
              apply hx; refine ⟨hx0, ?_⟩
              rw [lt_div_iff₀ hd12]
              have h1 : (t - t₀ - x * (t₁ - t₀)) * (t₃ - t₂) < y * (t₂ - t₀) * (t₃ - t₂) := by
                nlinarith
              have h2 : y * (t₃ - t₂) * (t₂ - t₀) ≤ (t₃ - t - x * (t₃ - t₁)) * (t₂ - t₀) := by
                nlinarith
              have h3 : (t - t₀ - x * (t₁ - t₀)) * (t₃ - t₂) < (t₃ - t - x * (t₃ - t₁)) * (t₂ - t₀) := by
                linarith
              nlinarith
            simp [Set.indicator_of_notMem hnm]
          rw [this]; change ∫⁻ _, (0 : ENNReal) = 0; simp
      simp_rw [hinner]
      have hcond : (fun x : ℝ => if 0 ≤ x ∧ x < u then ENNReal.ofReal (b * (1 - x / u)) else 0) =
          (Ico 0 u).indicator (fun x => ENNReal.ofReal (b * (1 - x / u))) := by
        funext x
        by_cases hx : x ∈ Ico 0 u
        · rw [if_pos (show 0 ≤ x ∧ x < u from hx), Set.indicator_of_mem hx]
        · rw [if_neg (show ¬(0 ≤ x ∧ x < u) from hx), Set.indicator_of_notMem hx]
      rw [hcond, lintegral_indicator measurableSet_Ico]
      have hIcc : ∫⁻ x in Ico 0 u, ENNReal.ofReal (b * (1 - x / u)) =
          ∫⁻ x in Icc 0 u, ENNReal.ofReal (b * (1 - x / u)) := by
        rw [MeasureTheory.restrict_Ico_eq_restrict_Icc]
      rw [hIcc]
      by_cases hu0 : u = 0
      · simp [hu0]
      have hup : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous (fun x => b * (1 - x / u))).continuousOn.integrableOn_compact isCompact_Icc)]
      · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu_nn]
        let P : ℝ → ℝ := fun x => b * (x - x ^ 2 / (2 * u))
        have hder : ∀ x ∈ uIcc 0 u, HasDerivAt P (b * (1 - x / u)) x := by
          intro x _
          have hxid : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
          have hx2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
            rw [show (fun z : ℝ => z ^ 2) = fun z => z * z by funext z; ring]
            exact (hxid.mul hxid).congr_deriv (by ring)
          have hdiv : HasDerivAt (fun z : ℝ => z ^ 2 / (2 * u)) (x / u) x := by
            rw [show (fun z : ℝ => z ^ 2 / (2 * u)) = fun z => z ^ 2 * (2 * u)⁻¹ by funext z; ring]
            exact (hx2.mul_const (2 * u)⁻¹).congr_deriv (by field_simp [hu0])
          exact ((hxid.sub hdiv).const_mul b).congr_deriv (by ring)
        rw [integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous (fun x => b * (1 - x / u))).intervalIntegrable 0 u)]
        congr 1; dsimp [P]; field_simp [hu0]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        apply mul_nonneg hb_nn
        rw [sub_nonneg, div_le_one hup]; exact hx.2
    have hvolE : volume E = ENNReal.ofReal (u * b / 2) := by
      rw [← setLIntegral_one E, ← lintegral_indicator hmeasE]
      exact hlint
    change (volume E).toReal = _
    rw [hvolE, ENNReal.toReal_ofReal (by positivity : 0 ≤ u * b / 2)]
    dsimp [u, b]
    field_simp [hd0.ne', hd12.ne', hd32.ne']
  have hsub : E ⊆ T := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hdiff : T \ E = stdSlice t₀ t₁ t₂ t₃ t := by
    ext p; simp only [mem_sdiff, T, E, stdSlice, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hn⟩
      refine ⟨h1, h2, ?_, h3⟩
      by_contra hgt; exact hn ⟨h1, h2, h3, lt_of_not_ge hgt⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h4⟩, fun ⟨_, _, _, hgt⟩ => (not_lt.mpr h3) hgt⟩
  have hmeasE : MeasurableSet E := by
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_snd) ?_
    exact MeasurableSet.inter
      (measurableSet_le ((measurable_fst.mul measurable_const).add (measurable_snd.mul measurable_const)) measurable_const)
      (measurableSet_lt measurable_const ((measurable_fst.mul measurable_const).add (measurable_snd.mul measurable_const)))
  have hT_fin : volume T ≠ ⊤ := by
    rw [hT_eq]
    have hsubT : { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ (t₃ - t) / (t₃ - t₁) ∧
        0 ≤ p.2 ∧ p.2 ≤ ((t₃ - t) / (t₃ - t₂)) * (1 - p.1 / ((t₃ - t) / (t₃ - t₁))) } ⊆
        Icc 0 ((t₃ - t) / (t₃ - t₁)) ×ˢ Icc 0 ((t₃ - t) / (t₃ - t₂)) := by
      intro p hp
      refine ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.trans ?_⟩⟩
      have : 0 ≤ p.1 / ((t₃ - t) / (t₃ - t₁)) := div_nonneg hp.1 (div_nonneg (by linarith) hd31.le)
      nlinarith [div_nonneg (by linarith : 0 ≤ t₃ - t) hd32.le]
    exact ne_top_of_le_ne_top (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_mono hsubT)
  rw [← hdiff]
  have hsdiff := MeasureTheory.measureReal_sdiff (μ := volume) hsub hmeasE hT_fin
  rw [show volume.real (T \ E) = Measure.real volume (T \ E) from rfl, hsdiff]
  exact congrArg₂ (· - ·) hT_area hE_area

/-- Exact slice area of the standard 3-simplex in the **equal-top** case `t₀ ≤ t₁ ≤ t₂ = t₃`
for `t ∈ [t₁, t₃]`: a pure linear combination of `(t₃ - t)` and `(t₃ - t)²`. -/
theorem stdSlice_area_equal_top {t₀ t₁ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (h13 : t₁ < t₃)
    (htl : t₁ ≤ t) (htr : t ≤ t₃) :
    volume.real (stdSlice t₀ t₁ t₃ t₃ t) =
      (t₃ - t) / (t₃ - t₁) -
      (2 * t₃ - t₀ - t₁) / (2 * (t₃ - t₀) * (t₃ - t₁) ^ 2) * (t₃ - t) ^ 2 := by
  have hd31 : 0 < t₃ - t₁ := by linarith
  have hd30 : 0 < t₃ - t₀ := by linarith
  let u := (t₃ - t) / (t₃ - t₁)
  let c := (t - t₀) / (t₃ - t₀)
  let d := -(t₁ - t₀) / (t₃ - t₀)
  have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr htr) hd31.le
  have hseq : stdSlice t₀ t₁ t₃ t₃ t =
      { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ c + d * p.1 } := by
    ext ⟨x, y⟩; simp only [stdSlice, mem_setOf_eq, sub_self, mul_zero, add_zero]
    constructor
    · rintro ⟨hx, hy, hlo, hup⟩
      refine ⟨hx, (le_div_iff₀ hd31).mpr hup, hy, ?_⟩
      dsimp [c, d]
      rw [show (t - t₀) / (t₃ - t₀) + -(t₁ - t₀) / (t₃ - t₀) * x =
          (t - t₀ - x * (t₁ - t₀)) / (t₃ - t₀) by ring, le_div_iff₀ hd30]
      linarith
    · rintro ⟨hx, hx_ub, hy, hy_ub⟩
      refine ⟨hx, hy, ?_, (le_div_iff₀ hd31).mp hx_ub⟩
      dsimp [c, d] at hy_ub
      rw [show (t - t₀) / (t₃ - t₀) + -(t₁ - t₀) / (t₃ - t₀) * x =
          (t - t₀ - x * (t₁ - t₀)) / (t₃ - t₀) by ring, le_div_iff₀ hd30] at hy_ub
      linarith
  have hnn : ∀ x ∈ Icc 0 u, 0 ≤ c + d * x := by
    intro x hx
    dsimp [c, d]
    rw [show (t - t₀) / (t₃ - t₀) + -(t₁ - t₀) / (t₃ - t₀) * x =
        (t - t₀ - x * (t₁ - t₀)) / (t₃ - t₀) by ring]
    apply div_nonneg _ hd30.le
    have hxu : x * (t₃ - t₁) ≤ t₃ - t := (le_div_iff₀ hd31).mp hx.2
    nlinarith
  rw [hseq, volume_real_under_linear hu_nn hnn]
  dsimp [u, c, d]
  field_simp [hd30.ne', hd31.ne']; ring

/-- **Unified 3-Simplex Tail Quadrature Compatibility Theorem**:
For ANY tetrahedron with sorted vertex heights `t₀ ≤ t₁ ≤ a < t₂ ≤ t₃ ≤ d`, its standard
barycentric slice area `g(t) = volume.real (stdSlice t₀ t₁ t₂ t₃ t)` on `[a, d]` (multiplied
by any Jacobian `J ≥ 0`) satisfies the **exact** one-point quadrature hypothesis:
- if `t₂ < t₃`, `g(t) = α (t₃ - t)² + β (max 0 (t₂ - t))²` on `[a, t₃]` and `0` on `(t₃, d]`;
- if `t₂ = t₃`, `g(t) = α (t₃ - t) + β (t₃ - t)²` on `[a, t₃]` and `0` on `(t₃, d]`. -/
theorem stdSlice_area_formula_distinct {t₀ t₁ t₂ t₃ a t : ℝ}
    (h01 : t₀ ≤ t₁) (h1a : t₁ ≤ a) (ha2 : a < t₂) (h23 : t₂ < t₃) (hat : a ≤ t) :
    volume.real (stdSlice t₀ t₁ t₂ t₃ t) =
      if t ≤ t₃ then
        (1 / (2 * (t₃ - t₁) * (t₃ - t₂))) * (t₃ - t) ^ 2 +
        (-((t₃ - t₀) / (2 * (t₂ - t₀) * (t₂ - t₁) * (t₃ - t₂)))) * (max 0 (t₂ - t)) ^ 2
      else 0 := by
  by_cases ht3 : t ≤ t₃
  · rw [if_pos ht3]
    by_cases ht2 : t₂ ≤ t
    · rw [max_eq_left (sub_nonpos.mpr ht2), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      have := stdSlice_area_upper h01 (h1a.trans ha2.le) h23 ht2 ht3
      rw [this]; ring
    · have hlt2 : t < t₂ := not_le.mp ht2
      rw [max_eq_right (sub_nonneg.mpr hlt2.le)]
      have := stdSlice_area_middle h01 (h1a.trans_lt ha2) h23 (h1a.trans hat) hlt2.le
      rw [this]; ring
  · rw [if_neg ht3]
    have hempty : stdSlice t₀ t₁ t₂ t₃ t = ∅ := by
      ext ⟨x, y⟩; simp only [stdSlice, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hx, hy, _, hup⟩
      have h1 : 0 ≤ x * (t₃ - t₁) := mul_nonneg hx (by linarith)
      have h2 : 0 ≤ y * (t₃ - t₂) := mul_nonneg hy (by linarith)
      linarith
    simp [hempty]

/-- Exact one-point quadrature applied directly to a **3D simplex slice** (times any positive
Jacobian factor `J`): if `0 ≤ a < E < D ≤ d` and every tetrahedron in a finite triangulation `S`
has sorted heights `t₀ i ≤ t₁ i ≤ a` and top levels `(t₂ i, t₃ i)` contained in `{≤ a, E, D}`
(so at most two distinct levels exceed `a`), then `∫ t in a..d, t * g t = w * g f`! -/
theorem triangulation_quadRule_distinct {ι : Type*} (S : Finset ι)
    {a E D d : ℝ} (ha : 0 ≤ a) (haE : a < E) (hED : E < D) (hDd : D ≤ d)
    (cD cE : ι → ℝ) :
    let g := fun t => ∑ i ∈ S,
      ((if t ≤ D then cD i * (D - t) ^ 2 else 0) +
       (if t ≤ E then cE i * (E - t) ^ 2 else 0))
    ∫ t in a..d, t * g t = quadWeight a E D * g (secIntercept a E D) := by
  intro g
  let h : ℝ → ℝ := fun t =>
    if t ≤ D then (∑ i ∈ S, cD i) * (D - t) ^ 2 + (∑ i ∈ S, cE i) * (max 0 (E - t)) ^ 2 else 0
  have hEq : ∀ t, g t = h t := by
    intro t
    dsimp [g, h]
    rw [Finset.sum_add_distrib]
    by_cases htD : t ≤ D
    · rw [if_pos htD]
      have h1 : ∑ i ∈ S, (if t ≤ D then cD i * (D - t) ^ 2 else 0) =
          (∑ i ∈ S, cD i) * (D - t) ^ 2 := by
        simp [if_pos htD, Finset.sum_mul]
      have h2 : ∑ i ∈ S, (if t ≤ E then cE i * (E - t) ^ 2 else 0) =
          (∑ i ∈ S, cE i) * (max 0 (E - t)) ^ 2 := by
        by_cases htE : t ≤ E
        · simp [if_pos htE, max_eq_right (sub_nonneg.mpr htE), Finset.sum_mul]
        · simp [if_neg htE, max_eq_left (sub_nonpos.mpr (not_le.mp htE).le)]
      rw [h1, h2]
    · have htE : ¬(t ≤ E) := fun h => htD (h.trans hED.le)
      simp [if_neg htD, if_neg htE]
  simp_rw [hEq]
  exact quadRule_exact_distinct ha haE.le hED hDd

/-- Exact one-point quadrature applied directly to the **equal-level triangulation** case
(`t₀ i ≤ t₁ i ≤ a < D ≤ d`, where both extreme vertices share height `D`). -/
theorem triangulation_quadRule_equal {ι : Type*} (S : Finset ι)
    {a D d : ℝ} (ha : 0 ≤ a) (haD : a < D) (hDd : D ≤ d)
    (c1 c2 : ι → ℝ) :
    let g := fun t => ∑ i ∈ S,
      if t ≤ D then c1 i * (D - t) + c2 i * (D - t) ^ 2 else 0
    ∫ t in a..d, t * g t = quadWeight a D D * g (secIntercept a D D) := by
  intro g
  let h : ℝ → ℝ := fun t =>
    if t ≤ D then (∑ i ∈ S, c1 i) * (D - t) + (∑ i ∈ S, c2 i) * (D - t) ^ 2 else 0
  have hEq : ∀ t, g t = h t := by
    intro t
    dsimp [g, h]
    by_cases htD : t ≤ D
    · simp only [if_pos htD, Finset.sum_add_distrib, Finset.sum_mul]
    · simp [if_neg htD]
  simp_rw [hEq]
  exact quadRule_exact_equal ha haD hDd

end Lean13.TailQuad

#print axioms Lean13.TailQuad.quadRule_bounds
#print axioms Lean13.TailQuad.quadRule_one_vertex
#print axioms Lean13.TailQuad.quadRule_second_level_bound
#print axioms Lean13.TailQuad.quadRule_exact_distinct
#print axioms Lean13.TailQuad.quadRule_exact_equal
#print axioms Lean13.TailQuad.stdSlice_area_upper
#print axioms Lean13.TailQuad.stdSlice_area_middle
#print axioms Lean13.TailQuad.stdSlice_area_equal_top
#print axioms Lean13.TailQuad.stdSlice_area_formula_distinct
#print axioms Lean13.TailQuad.triangulation_quadRule_distinct
#print axioms Lean13.TailQuad.triangulation_quadRule_equal
