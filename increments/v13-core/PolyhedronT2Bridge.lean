import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
import TailT2
import TailQuadrature
import PolyhedronBridge
import FullPolyhedronQuad

/-!
# 3D Lebesgue `(T2)` Back-Side Tetrahedron & 3-Vertex Two-Point Quadrature Bridge

Closes `@verifier` audit note #3 on `PolyhedronBridge.lean` and connects `TailT2.lean`
directly to genuine 3D Lebesgue measure `MeasureTheory.volume` on `ℝ × (ℝ × ℝ)`:

1. **`tet4` Vertex Permutation Invariance** (`tet4_swap_01`, `tet4_swap_12`, `tet4_swap_23`):
   Directly from `PolyhedronBridge.tet4_eq_convexHull`.
2. **Exact 3D Lebesgue `(T2)` Theorem — ALL 4 Branches, Allowing `d < -1`!**
   (`tet_backside_T2_moment_exact`, `tet_backside_T2_moment_upper_bound`):
   For ANY back-side tetrahedron `T = tet4 (-1, yR) (d, yD) (b, yB) (a, yA)` (`X(R) = 1`, `t = -X`),
   with `d ≤ b ≤ a` (`d < -1` explicitly allowed!) and cut `c ≥ 0`:
   `∫ p in T ∩ {p | c ≤ p.1}, p.1 = (sliceArea T c / (12 * (1 + c)²)) * tailCoeff c a b d`!
   And for ANY global upper bounds `a ≤ a'`, `b ≤ b'`, `d ≤ d'`:
   `∫ p in T ∩ {p | c ≤ p.1}, p.1 ≤ (sliceArea T c / (12 * (1 + c)²)) * tailCoeff c a' b' d'`!
3. **Exact 3D Lebesgue 3-Vertex Two-Point Tail Quadrature**
   (`tet_tail_moment_three_vertex`, `tet_tail_volume_moment_three_vertex`):
   For ANY tetrahedron `T = tet4 v₀ v₁ v₂ v₃` with `v₀.1 ≤ a < v₁.1 < v₂.1 < v₃.1 ≤ d` (`0 ≤ a`),
   `∫ p in T ∩ {p | a ≤ p.1}, p.1 =
     weight1 a v₁.1 * sliceArea T (node1 a v₁.1) +
     weight2 a v₁.1 v₂.1 v₃.1 * sliceArea T (node2 a v₁.1 v₂.1 v₃.1)`!
-/

noncomputable section
namespace Lean13.T2Bridge

open Real Set MeasureTheory intervalIntegral
open Lean13.TailT2 Lean13.TailQuad Lean13.Bridge Lean13.FullQuad

abbrev R3 := ℝ × (ℝ × ℝ)
abbrev R2 := ℝ × ℝ

/-! ### 1. Elementary Helpers: `tet4` Symmetry, `int_sq`, and `stdSlice` Area on `[x₀, x₁]` -/

lemma tet4_swap_01 (v₀ v₁ v₂ v₃ : R3) : tet4 v₀ v₁ v₂ v₃ = tet4 v₁ v₀ v₂ v₃ := by
  rw [tet4_eq_convexHull, tet4_eq_convexHull]; congr 1; ext p; simp [or_left_comm]

lemma tet4_swap_12 (v₀ v₁ v₂ v₃ : R3) : tet4 v₀ v₁ v₂ v₃ = tet4 v₀ v₂ v₁ v₃ := by
  rw [tet4_eq_convexHull, tet4_eq_convexHull]; congr 1; ext p; simp [or_left_comm]

lemma tet4_swap_23 (v₀ v₁ v₂ v₃ : R3) : tet4 v₀ v₁ v₂ v₃ = tet4 v₀ v₁ v₃ v₂ := by
  rw [tet4_eq_convexHull, tet4_eq_convexHull]; congr 1; ext p; simp [or_comm]

private lemma int_t_sub_sq {a s d : ℝ} (has : a ≤ s) (hsd : s ≤ d) :
    ∫ t in a..d, t * (if t ≤ s then (s - t) ^ 2 else 0) =
      (s - a) ^ 3 * (s + 3 * a) / 12 := by
  have h1 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume a s :=
    ((by fun_prop : Continuous fun t : ℝ => t * (s - t) ^ 2).intervalIntegrable a s).congr
      (fun t ht => by rw [uIoc_of_le has] at ht; simp [ht.2])
  have h2 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume s d :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun t ht => by rw [uIoc_of_le hsd] at ht; simp [not_le.mpr ht.1])
  rw [← integral_add_adjacent_intervals h1 h2]
  have hz : ∫ t in s..d, t * (if t ≤ s then (s - t) ^ 2 else 0) = 0 := by
    have : EqOn (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) (fun _ => 0) (uIoc s d) := by
      intro t ht; rw [uIoc_of_le hsd] at ht; simp [not_le.mpr ht.1]
    rw [integral_congr_ae (by filter_upwards with t ht; exact this ht), intervalIntegral.integral_zero]
  rw [hz, add_zero]
  have hl : EqOn (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0))
      (fun t => t * (s - t) ^ 2) (uIoc a s) := by
    intro t ht; rw [uIoc_of_le has] at ht; simp [ht.2]
  rw [integral_congr_ae (by filter_upwards with t ht; exact hl ht)]
  let P : ℝ → ℝ := fun t => s ^ 2 * (t ^ 2 / 2) - 2 * s * (t ^ 3 / 3) + t ^ 4 / 4
  have hP : ∀ t ∈ uIcc a s, HasDerivAt P (t * (s - t) ^ 2) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2' : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := ((ht.fun_pow 2).div_const 2).congr_deriv (by ring)
    have h3' : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := ((ht.fun_pow 3).div_const 3).congr_deriv (by ring)
    have h4' : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := ((ht.fun_pow 4).div_const 4).congr_deriv (by ring)
    exact (((h2'.const_mul (s ^ 2)).sub (h3'.const_mul (2 * s))).add h4').congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable a s)]
  dsimp [P]; ring

private lemma int_t_sub_lin {a s : ℝ} (_has : a ≤ s) :
    ∫ t in a..s, t * (s - t) = (s - a) ^ 2 * (s + 2 * a) / 6 := by
  let P : ℝ → ℝ := fun t => s * (t ^ 2 / 2) - t ^ 3 / 3
  have hP : ∀ t ∈ uIcc a s, HasDerivAt P (t * (s - t)) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2' : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := ((ht.fun_pow 2).div_const 2).congr_deriv (by ring)
    have h3' : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := ((ht.fun_pow 3).div_const 3).congr_deriv (by ring)
    exact ((h2'.const_mul s).sub h3').congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable a s)]
  dsimp [P]; ring

private lemma int_t_add_one_sq {a s : ℝ} :
    ∫ t in a..s, t * (t + 1) ^ 2 =
      ((s ^ 4 / 4 + 2 * s ^ 3 / 3 + s ^ 2 / 2) - (a ^ 4 / 4 + 2 * a ^ 3 / 3 + a ^ 2 / 2)) := by
  let P : ℝ → ℝ := fun t => t ^ 4 / 4 + 2 * t ^ 3 / 3 + t ^ 2 / 2
  have hP : ∀ t ∈ uIcc a s, HasDerivAt P (t * (t + 1) ^ 2) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2' : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := ((ht.fun_pow 2).div_const 2).congr_deriv (by ring)
    have h3' : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * t ^ 2) t :=
      (((ht.fun_pow 3).const_mul 2).div_const 3).congr_deriv (by ring)
    have h4' : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := ((ht.fun_pow 4).div_const 4).congr_deriv (by ring)
    exact ((h4'.add h3').add h2').congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable a s)]

/-- Upper-band area formula for `stdSlice x₀ x₁ x₂ x₃ t` (symmetric in `x₁, x₂`!):
when `x₀ ≤ x₁ ≤ t ≤ x₃`, `x₀ ≤ x₂ ≤ t ≤ x₃`, `x₁ < x₃`, `x₂ < x₃`,
`volume.real (stdSlice x₀ x₁ x₂ x₃ t) = (x₃ - t)² / (2 (x₃ - x₁) (x₃ - x₂))`. -/
lemma stdSlice_area_high {x₀ x₁ x₂ x₃ t : ℝ}
    (h01 : x₀ ≤ x₁) (_h02 : x₀ ≤ x₂) (h1t : x₁ ≤ t) (h2t : x₂ ≤ t)
    (ht3 : t ≤ x₃) (h13 : x₁ < x₃) (h23 : x₂ < x₃) :
    volume.real (stdSlice x₀ x₁ x₂ x₃ t) = (x₃ - t) ^ 2 / (2 * (x₃ - x₁) * (x₃ - x₂)) := by
  let T : Set R2 := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (x₃ - x₁) + p.2 * (x₃ - x₂) ≤ x₃ - t }
  have heq : stdSlice x₀ x₁ x₂ x₃ t = T := by
    ext ⟨u, v⟩; simp only [stdSlice, T, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, _, hup⟩; exact ⟨hu, hv, hup⟩
    · rintro ⟨hu, hv, hup⟩
      refine ⟨hu, hv, ?_, hup⟩
      by_cases ht_eq : t = x₃
      · subst ht_eq
        have hu0 : u = 0 := by nlinarith [mul_nonneg hu (sub_pos.mpr h13).le, mul_nonneg hv (sub_pos.mpr h23).le]
        have hv0 : v = 0 := by nlinarith [mul_nonneg hu (sub_pos.mpr h13).le, mul_nonneg hv (sub_pos.mpr h23).le]
        rw [hu0, hv0]; linarith
      · have hdt : 0 < x₃ - t := sub_pos.mpr (lt_of_le_of_ne ht3 ht_eq)
        have h1 : (x₁ - x₀) * (x₃ - t) ≤ (x₃ - x₁) * (t - x₀) := by nlinarith
        have h2 : (x₂ - x₀) * (x₃ - t) ≤ (x₃ - x₂) * (t - x₀) := by nlinarith
        have hcomb : (x₃ - t) * (u * (x₁ - x₀) + v * (x₂ - x₀)) ≤
            (t - x₀) * (u * (x₃ - x₁) + v * (x₃ - x₂)) := by nlinarith
        have hcomb2 : (t - x₀) * (u * (x₃ - x₁) + v * (x₃ - x₂)) ≤ (t - x₀) * (x₃ - t) :=
          mul_le_mul_of_nonneg_left hup (by linarith)
        nlinarith
  rw [heq]
  let L := (x₃ - t) / (x₃ - x₁)
  have hL : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hmeas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le ((measurable_fst.mul_const _).add (measurable_snd.mul_const _)) measurable_const))
  have hlint : (volume : Measure R2) T = ENNReal.ofReal ((x₃ - t) ^ 2 / (2 * (x₃ - x₁) * (x₃ - x₂))) := by
    rw [show (volume : Measure R2) T = ∫⁻ p : R2, T.indicator (fun _ => (1 : ENNReal)) p by
          rw [lintegral_indicator hmeas, setLIntegral_one],
        Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (measurable_const.indicator hmeas).aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ v : ℝ, T.indicator (fun _ => (1 : ENNReal)) (u, v) =
        (Icc 0 L).indicator (fun u => ENNReal.ofReal ((x₃ - t - u * (x₃ - x₁)) / (x₃ - x₂))) u := by
      intro u
      by_cases hu : u ∈ Icc 0 L
      · rw [Set.indicator_of_mem hu]
        let b := (x₃ - t - u * (x₃ - x₁)) / (x₃ - x₂)
        have hf : (fun v : ℝ => T.indicator (fun _ => (1 : ENNReal)) (u, v)) =
            (Icc 0 b).indicator (fun _ => 1) := by
          funext v
          by_cases hv : v ∈ Icc 0 b
          · have hm : (u, v) ∈ T := ⟨hu.1, hv.1, by
              have := (le_div_iff₀ (sub_pos.mpr h23)).mp hv.2; linarith⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hv]
          · have hnm : (u, v) ∉ T := fun hm => hv ⟨hm.2.1,
              (le_div_iff₀ (sub_pos.mpr h23)).mpr (by linarith [hm.2.2])⟩
            rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hv]
        rw [hf, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hu]
        have hf : (fun v : ℝ => T.indicator (fun _ => (1 : ENNReal)) (u, v)) = fun _ => 0 := by
          funext v
          have hnm : (u, v) ∉ T := fun hm => hu ⟨hm.1,
            (le_div_iff₀ (sub_pos.mpr h13)).mpr (by nlinarith [mul_nonneg hm.2.1 (sub_pos.mpr h23).le, hm.2.2])⟩
          rw [Set.indicator_of_notMem hnm]
        rw [hf, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun u : ℝ => (x₃ - t - u * (x₃ - x₁)) / (x₃ - x₂)).continuousOn.integrableOn_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact div_nonneg (by have := (le_div_iff₀ (sub_pos.mpr h13)).mp hu.2; linarith) (by linarith)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
    let P : ℝ → ℝ := fun u => ((x₃ - t) * u - (x₃ - x₁) * (u ^ 2 / 2)) / (x₃ - x₂)
    have hP : ∀ u ∈ uIcc 0 L, HasDerivAt P ((x₃ - t - u * (x₃ - x₁)) / (x₃ - x₂)) u := by
      intro u _
      have hu : HasDerivAt (fun s : ℝ => s) 1 u := hasDerivAt_id u
      have hu2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := ((hu.fun_pow 2).div_const 2).congr_deriv (by ring)
      exact (((hu.const_mul (x₃ - t)).sub (hu2.const_mul (x₃ - x₁))).div_const (x₃ - x₂)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 L)]
    dsimp [P, L]; field_simp [(sub_pos.mpr h13).ne', (sub_pos.mpr h23).ne']; ring
  rw [Measure.real, hlint, ENNReal.toReal_ofReal (by positivity)]

/-- Lower-band area formula for `stdSlice x₀ x₁ x₂ x₃ t` when `x₀ ≤ t ≤ x₁ ≤ x₂ ≤ x₃` (`x₀ < x₁, x₀ < x₂`):
it is the right triangle `{(u, v) | 0 ≤ u, 0 ≤ v, u(x₁-x₀) + v(x₂-x₀) ≤ t-x₀}` of area
`(t - x₀)² / (2 (x₁ - x₀) (x₂ - x₀))`! -/
lemma stdSlice_area_low {x₀ x₁ x₂ x₃ t : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (ht0 : x₀ ≤ t) (ht1 : t ≤ x₁) :
    volume.real (stdSlice x₀ x₁ x₂ x₃ t) = (t - x₀) ^ 2 / (2 * (x₁ - x₀) * (x₂ - x₀)) := by
  have h02 : x₀ < x₂ := lt_of_lt_of_le h01 h12
  have heq : stdSlice x₀ x₁ x₂ x₃ t =
      { p : R2 | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (x₁ - x₀) + p.2 * (x₂ - x₀) ≤ t - x₀ } := by
    ext ⟨u, v⟩; simp only [stdSlice, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, hlo, _⟩; exact ⟨hu, hv, hlo⟩
    · rintro ⟨hu, hv, hlo⟩
      refine ⟨hu, hv, hlo, ?_⟩
      have hu_le : u ≤ (t - x₀) / (x₁ - x₀) := by
        rw [le_div_iff₀ (sub_pos.mpr h01)]; nlinarith [mul_nonneg hv (sub_nonneg.mpr h02.le)]
      have hratio : (x₃ - x₁) * (t - x₀) ≤ (x₃ - t) * (x₁ - x₀) := by nlinarith
      have hslope : (x₃ - x₂) * (x₁ - x₀) ≤ (x₃ - x₁) * (x₂ - x₀) := by nlinarith
      have hstep : (x₁ - x₀) * (u * (x₃ - x₁) + v * (x₃ - x₂)) ≤
          (x₃ - x₁) * (u * (x₁ - x₀) + v * (x₂ - x₀)) := by nlinarith
      have hstep2 : (x₃ - x₁) * (u * (x₁ - x₀) + v * (x₂ - x₀)) ≤ (x₃ - t) * (x₁ - x₀) := by
        calc (x₃ - x₁) * (u * (x₁ - x₀) + v * (x₂ - x₀))
            ≤ (x₃ - x₁) * (t - x₀) := mul_le_mul_of_nonneg_left hlo (by linarith)
          _ ≤ (x₃ - t) * (x₁ - x₀) := hratio
      nlinarith
  rw [heq]
  -- Compute area by 1D Fubini (same as `volume_real_stdTri2`)
  let T : Set R2 := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 * (x₁ - x₀) + p.2 * (x₂ - x₀) ≤ t - x₀ }
  let L := (t - x₀) / (x₁ - x₀)
  have hL : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hmeas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le ((measurable_fst.mul_const _).add (measurable_snd.mul_const _)) measurable_const))
  have hlint : (volume : Measure R2) T = ENNReal.ofReal ((t - x₀) ^ 2 / (2 * (x₁ - x₀) * (x₂ - x₀))) := by
    rw [show (volume : Measure R2) T = ∫⁻ p : R2, T.indicator (fun _ => (1 : ENNReal)) p by
          rw [lintegral_indicator hmeas, setLIntegral_one],
        Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (measurable_const.indicator hmeas).aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ v : ℝ, T.indicator (fun _ => (1 : ENNReal)) (u, v) =
        (Icc 0 L).indicator (fun u => ENNReal.ofReal ((t - x₀ - u * (x₁ - x₀)) / (x₂ - x₀))) u := by
      intro u
      by_cases hu : u ∈ Icc 0 L
      · rw [Set.indicator_of_mem hu]
        let b := (t - x₀ - u * (x₁ - x₀)) / (x₂ - x₀)
        have hf : (fun v : ℝ => T.indicator (fun _ => (1 : ENNReal)) (u, v)) =
            (Icc 0 b).indicator (fun _ => 1) := by
          funext v
          by_cases hv : v ∈ Icc 0 b
          · have hm : (u, v) ∈ T := ⟨hu.1, hv.1, by
              have := (le_div_iff₀ (sub_pos.mpr h02)).mp hv.2; linarith⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hv]
          · have hnm : (u, v) ∉ T := fun hm => hv ⟨hm.2.1,
              (le_div_iff₀ (sub_pos.mpr h02)).mpr (by linarith [hm.2.2])⟩
            rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hv]
        rw [hf, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hu]
        have hf : (fun v : ℝ => T.indicator (fun _ => (1 : ENNReal)) (u, v)) = fun _ => 0 := by
          funext v
          have hnm : (u, v) ∉ T := fun hm => hu ⟨hm.1,
            (le_div_iff₀ (sub_pos.mpr h01)).mpr (by nlinarith [mul_nonneg hm.2.1 (sub_nonneg.mpr h02.le), hm.2.2])⟩
          rw [Set.indicator_of_notMem hnm]
        rw [hf, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun u : ℝ => (t - x₀ - u * (x₁ - x₀)) / (x₂ - x₀)).continuousOn.integrableOn_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact div_nonneg (by have := (le_div_iff₀ (sub_pos.mpr h01)).mp hu.2; linarith) (by linarith)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
    let P : ℝ → ℝ := fun u => ((t - x₀) * u - (x₁ - x₀) * (u ^ 2 / 2)) / (x₂ - x₀)
    have hP : ∀ u ∈ uIcc 0 L, HasDerivAt P ((t - x₀ - u * (x₁ - x₀)) / (x₂ - x₀)) u := by
      intro u _
      have hu : HasDerivAt (fun s : ℝ => s) 1 u := hasDerivAt_id u
      have hu2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := ((hu.fun_pow 2).div_const 2).congr_deriv (by ring)
      exact (((hu.const_mul (t - x₀)).sub (hu2.const_mul (x₁ - x₀))).div_const (x₂ - x₀)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 L)]
    dsimp [P, L]; field_simp [(sub_pos.mpr h01).ne', (sub_pos.mpr h02).ne']; ring
  rw [Measure.real, hlint, ENNReal.toReal_ofReal (by positivity)]

/-- Universal 3-piece formula for `stdSlice x₀ x₁ x₂ x₃ t` when `x₀ < x₁ < x₂ < x₃` and `x₀ ≤ t`! -/
lemma stdSlice_area_full_distinct {x₀ x₁ x₂ x₃ t : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (ht0 : x₀ ≤ t) :
    volume.real (stdSlice x₀ x₁ x₂ x₃ t) =
      if t ≤ x₁ then (t - x₀) ^ 2 / (2 * (x₁ - x₀) * (x₂ - x₀))
      else if t ≤ x₃ then
        (x₃ - t) ^ 2 / (2 * (x₃ - x₁) * (x₃ - x₂)) -
        ((x₃ - x₀) / (2 * (x₂ - x₀) * (x₂ - x₁) * (x₃ - x₂))) * (max 0 (x₂ - t)) ^ 2
      else 0 := by
  by_cases ht1 : t ≤ x₁
  · rw [if_pos ht1]; exact stdSlice_area_low h01 h12.le h23.le ht0 ht1
  · rw [if_neg ht1]
    have hgt1 : x₁ < t := not_le.mp ht1
    by_cases ht2 : t < x₂
    · have h := stdSlice_area_formula_distinct (a := x₁) h01.le le_rfl h12 h23 hgt1.le
      rw [h]; split_ifs <;> ring
    · by_cases ht3 : t ≤ x₃
      · rw [if_pos ht3, max_eq_left (by linarith : x₂ - t ≤ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
        exact stdSlice_area_high h01.le (by linarith) hgt1.le (not_lt.mp ht2) ht3 (by linarith) h23
      · rw [if_neg ht3]
        have hem : stdSlice x₀ x₁ x₂ x₃ t = ∅ := by
          ext ⟨u, v⟩; simp only [stdSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hu, hv, _, hup⟩
          have : 0 ≤ u * (x₃ - x₁) + v * (x₃ - x₂) :=
            add_nonneg (mul_nonneg hu (by linarith)) (mul_nonneg hv (by linarith))
          linarith
        simp [hem]

/-- Exact 3-piece identity for ANY `x₀ < x₁ < x₂ < x₃` as a linear combination of `(x₃-t)²`,
`max(0, x₂-t)²`, and `max(0, x₁-t)²` (for ALL `t ≥ x₀`!). -/
lemma stdSlice_area_three_basis {x₀ x₁ x₂ x₃ t : ℝ}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (ht0 : x₀ ≤ t) :
    let α := 1 / (2 * (x₃ - x₁) * (x₃ - x₂))
    let β := -((x₃ - x₀) / (2 * (x₂ - x₀) * (x₂ - x₁) * (x₃ - x₂)))
    let γ := (x₃ - x₀) / (2 * (x₁ - x₀) * (x₂ - x₁) * (x₃ - x₁))
    volume.real (stdSlice x₀ x₁ x₂ x₃ t) =
      if t ≤ x₃ then α * (x₃ - t) ^ 2 + β * (max 0 (x₂ - t)) ^ 2 + γ * (max 0 (x₁ - t)) ^ 2 else 0 := by
  intro α β γ
  rw [stdSlice_area_full_distinct h01 h12 h23 ht0]
  by_cases ht1 : t ≤ x₁
  · rw [if_pos ht1, if_pos (by linarith : t ≤ x₃),
      max_eq_right (by linarith : 0 ≤ x₂ - t), max_eq_right (by linarith : 0 ≤ x₁ - t)]
    dsimp [α, β, γ]
    field_simp [(sub_pos.mpr h01).ne', (sub_pos.mpr h12).ne', (sub_pos.mpr h23).ne',
      (show x₂ - x₀ ≠ 0 by linarith), (show x₃ - x₁ ≠ 0 by linarith), (show x₃ - x₀ ≠ 0 by linarith)]
    ring
  · rw [if_neg ht1]
    have hgt1 : x₁ < t := not_le.mp ht1
    by_cases ht3 : t ≤ x₃
    · rw [if_pos ht3, if_pos ht3, max_eq_left (by linarith : x₁ - t ≤ 0)]
      dsimp [α, β]; ring
    · rw [if_neg ht3, if_neg ht3]

private lemma tet_volume_integral_eq_slice_integral {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (had : a ≤ d) (hv_le : ∀ v ∈ ({v₀, v₁, v₂, v₃} : Finset R3), v.1 ≤ d) :
    let T := tet4 v₀ v₁ v₂ v₃
    ∫ p in T ∩ { p : R3 | a ≤ p.1 }, p.1 = ∫ t in a..d, t * sliceArea T t := by
  intro T
  let V : Finset R3 := {v₀, v₁, v₂, v₃}
  have hTeq : T = convexHull ℝ (V : Set R3) := by
    dsimp [T, V]; rw [tet4_eq_convexHull]; simp
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hTmeas : MeasurableSet (T ∩ { p : R3 | a ≤ p.1 }) := by
    rw [hTeq]
    have hcomp : IsCompact (convexHull ℝ (V : Set R3)) := by
      let S : Set (V → ℝ) := { w | (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1 }
      have hScl : IsClosed S :=
        IsClosed.inter
          (by change IsClosed { w : V → ℝ | ∀ v : V, 0 ≤ w v }
              simpa only [Set.ofPred_forall] using
                isClosed_iInter fun v : V => isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply v))
          (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const)
      have hScomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl
        fun w hw v _ => ⟨hw.1 v, (Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)).trans_eq hw.2⟩
      have himg : convexHull ℝ (V : Set R3) = (fun w : V → ℝ => ∑ v : V, w v • (v : R3)) '' S := by
        ext x; rw [convexHull_finset_mem_iff]
        constructor
        · rintro ⟨w, hw0, hw1, rfl⟩
          exact ⟨fun v => w v.1, ⟨fun v => hw0 v.1 v.2, (Finset.sum_coe_sort V w).trans hw1⟩,
            Finset.sum_coe_sort V (fun v => w v • v)⟩
        · rintro ⟨w, hw, rfl⟩
          classical
          refine ⟨fun x => if h : x ∈ V then w ⟨x, h⟩ else 0, fun x hx => by simp [hx, hw.1 ⟨x, hx⟩], ?_, ?_⟩
          · rw [← Finset.sum_coe_sort V (fun x => if h : x ∈ V then w ⟨x, h⟩ else 0)]
            convert hw.2 using 2 with v; simp [v.2]
          · change ∑ x ∈ V, (if h : x ∈ V then w ⟨x, h⟩ else 0) • x = ∑ v : V, w v • (v : R3)
            rw [← Finset.sum_coe_sort V]; refine Finset.sum_congr rfl fun v _ => by simp [v.2]
      rw [himg]; exact hScomp.image (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)
    exact hcomp.isClosed.measurableSet.inter (measurableSet_le measurable_const measurable_fst)
  have hsub : T ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpT, hpa⟩
    rw [hTeq] at hpT
    refine ⟨⟨hpa, ?_⟩, (hKsub hpT).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpT
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hv_le v hv) (hw0 v hv)
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea had hM hTmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d, sliceArea (T ∩ { p : R3 | a ≤ p.1 }) t = sliceArea T t := by
    intro t ht; rw [uIoc_of_le had] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ T ∧ a ≤ t ↔ (t, y) ∈ T
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]

/-! ### 2. Exact 3D Lebesgue `(T2)` Theorem (All 4 Branches, Allowing `d < -1`!) -/

/-- Pure 1D integral identity for the `(T2)` back-side tetrahedron (`R.1 = -1`, `d ≤ b ≤ a`, `0 ≤ c`).
Covers **all 4 branches** of `tailCoeff c a b d` including `d < -1`, `d = b`, and `b = a`! -/
private lemma stdSlice_T2_moment_core {c a b d : ℝ}
    (hc : 0 ≤ c) (hdb : d ≤ b) (hba : b ≤ a) (hR_lt : -1 < a) :
    let x₀ := min (-1) d
    let x₁ := max (-1) d
    ∫ t in c..max c a, t * volume.real (stdSlice x₀ x₁ b a t) =
      (volume.real (stdSlice x₀ x₁ b a c) / (12 * (1 + c) ^ 2)) * tailCoeff c a b d := by
  intro x₀ x₁
  have h1c : 0 < 1 + c := by linarith
  have h1a : 0 < 1 + a := by linarith
  -- Branch 1: `a ≤ c`
  by_cases hac : a ≤ c
  · rw [max_eq_left hac, intervalIntegral.integral_same]
    unfold tailCoeff; rw [if_pos hac, mul_zero]
  have hac_lt : c < a := not_le.mp hac
  rw [max_eq_right hac_lt.le]
  -- Helper for integrating `α (a-t)² + β max(0, b-t)² + γ max(0, x₁-t)²` over `[c, a]`
  have hint3 : ∀ (α β γ : ℝ),
      ∫ t in c..a, t * (α * (a - t) ^ 2 + β * (max 0 (b - t)) ^ 2 + γ * (max 0 (x₁ - t)) ^ 2) =
        α * ((a - c) ^ 3 * (a + 3 * c) / 12) +
        (if c ≤ b then β * ((b - c) ^ 3 * (b + 3 * c) / 12) else 0) +
        (if c ≤ x₁ then γ * ((x₁ - c) ^ 3 * (x₁ + 3 * c) / 12) else 0) := by
    intro α β γ
    have hsplit : ∀ (s : ℝ), s ≤ a →
        ∫ t in c..a, t * (max 0 (s - t)) ^ 2 =
          if c ≤ s then (s - c) ^ 3 * (s + 3 * c) / 12 else 0 := by
      intro s hsa
      by_cases hcs : c ≤ s
      · rw [if_pos hcs, ← int_t_sub_sq hcs hsa]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht; rw [uIoc_of_le hac_lt.le] at ht
        by_cases hts : t ≤ s
        · rw [if_pos hts, max_eq_right (sub_nonneg.mpr hts)]
        · rw [if_neg hts, max_eq_left (sub_nonpos.mpr (not_le.mp hts).le)]; ring
      · rw [if_neg hcs]
        have : EqOn (fun t : ℝ => t * (max 0 (s - t)) ^ 2) (fun _ => 0) (uIoc c a) := by
          intro t ht; rw [uIoc_of_le hac_lt.le] at ht
          have hts : s - t ≤ 0 := by linarith [ht.1]
          simp [max_eq_left hts]
        rw [integral_congr_ae (by filter_upwards with t ht; exact this ht), intervalIntegral.integral_zero]
    have hfun : (fun t : ℝ => t * (α * (a - t) ^ 2 + β * (max 0 (b - t)) ^ 2 + γ * (max 0 (x₁ - t)) ^ 2)) =
        fun t : ℝ => (α * (t * (a - t) ^ 2) + β * (t * (max 0 (b - t)) ^ 2)) +
          γ * (t * (max 0 (x₁ - t)) ^ 2) := by funext t; ring
    rw [hfun,
      integral_add
        (((by fun_prop : Continuous fun t : ℝ => α * (t * (a - t) ^ 2)).intervalIntegrable c a).add
         ((by fun_prop : Continuous fun t : ℝ => β * (t * (max 0 (b - t)) ^ 2)).intervalIntegrable c a))
        ((by fun_prop : Continuous fun t : ℝ => γ * (t * (max 0 (x₁ - t)) ^ 2)).intervalIntegrable c a),
      integral_add
        ((by fun_prop : Continuous fun t : ℝ => α * (t * (a - t) ^ 2)).intervalIntegrable c a)
        ((by fun_prop : Continuous fun t : ℝ => β * (t * (max 0 (b - t)) ^ 2)).intervalIntegrable c a),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsplit b hba, hsplit x₁ (by
        dsimp [x₁]; exact max_le hR_lt.le (hdb.trans hba))]
    have ha_int : ∫ t in c..a, t * (a - t) ^ 2 = (a - c) ^ 3 * (a + 3 * c) / 12 := by
      have := hsplit a le_rfl; rw [if_pos hac_lt.le] at this
      rw [← this]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht; rw [uIoc_of_le hac_lt.le] at ht
      rw [max_eq_right (sub_nonneg.mpr ht.2)]
    rw [ha_int]; split_ifs <;> ring
  -- Branch 2: `b ≤ c < a`
  by_cases hbc : b ≤ c
  · unfold tailCoeff; rw [if_neg hac, if_pos hbc, tailT_one_vertex]
    have hx1_le : x₁ ≤ c := by dsimp [x₁]; exact max_le (by linarith) (hdb.trans hbc)
    have hx0_le_x1 : x₀ ≤ x₁ := min_le_max
    have hx0_le_b : x₀ ≤ b := by dsimp [x₀]; exact (min_le_right (-1) d).trans hdb
    have harea : ∀ t ∈ uIcc c a,
        volume.real (stdSlice x₀ x₁ b a t) = (a - t) ^ 2 / (2 * (a - x₁) * (a - b)) := by
      intro t ht; rw [uIcc_of_le hac_lt.le] at ht
      exact stdSlice_area_high hx0_le_x1 hx0_le_b (hx1_le.trans ht.1) (hbc.trans ht.1)
        ht.2 (by linarith) (by linarith)
    have hval : ∫ t in c..a, t * ((a - t) ^ 2 / (2 * (a - x₁) * (a - b))) =
        ((a - c) ^ 2 / (2 * (a - x₁) * (a - b))) / (12 * (1 + c) ^ 2) *
          ((1 + c) ^ 2 * (a - c) * (a + 3 * c)) := by
      have h1 : ∀ t ∈ uIoc c a,
          t * ((a - t) ^ 2 / (2 * (a - x₁) * (a - b))) =
            (1 / (2 * (a - x₁) * (a - b))) * (t * (if t ≤ a then (a - t) ^ 2 else 0)) := by
        intro t ht; rw [uIoc_of_le hac_lt.le] at ht; rw [if_pos ht.2]; ring
      rw [intervalIntegral.integral_congr_ae (by filter_upwards with t ht; exact h1 t ht),
        intervalIntegral.integral_const_mul, int_t_sub_sq hac_lt.le le_rfl]
      field_simp [h1c.ne']
    rw [intervalIntegral.integral_congr (fun t ht => by rw [harea t ht]),
      harea c (by rw [uIcc_of_le hac_lt.le]; exact ⟨le_rfl, hac_lt.le⟩), hval]
  have hcb_lt : c < b := not_le.mp hbc
  -- Branch 3: `c ≤ d` (so `-1 < 0 ≤ c ≤ d ≤ b ≤ a`)
  by_cases hcd : c ≤ d
  · unfold tailCoeff; rw [if_neg hac, if_neg hbc, if_pos hcd]
    have hx0 : x₀ = -1 := min_eq_left (by linarith)
    have hx1 : x₁ = d := max_eq_right (by linarith)
    rw [hx0, hx1]
    by_cases hdb_lt : d < b
    · by_cases hba_lt : b < a
      · have h01 : (-1 : ℝ) < d := by linarith
        let α := 1 / (2 * (a - d) * (a - b))
        let β := -((a + 1) / (2 * (b + 1) * (b - d) * (a - b)))
        let γ := (a + 1) / (2 * (d + 1) * (b - d) * (a - d))
        have hpw : ∀ t ∈ uIcc c a,
            volume.real (stdSlice (-1) d b a t) =
              α * (a - t) ^ 2 + β * (max 0 (b - t)) ^ 2 + γ * (max 0 (d - t)) ^ 2 := by
          intro t ht; rw [uIcc_of_le hac_lt.le] at ht
          have h := stdSlice_area_three_basis (t := t) h01 hdb_lt hba_lt (by linarith [ht.1])
          dsimp only at h; rw [h, if_pos ht.2]
          dsimp [α, β, γ]; ring
        have hi3 := hint3 α β γ
        rw [hx1] at hi3
        rw [intervalIntegral.integral_congr (fun t ht => by rw [hpw t ht]),
          hpw c (by rw [uIcc_of_le hac_lt.le]; exact ⟨le_rfl, hac_lt.le⟩),
          hi3, if_pos hcb_lt.le, if_pos hcd]
        rw [max_eq_right (sub_nonneg.mpr hcb_lt.le), max_eq_right (sub_nonneg.mpr hcd)]
        dsimp [α, β, γ, tailT, tailF]
        field_simp [h1c.ne', (show d + 1 ≠ 0 by linarith), (sub_pos.mpr hdb_lt).ne',
          (sub_pos.mpr hba_lt).ne', (show b + 1 ≠ 0 by linarith), (show a - d ≠ 0 by linarith)]
        ring
      · -- `c ≤ d < b = a`
        have hba_eq : b = a := le_antisymm hba (not_lt.mp hba_lt)
        subst hba_eq
        have hda : d < b := hdb_lt
        have h1 : IntervalIntegrable (fun t => t * volume.real (stdSlice (-1) d b b t)) volume c d :=
          ((by fun_prop : Continuous fun t : ℝ => t * ((t + 1) ^ 2 / (2 * (d + 1) * (b + 1)))).intervalIntegrable c d).congr
            (fun t ht => by
              rw [uIoc_of_le hcd] at ht
              rw [stdSlice_area_low (by linarith) hda.le le_rfl (by linarith [ht.1]) ht.2]; ring)
        have h2 : IntervalIntegrable (fun t => t * volume.real (stdSlice (-1) d b b t)) volume d b :=
          ((by fun_prop : Continuous fun t : ℝ =>
              t * ((b - t) / (b - d) - (2 * b + 1 - d) / (2 * (b + 1) * (b - d) ^ 2) * (b - t) ^ 2)).intervalIntegrable d b).congr
            (fun t ht => by
              rw [uIoc_of_le hda.le] at ht
              rw [stdSlice_area_equal_top (by linarith) (by linarith) ht.1.le ht.2]; ring)
        rw [← integral_add_adjacent_intervals h1 h2]
        have hi1 : ∫ t in c..d, t * volume.real (stdSlice (-1) d b b t) =
            (1 / (2 * (d + 1) * (b + 1))) * ∫ t in c..d, t * (t + 1) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht; rw [uIoc_of_le hcd] at ht
          rw [stdSlice_area_low (by linarith) hda.le le_rfl (by linarith [ht.1]) ht.2]; ring
        have hi2 : ∫ t in d..b, t * volume.real (stdSlice (-1) d b b t) =
            (1 / (b - d)) * (∫ t in d..b, t * (b - t)) -
            ((2 * b + 1 - d) / (2 * (b + 1) * (b - d) ^ 2)) * (∫ t in d..b, t * (if t ≤ b then (b - t) ^ 2 else 0)) := by
          have heq2 : ∀ t ∈ uIoc d b,
              t * volume.real (stdSlice (-1) d b b t) =
                (1 / (b - d)) * (t * (b - t)) -
                ((2 * b + 1 - d) / (2 * (b + 1) * (b - d) ^ 2)) * (t * (if t ≤ b then (b - t) ^ 2 else 0)) := by
            intro t ht; rw [uIoc_of_le hda.le] at ht
            rw [stdSlice_area_equal_top (by linarith) (by linarith) ht.1.le ht.2, if_pos ht.2]; ring
          have ha2 : IntervalIntegrable (fun t : ℝ => t * (if t ≤ b then (b - t) ^ 2 else 0)) volume d b :=
            ((by fun_prop : Continuous fun t : ℝ => t * (b - t) ^ 2).intervalIntegrable d b).congr
              (fun t ht => by rw [uIoc_of_le hda.le] at ht; simp [ht.2])
          rw [intervalIntegral.integral_congr_ae (by filter_upwards with t ht; exact heq2 t ht),
            intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => t * (b - t)).intervalIntegrable d b |>.const_mul _)
              (ha2.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [hi1, hi2, int_t_add_one_sq, int_t_sub_lin hda.le, int_t_sub_sq hda.le le_rfl,
          stdSlice_area_low (by linarith) hda.le le_rfl (by linarith) hcd]
        dsimp [tailT, tailF]
        field_simp [h1c.ne', (show d + 1 ≠ 0 by linarith), (show b + 1 ≠ 0 by linarith),
          (sub_pos.mpr hda).ne']
        ring
    · -- `c ≤ d = b ≤ a`
      have hdb_eq : d = b := le_antisymm hdb (not_lt.mp hdb_lt)
      subst hdb_eq
      by_cases hda_lt : d < a
      · have h1 : IntervalIntegrable (fun t => t * volume.real (stdSlice (-1) d d a t)) volume c d :=
          ((by fun_prop : Continuous fun t : ℝ => t * ((t + 1) ^ 2 / (2 * (d + 1) * (d + 1)))).intervalIntegrable c d).congr
            (fun t ht => by
              rw [uIoc_of_le hcd] at ht
              rw [stdSlice_area_low (by linarith) le_rfl hda_lt.le (by linarith [ht.1]) ht.2]; ring)
        have h2 : IntervalIntegrable (fun t => t * volume.real (stdSlice (-1) d d a t)) volume d a :=
          ((by fun_prop : Continuous fun t : ℝ => t * ((a - t) ^ 2 / (2 * (a - d) * (a - d)))).intervalIntegrable d a).congr
            (fun t ht => by
              rw [uIoc_of_le hda_lt.le] at ht
              rw [stdSlice_area_high (by linarith) (by linarith) ht.1.le ht.1.le ht.2 hda_lt hda_lt])
        rw [← integral_add_adjacent_intervals h1 h2]
        have hi1 : ∫ t in c..d, t * volume.real (stdSlice (-1) d d a t) =
            (1 / (2 * (d + 1) * (d + 1))) * ∫ t in c..d, t * (t + 1) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht; rw [uIoc_of_le hcd] at ht
          rw [stdSlice_area_low (by linarith) le_rfl hda_lt.le (by linarith [ht.1]) ht.2]; ring
        have hi2 : ∫ t in d..a, t * volume.real (stdSlice (-1) d d a t) =
            (1 / (2 * (a - d) * (a - d))) * ∫ t in d..a, t * (if t ≤ a then (a - t) ^ 2 else 0) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht; rw [uIoc_of_le hda_lt.le] at ht
          rw [stdSlice_area_high (by linarith) (by linarith) ht.1.le ht.1.le ht.2 hda_lt hda_lt, if_pos ht.2]; ring
        rw [hi1, hi2, int_t_add_one_sq, int_t_sub_sq hda_lt.le le_rfl,
          stdSlice_area_low (by linarith) le_rfl hda_lt.le (by linarith) hcd]
        dsimp [tailT, tailF]
        field_simp [h1c.ne', (show d + 1 ≠ 0 by linarith), (sub_pos.mpr hda_lt).ne']
        ring
      · -- `c ≤ d = b = a`
        have hda_eq : d = a := le_antisymm hba (not_lt.mp hda_lt)
        subst hda_eq
        have hi : ∫ t in c..d, t * volume.real (stdSlice (-1) d d d t) =
            (1 / (2 * (d + 1) * (d + 1))) * ∫ t in c..d, t * (t + 1) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht; rw [uIoc_of_le hac_lt.le] at ht
          rw [stdSlice_area_low (by linarith) le_rfl le_rfl (by linarith [ht.1]) ht.2]; ring
        rw [hi, int_t_add_one_sq, stdSlice_area_low (by linarith) le_rfl le_rfl (by linarith) hcd]
        dsimp [tailT, tailF]
        field_simp [h1c.ne', (show d + 1 ≠ 0 by linarith)]
        ring
  -- Branch 4: `d < c < b ≤ a` (works uniformly for `d < -1`, `d = -1`, and `-1 < d < c`!)
  have hdc_lt : d < c := not_le.mp hcd
  unfold tailCoeff; rw [if_neg hac, if_neg hbc, if_neg hcd]
  have hx0_le_x1 : x₀ ≤ x₁ := min_le_max
  have hx1_lt_c : x₁ < c ∨ x₁ = c := by
    left; dsimp [x₁]; exact max_lt (by linarith) hdc_lt
  have hx1_le_c : x₁ ≤ c := by dsimp [x₁]; exact max_le (by linarith) hdc_lt.le
  have hx1_lt_b : x₁ < b := lt_of_le_of_lt hx1_le_c hcb_lt
  by_cases hba_lt : b < a
  · let α := 1 / (2 * (a - x₁) * (a - b))
    let β := -((a - x₀) / (2 * (b - x₀) * (b - x₁) * (a - b)))
    have hpw : ∀ t ∈ uIcc c a,
        volume.real (stdSlice x₀ x₁ b a t) =
          α * (a - t) ^ 2 + β * (max 0 (b - t)) ^ 2 + 0 * (max 0 (x₁ - t)) ^ 2 := by
      intro t ht; rw [uIcc_of_le hac_lt.le] at ht
      have h := stdSlice_area_formula_distinct hx0_le_x1 hx1_le_c hcb_lt hba_lt ht.1
      rw [h, if_pos ht.2]; dsimp [α, β]; ring
    rw [intervalIntegral.integral_congr (fun t ht => by rw [hpw t ht]),
      hpw c (by rw [uIcc_of_le hac_lt.le]; exact ⟨le_rfl, hac_lt.le⟩),
      hint3 α β 0, if_pos hcb_lt.le]
    simp only [zero_mul, ite_self, add_zero]
    rw [max_eq_right (sub_nonneg.mpr hcb_lt.le)]
    by_cases hd_neg : d < -1
    · have hx0 : x₀ = d := min_eq_right hd_neg.le
      have hx1 : x₁ = -1 := max_eq_left hd_neg.le
      dsimp only [α, β]; rw [hx0, hx1]
      dsimp only [tailT, tailF]
      have hM : 0 < (a - c) * (b - d) * (1 + c) := mul_pos (mul_pos (by linarith) (by linarith)) h1c
      have hN : 0 < (b - c) * (c - d) * (1 + a) := mul_pos (mul_pos (by linarith) (by linarith)) h1a
      set D := (a - c) * (b - d) * (1 + c) + (b - c) * (c - d) * (1 + a)
      have hD : D ≠ 0 := by dsimp [D]; linarith
      have h1 : a - -1 ≠ 0 := by linarith
      have h2 : b - -1 ≠ 0 := by linarith
      have h3 : a - b ≠ 0 := by linarith
      have h4 : b - d ≠ 0 := by linarith
      have h5 : a - d ≠ 0 := by linarith
      have h6 : 1 + c ≠ 0 := by linarith
      field_simp
      dsimp [D]
      ring
    · have hd_ge : -1 ≤ d := not_lt.mp hd_neg
      have hx0 : x₀ = -1 := min_eq_left hd_ge
      have hx1 : x₁ = d := max_eq_right hd_ge
      dsimp only [α, β]; rw [hx0, hx1]
      dsimp only [tailT, tailF]
      have hM : 0 < (a - c) * (b - d) * (1 + c) := mul_pos (mul_pos (by linarith) (by linarith)) h1c
      have hN : 0 < (b - c) * (c - d) * (1 + a) := mul_pos (mul_pos (by linarith) (by linarith)) h1a
      set D := (a - c) * (b - d) * (1 + c) + (b - c) * (c - d) * (1 + a)
      have hD : D ≠ 0 := by dsimp [D]; linarith
      have h1 : a - -1 ≠ 0 := by linarith
      have h2 : b - -1 ≠ 0 := by linarith
      have h3 : a - b ≠ 0 := by linarith
      have h4 : b - d ≠ 0 := by linarith
      have h5 : a - d ≠ 0 := by linarith
      have h6 : 1 + c ≠ 0 := by linarith
      field_simp
      dsimp [D]
      ring
  · -- Branch 4, `b = a` (`d < c < b = a`)
    have hba_eq : b = a := le_antisymm hba (not_lt.mp hba_lt)
    subst hba_eq
    have heq2 : ∀ t ∈ uIcc c b,
        volume.real (stdSlice x₀ x₁ b b t) =
          (1 / (b - x₁)) * (b - t) -
          ((2 * b - x₀ - x₁) / (2 * (b - x₀) * (b - x₁) ^ 2)) * (b - t) ^ 2 := by
      intro t ht; rw [uIcc_of_le hac_lt.le] at ht
      rw [stdSlice_area_equal_top hx0_le_x1 hx1_lt_b (hx1_le_c.trans ht.1) ht.2]; ring
    have ha2 : IntervalIntegrable (fun t : ℝ => t * (if t ≤ b then (b - t) ^ 2 else 0)) volume c b :=
      ((by fun_prop : Continuous fun t : ℝ => t * (b - t) ^ 2).intervalIntegrable c b).congr
        (fun t ht => by rw [uIoc_of_le hac_lt.le] at ht; simp [ht.2])
    have hi : ∫ t in c..b, t * volume.real (stdSlice x₀ x₁ b b t) =
        (1 / (b - x₁)) * (∫ t in c..b, t * (b - t)) -
        ((2 * b - x₀ - x₁) / (2 * (b - x₀) * (b - x₁) ^ 2)) *
          (∫ t in c..b, t * (if t ≤ b then (b - t) ^ 2 else 0)) := by
      have hcongr : ∀ t ∈ uIoc c b,
          t * volume.real (stdSlice x₀ x₁ b b t) =
            (1 / (b - x₁)) * (t * (b - t)) -
            ((2 * b - x₀ - x₁) / (2 * (b - x₀) * (b - x₁) ^ 2)) *
              (t * (if t ≤ b then (b - t) ^ 2 else 0)) := by
        intro t ht; rw [uIoc_of_le hac_lt.le] at ht
        rw [heq2 t (by rw [uIcc_of_le hac_lt.le]; exact ⟨ht.1.le, ht.2⟩), if_pos ht.2]; ring
      rw [intervalIntegral.integral_congr_ae (by filter_upwards with t ht; exact hcongr t ht),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ => t * (b - t)).intervalIntegrable c b |>.const_mul _)
          (ha2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hi, int_t_sub_lin hac_lt.le, int_t_sub_sq hac_lt.le le_rfl,
      heq2 c (by rw [uIcc_of_le hac_lt.le]; exact ⟨le_rfl, hac_lt.le⟩)]
    by_cases hd_neg : d < -1
    · have hx0 : x₀ = d := min_eq_right hd_neg.le
      have hx1 : x₁ = -1 := max_eq_left hd_neg.le
      rw [hx0, hx1]
      dsimp only [tailT, tailF]
      have hM : 0 < (b - c) * (b - d) * (1 + c) :=
        mul_pos (mul_pos (by linarith) (by linarith)) h1c
      have hN : 0 < (b - c) * (c - d) * (1 + b) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      set D := (b - c) * (b - d) * (1 + c) + (b - c) * (c - d) * (1 + b)
      have hD : D ≠ 0 := by dsimp [D]; linarith
      have h1 : b - -1 ≠ 0 := by linarith
      have h2 : b - d ≠ 0 := by linarith
      have h3 : 1 + c ≠ 0 := by linarith
      field_simp
      dsimp [D]
      ring
    · have hd_ge : -1 ≤ d := not_lt.mp hd_neg
      have hx0 : x₀ = -1 := min_eq_left hd_ge
      have hx1 : x₁ = d := max_eq_right hd_ge
      rw [hx0, hx1]
      dsimp only [tailT, tailF]
      have hM : 0 < (b - c) * (b - d) * (1 + c) :=
        mul_pos (mul_pos (by linarith) (by linarith)) h1c
      have hN : 0 < (b - c) * (c - d) * (1 + b) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      set D := (b - c) * (b - d) * (1 + c) + (b - c) * (c - d) * (1 + b)
      have hD : D ≠ 0 := by dsimp [D]; linarith
      have h1 : b - -1 ≠ 0 := by linarith
      have h2 : b - d ≠ 0 := by linarith
      have h3 : 1 + c ≠ 0 := by linarith
      field_simp
      dsimp [D]
      ring

/-- **Exact 3D Lebesgue `(T2)` Back-Side Tetrahedron Moment Identity**
(ALL 4 branches, including `d < -1`, with exact `MeasureTheory.volume`!):
For `R = (-1, yR), D = (d, yD), B = (b, yB), A = (a, yA)` (`X(R) = 1`, `t = -X`, `d ≤ b ≤ a`,
`0 ≤ c`, `-1 < a`):
`∫ p in tet4 R D B A ∩ {p | c ≤ p.1}, p.1 = (sliceArea (tet4 R D B A) c / (12 * (1 + c)²)) * tailCoeff c a b d`. -/
theorem tet_backside_T2_moment_exact {R D B A : R3} {c : ℝ}
    (hR : R.1 = -1) (hc : 0 ≤ c) (hdb : D.1 ≤ B.1) (hba : B.1 ≤ A.1) (hRA : -1 < A.1) :
    let T := tet4 R D B A
    ∫ p in T ∩ { p : R3 | c ≤ p.1 }, p.1 =
      (sliceArea T c / (12 * (1 + c) ^ 2)) * tailCoeff c A.1 B.1 D.1 := by
  intro T
  have hv_le : ∀ v ∈ ({R, D, B, A} : Finset R3), v.1 ≤ max c A.1 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h <;> rw [h]
    · exact (by linarith : R.1 ≤ A.1).trans (le_max_right c A.1)
    · exact (hdb.trans hba).trans (le_max_right c A.1)
    · exact hba.trans (le_max_right c A.1)
    · exact le_max_right c A.1
  rw [tet_volume_integral_eq_slice_integral (le_max_left c A.1) hv_le]
  by_cases hd_neg : D.1 < -1
  · have hTeq : T = tet4 D R B A := tet4_swap_01 R D B A
    have hmin : min (-1) D.1 = D.1 := min_eq_right hd_neg.le
    have hmax : max (-1) D.1 = -1 := max_eq_left hd_neg.le
    have hsl : ∀ t : ℝ, sliceArea T t = |tetSliceDet D R B A| * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t) := by
      intro t; rw [hTeq, hmin, hmax, ← hR]; exact tet_sliceArea_eq_jac_mul_stdSlice (by linarith) t
    have hmul : ∀ t : ℝ, t * (|tetSliceDet D R B A| * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t)) =
        |tetSliceDet D R B A| * (t * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t)) := fun _ => by ring
    have hcore := stdSlice_T2_moment_core hc hdb hba hRA
    dsimp only at hcore
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hsl t, hmul t]),
      intervalIntegral.integral_const_mul, hcore, hsl c]
    ring
  · have hd_ge : -1 ≤ D.1 := not_lt.mp hd_neg
    have hmin : min (-1) D.1 = -1 := min_eq_left hd_ge
    have hmax : max (-1) D.1 = D.1 := max_eq_right hd_ge
    have hsl : ∀ t : ℝ, sliceArea T t = |tetSliceDet R D B A| * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t) := by
      intro t; rw [hmin, hmax, ← hR]; exact tet_sliceArea_eq_jac_mul_stdSlice (by linarith) t
    have hmul : ∀ t : ℝ, t * (|tetSliceDet R D B A| * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t)) =
        |tetSliceDet R D B A| * (t * volume.real (stdSlice (min (-1) D.1) (max (-1) D.1) B.1 A.1 t)) := fun _ => by ring
    have hcore := stdSlice_T2_moment_core hc hdb hba hRA
    dsimp only at hcore
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hsl t, hmul t]),
      intervalIntegral.integral_const_mul, hcore, hsl c]
    ring

/-- **Monotone Upper-Bound Corollary of `(T2)` on `MeasureTheory.volume`**:
Replacing `(A.1, B.1, D.1)` by ANY global upper bounds `(a', b', d')` (`A.1 ≤ a', B.1 ≤ b', D.1 ≤ d'`,
with `d' ≤ b' ≤ a'`) preserves the upper bound on `∫ p in T ∩ {p | c ≤ p.1}, p.1`! -/
theorem tet_backside_T2_moment_upper_bound {R D B A : R3} {c a' b' d' : ℝ}
    (hR : R.1 = -1) (hc : 0 ≤ c) (hdb : D.1 ≤ B.1) (hba : B.1 ≤ A.1) (hRA : -1 < A.1)
    (hA_le : A.1 ≤ a') (hB_le : B.1 ≤ b') (hD_le : D.1 ≤ d')
    (hdb' : d' ≤ b') (hba' : b' ≤ a') :
    let T := tet4 R D B A
    ∫ p in T ∩ { p : R3 | c ≤ p.1 }, p.1 ≤
      (sliceArea T c / (12 * (1 + c) ^ 2)) * tailCoeff c a' b' d' := by
  intro T
  rw [tet_backside_T2_moment_exact hR hc hdb hba hRA]
  have hfac_nn : 0 ≤ sliceArea T c / (12 * (1 + c) ^ 2) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  apply mul_le_mul_of_nonneg_left _ hfac_nn
  calc tailCoeff c A.1 B.1 D.1
      ≤ tailCoeff c a' B.1 D.1 := tailCoeff_mono_a hc hA_le hba hdb
    _ ≤ tailCoeff c a' b' D.1 := tailCoeff_mono_b hc hB_le hba' hdb
    _ ≤ tailCoeff c a' b' d' := tailCoeff_mono_d hc hD_le hdb' hba'

/-! ### 3. Exact 3D Lebesgue 3-Vertex Two-Point Tail Quadrature -/

/-- **Exact 3D Lebesgue 3-Vertex Two-Point Tail Quadrature for a Tetrahedron**
(closes `@verifier` audit note #3 on `PolyhedronBridge.lean`, generalizing Eq. (8) from 2 to 3 vertices!):
For ANY tetrahedron `T = tet4 v₀ v₁ v₂ v₃` with `v₀.1 ≤ a < v₁.1 < v₂.1 < v₃.1 ≤ d` (`0 ≤ a`):
`∫ p in T ∩ {p | a ≤ p.1}, p.1 =
  weight1 a v₁.1 * sliceArea T (node1 a v₁.1) +
  weight2 a v₁.1 v₂.1 v₃.1 * sliceArea T (node2 a v₁.1 v₂.1 v₃.1)`! -/
theorem tet_tail_volume_moment_three_vertex {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (ha : 0 ≤ a) (h0a : v₀.1 ≤ a) (ha1 : a < v₁.1) (h12 : v₁.1 < v₂.1)
    (h23 : v₂.1 < v₃.1) (h3d : v₃.1 ≤ d) :
    let T := tet4 v₀ v₁ v₂ v₃
    ∫ p in T ∩ { p : R3 | a ≤ p.1 }, p.1 =
      weight1 a v₁.1 * sliceArea T (node1 a v₁.1) +
      weight2 a v₁.1 v₂.1 v₃.1 * sliceArea T (node2 a v₁.1 v₂.1 v₃.1) := by
  intro T
  have hv_le : ∀ v ∈ ({v₀, v₁, v₂, v₃} : Finset R3), v.1 ≤ d := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> linarith
  rw [tet_volume_integral_eq_slice_integral (by linarith : a ≤ d) hv_le]
  let J := |tetSliceDet v₀ v₁ v₂ v₃|
  let α := J / (2 * (v₃.1 - v₁.1) * (v₃.1 - v₂.1))
  let β := -(J * (v₃.1 - v₀.1) / (2 * (v₂.1 - v₀.1) * (v₂.1 - v₁.1) * (v₃.1 - v₂.1)))
  let γ := J * (v₃.1 - v₀.1) / (2 * (v₁.1 - v₀.1) * (v₂.1 - v₁.1) * (v₃.1 - v₁.1))
  let g : ℝ → ℝ := fun t => if t ≤ v₃.1 then
    α * (v₃.1 - t) ^ 2 + β * (max 0 (v₂.1 - t)) ^ 2 + γ * (max 0 (v₁.1 - t)) ^ 2 else 0
  have hEq : ∀ t ∈ uIcc a d, sliceArea T t = g t := by
    intro t ht; rw [uIcc_of_le (by linarith : a ≤ d)] at ht
    rw [tet_sliceArea_eq_jac_mul_stdSlice (by linarith : v₀.1 < v₃.1) t,
      stdSlice_area_three_basis (by linarith) h12 h23 (h0a.trans ht.1)]
    dsimp [g, α, β, γ, J]; split_ifs <;> ring
  have hb := threeVertex_node_bounds ha ha1 h12.le h23.le (by linarith)
  have hf1_mem : node1 a v₁.1 ∈ uIcc a d := by
    rw [uIcc_of_le (by linarith : a ≤ d)]
    exact ⟨hb.1, by linarith [hb.2.1, h12, h23, h3d]⟩
  have hf2_mem : node2 a v₁.1 v₂.1 v₃.1 ∈ uIcc a d := by
    rw [uIcc_of_le (by linarith : a ≤ d)]
    exact ⟨by linarith [ha1, hb.2.2.1], hb.2.2.2.1.le.trans h3d⟩
  rw [integral_congr (fun t ht => by rw [hEq t ht]), hEq _ hf1_mem, hEq _ hf2_mem]
  exact threeVertex_quadRule_exact ha ha1 h12.le h23 h3d

end Lean13.T2Bridge

#print axioms Lean13.T2Bridge.tet4_swap_01
#print axioms Lean13.T2Bridge.tet4_swap_12
#print axioms Lean13.T2Bridge.tet4_swap_23
#print axioms Lean13.T2Bridge.stdSlice_area_low
#print axioms Lean13.T2Bridge.stdSlice_area_full_distinct
#print axioms Lean13.T2Bridge.stdSlice_area_three_basis
#print axioms Lean13.T2Bridge.tet_backside_T2_moment_exact
#print axioms Lean13.T2Bridge.tet_backside_T2_moment_upper_bound
#print axioms Lean13.T2Bridge.tet_tail_volume_moment_three_vertex
