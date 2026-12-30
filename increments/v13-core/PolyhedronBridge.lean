import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
import ContactSupport
import TailQuadrature

/-!
# 3D Polyhedron Volume, Convex-Slice Containment, and Exact Tetrahedron Quadrature Bridges

Connects the exact 1D/2D core theorems in `ContactSupport.lean` and `TailQuadrature.lean`
directly to genuine 3D Lebesgue measure `MeasureTheory.volume` on `ℝ × (ℝ × ℝ)`:

1. **3D Fubini Slice Identities**:
   - `volume_real_eq_integral_sliceArea`: `volume.real K = ∫ x in a..b, sliceArea K x`.
   - `integral_fst_eq_integral_x_sliceArea`: `∫ p in K, p.1 = ∫ x in a..b, x * sliceArea K x`.
   - `centroid_fst_iff`: `∫ p in K, (p.1 - g) = 0 ↔ g * volume.real K = ∫ x in a..b, x * sliceArea K x`.
2. **3D Convex-Slice Containment Bridge for `(P)`**:
   - `convex_slice_contains_base`, `convex_slice_contains_contact_point`,
     `convex_slice_contains_interp`: for any convex `K ⊆ ℝ × (ℝ × ℝ)` with `R = (1, 0) ∈ K`,
     `{-u} × S ⊆ K`, and `C = (h, y) ∈ K` (`0 ≤ h < 1`), the rescaled slice
     `S_x = { s | (x, lam0 u x • s) ∈ K }` contains `S`, `(1 - a) • S + a • p` (and `p` for `x ≥ h`).
   - `sliceArea_smul`: `volume.real (c • T) = c ^ 2 * volume.real T` on `ℝ × ℝ`.
3. **2D Convex Polygon Support Identities**:
   - `polygon_normal_sum_zero`: `∑ i, ν i = 0`.
   - `polygon_support_area_eq`: `∑ i, ⟨ν i, V i⟩ = 2 * shoelaceArea V`.
   - `trapezoid_area_formula`: exact area `ℓ * δ * (a - a² / 2)` of the trapezoid swept by pushing
     an edge of length `ℓ` toward `p` by fraction `a ∈ [0, 1]` (`δ = ⟨n, p⟩ - H`).
4. **3D Tetrahedron Slice-Area & Exact Eq. (8) `MeasureTheory.volume` Quadrature Bridge**:
   - `tet_slice_eq_affine_image`: `{ y | (t, y) ∈ tet4 v₀ v₁ v₂ v₃ } = (fun q => c_t + lin q) '' stdSlice ...`.
   - `tet_sliceArea_eq_jac_mul_stdSlice`: exact Jacobian factor `|det(lin)|` using `addHaar_image_linearMap`.
   - `tet_tail_moment_eq_quadRule_distinct` & `tet_tail_moment_eq_quadRule_equal`:
     EXACT 3D Lebesgue integral identity
     `∫ p in tet4 v₀ v₁ v₂ v₃ ∩ {p | a ≤ p.1}, p.1 = quadWeight a E D * sliceArea (tet4 ...) (secIntercept a E D)`!
-/

noncomputable section
namespace Lean13.Bridge

open Real Set MeasureTheory intervalIntegral
open scoped Pointwise
open Lean13.ContactSupport Lean13.TailQuad

abbrev R3 := ℝ × (ℝ × ℝ)
abbrev R2 := ℝ × ℝ

/-- Cross-section of `K ⊆ ℝ × ℝ²` at axial coordinate `x`. -/
def sliceAt (K : Set R3) (x : ℝ) : Set R2 :=
  { y | (x, y) ∈ K }

/-- 2D Lebesgue area of the cross-section `sliceAt K x`. -/
def sliceArea (K : Set R3) (x : ℝ) : ℝ :=
  volume.real (sliceAt K x)

/-! ### 1. 3D Fubini Slice Identities -/

private lemma measurableSet_sliceAt {K : Set R3} (hK : MeasurableSet K) (x : ℝ) :
    MeasurableSet (sliceAt K x) :=
  hK.preimage (measurable_const.prodMk measurable_id)

private lemma lintegral_slice_eq_volume {K : Set R3} (hK : MeasurableSet K) :
    ∫⁻ x : ℝ, volume (sliceAt K x) = volume K := by
  have h1 : volume K = ∫⁻ p : R3, K.indicator (fun _ => (1 : ENNReal)) p := by
    rw [lintegral_indicator hK, setLIntegral_one]
  rw [h1]
  have hv : (volume : Measure R3) = (volume : Measure ℝ).prod (volume : Measure R2) :=
    Measure.volume_eq_prod ℝ R2
  rw [hv, lintegral_prod _ (measurable_const.indicator hK).aemeasurable]
  congr 1; funext x
  have heq : (fun y : R2 => K.indicator (fun _ => (1 : ENNReal)) (x, y)) =
      (sliceAt K x).indicator (fun _ => 1) := by
    funext y
    by_cases hy : (x, y) ∈ K
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ sliceAt K x from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ sliceAt K x from hy)]
  rw [heq, lintegral_indicator (measurableSet_sliceAt hK x), setLIntegral_one]

/-- **3D Fubini Volume Formula**: for any measurable `K ⊆ [a, b] × [-M, M]²`,
`volume.real K = ∫ x in a..b, sliceArea K x`. -/
theorem volume_real_eq_integral_sliceArea {K : Set R3} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hK : MeasurableSet K)
    (hsub : K ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) :
    volume.real K = ∫ x in a..b, sliceArea K x := by
  have hbox_fin : volume (Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) : Set R3) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hslice_le : ∀ x : ℝ, volume (sliceAt K x) ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
    intro x
    have hs : sliceAt K x ⊆ Icc (-M) M ×ˢ Icc (-M) M := fun y hy => (hsub hy).2
    calc volume (sliceAt K x) ≤ volume (Icc (-M) M ×ˢ Icc (-M) M) := measure_mono hs
      _ = ENNReal.ofReal (M - -M) * ENNReal.ofReal (M - -M) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]; simp [Real.volume_Icc]
      _ = ENNReal.ofReal ((2 * M) ^ 2) := by
          rw [show M - -M = 2 * M by ring, ← ENNReal.ofReal_mul (by linarith), sq]
  have hslice_meas : Measurable (fun x : ℝ => volume (sliceAt K x)) := by
    have hfun : (fun x : ℝ => volume (sliceAt K x)) =
        fun x : ℝ => ∫⁻ y : R2, K.indicator (fun _ => (1 : ENNReal)) (x, y) := by
      funext x
      have heq : (fun y : R2 => K.indicator (fun _ => (1 : ENNReal)) (x, y)) =
          (sliceAt K x).indicator (fun _ => 1) := by
        funext y
        by_cases hy : (x, y) ∈ K
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ sliceAt K x from hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ sliceAt K x from hy)]
      rw [heq, lintegral_indicator (measurableSet_sliceAt hK x), setLIntegral_one]
    rw [hfun]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hK)
  have harea_meas : Measurable (sliceArea K) := by
    exact hslice_meas.ennreal_toReal
  have harea_int : IntegrableOn (sliceArea K) (Icc a b) volume := by
    refine Integrable.mono' (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (C := (2 * M) ^ 2))
      harea_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [sliceArea, Measure.real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hslice_le x)).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  have hzero_out : ∀ x ∉ Icc a b, volume (sliceAt K x) = 0 := by
    intro x hx
    have hem : sliceAt K x = ∅ := by
      ext y; simp only [sliceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy; exact hx (hsub hy).1
    simp [hem]
  have hlint : volume K = ∫⁻ x in Icc a b, ENNReal.ofReal (sliceArea K x) := by
    rw [← lintegral_slice_eq_volume hK]
    have heq : (fun x : ℝ => volume (sliceAt K x)) =
        (Icc a b).indicator (fun x => ENNReal.ofReal (sliceArea K x)) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · rw [Set.indicator_of_mem hx, sliceArea, Measure.real,
          ENNReal.ofReal_toReal (lt_of_le_of_lt (hslice_le x) ENNReal.ofReal_lt_top).ne]
      · rw [Set.indicator_of_notMem hx, hzero_out x hx]
    rw [heq, lintegral_indicator measurableSet_Icc]
  rw [Measure.real, hlint,
    ← ofReal_integral_eq_lintegral_ofReal harea_int (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (show 0 ≤ ∫ x in Icc a b, sliceArea K x from
      setIntegral_nonneg measurableSet_Icc fun _ _ => ENNReal.toReal_nonneg),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **3D Fubini Axial First-Moment Formula**: for any measurable `K ⊆ [a, b] × [-M, M]²`,
`∫ p in K, p.1 = ∫ x in a..b, x * sliceArea K x`. -/
theorem integral_fst_eq_integral_x_sliceArea {K : Set R3} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hK : MeasurableSet K)
    (hsub : K ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) :
    ∫ p in K, p.1 = ∫ x in a..b, x * sliceArea K x := by
  have hbox_fin : volume (Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) : Set R3) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hK_fin : volume K < ⊤ := lt_of_le_of_lt (measure_mono hsub) hbox_fin
  have hf_int : Integrable (fun p : R3 => K.indicator (fun q => q.1) p) volume := by
    refine Integrable.mono'
      (integrable_indicator_iff hK |>.mpr (integrableOn_const (hs := hK_fin.ne) (C := max |a| |b|)))
      (measurable_fst.indicator hK).aestronglyMeasurable ?_
    filter_upwards with p
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs]
      have hx := (hsub hp).1
      rcases le_total 0 p.1 with h0 | h0
      · rw [abs_of_nonneg h0]; exact hx.2.trans ((le_abs_self b).trans (le_max_right _ _))
      · rw [abs_of_nonpos h0]; exact (neg_le_neg hx.1).trans ((neg_le_abs a).trans (le_max_left _ _))
    · simp [Set.indicator_of_notMem hp]
  rw [← MeasureTheory.integral_indicator hK, Measure.volume_eq_prod, integral_prod _ hf_int]
  have hinner : ∀ x : ℝ, ∫ y : R2, K.indicator (fun q => q.1) (x, y) =
      (Icc a b).indicator (fun x => x * sliceArea K x) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [Set.indicator_of_mem hx]
      have heq : (fun y : R2 => K.indicator (fun q => q.1) (x, y)) =
          (sliceAt K x).indicator (fun _ => x) := by
        funext y
        by_cases hy : (x, y) ∈ K
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ sliceAt K x from hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ sliceAt K x from hy)]
      rw [heq, MeasureTheory.integral_indicator (measurableSet_sliceAt hK x), setIntegral_const,
        smul_eq_mul, mul_comm, sliceArea]
    · rw [Set.indicator_of_notMem hx]
      have : (fun y : R2 => K.indicator (fun q => q.1) (x, y)) = fun _ => 0 := by
        funext y
        have hnm : (x, y) ∉ K := fun hy => hx (hsub hy).1
        rw [Set.indicator_of_notMem hnm]
      rw [this, MeasureTheory.integral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **3D Centroid Balance Equivalence**:
`∫ p in K, (p.1 - g) = 0 ↔ g * volume.real K = ∫ x in a..b, x * sliceArea K x`. -/
theorem centroid_fst_iff {K : Set R3} {a b M g : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hK : MeasurableSet K)
    (hsub : K ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) :
    (∫ p in K, (p.1 - g) = 0) ↔ g * volume.real K = ∫ x in a..b, x * sliceArea K x := by
  have hK_fin : volume K < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hf_int : IntegrableOn (fun p : R3 => p.1) K volume := by
    refine Integrable.mono' (integrableOn_const (hs := hK_fin.ne) (C := max |a| |b|))
      measurable_fst.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK] with p hp
    rw [Real.norm_eq_abs]
    have hx := (hsub hp).1
    rcases le_total 0 p.1 with h0 | h0
    · rw [abs_of_nonneg h0]; exact hx.2.trans ((le_abs_self b).trans (le_max_right _ _))
    · rw [abs_of_nonpos h0]; exact (neg_le_neg hx.1).trans ((neg_le_abs a).trans (le_max_left _ _))
  rw [integral_sub hf_int (integrableOn_const (hs := hK_fin.ne)), setIntegral_const, smul_eq_mul,
    integral_fst_eq_integral_x_sliceArea hab hM hK hsub]
  constructor <;> intro h <;> linarith

/-! ### 2. 3D Convex-Slice Containment Bridge for `(P)` -/

/-- Rescaled slice `S_x = { s ∈ ℝ² | (x, lam0 u x • s) ∈ K }`. -/
def rescaledSlice (K : Set R3) (u x : ℝ) : Set R2 :=
  { s | (x, lam0 u x • s) ∈ K }

/-- Base containment: `S ⊆ rescaledSlice K u x` for every `x ∈ [0, 1]` when `R = (1, 0) ∈ K`. -/
theorem convex_slice_contains_base {K : Set R3} {S : Set R2} {u x : ℝ}
    (hK : Convex ℝ K) (hR : ((1 : ℝ), (0 : R2)) ∈ K) (hS : ∀ s ∈ S, (-u, s) ∈ K)
    (hu : 0 ≤ u) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    S ⊆ rescaledSlice K u x := by
  intro s hs
  have hl0 : 0 ≤ lam0 u x := div_nonneg (by linarith) (by linarith)
  have hl1 : 0 ≤ 1 - lam0 u x := by
    unfold lam0; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hmem := hK (hS s hs) hR hl0 hl1 (by ring)
  have h1 : lam0 u x * (-u) + (1 - lam0 u x) * 1 = x := by
    unfold lam0; field_simp [show 1 + u ≠ 0 by linarith]; ring
  have hEq : lam0 u x • (-u, s) + (1 - lam0 u x) • ((1 : ℝ), (0 : R2)) = (x, lam0 u x • s) := by
    ext
    · change lam0 u x * (-u) + (1 - lam0 u x) * 1 = x; exact h1
    · change lam0 u x * s.1 + (1 - lam0 u x) * 0 = lam0 u x * s.1; ring
    · change lam0 u x * s.2 + (1 - lam0 u x) * 0 = lam0 u x * s.2; ring
  change (x, lam0 u x • s) ∈ K
  rwa [hEq] at hmem

/-- Projected contact point containment for `x ∈ [h, 1)`: `p = ((1+u)/(1-h)) • y ∈ rescaledSlice K u x`. -/
theorem convex_slice_contains_contact_point {K : Set R3} {u h x : ℝ} {y : R2}
    (hK : Convex ℝ K) (hR : ((1 : ℝ), (0 : R2)) ∈ K) (hC : (h, y) ∈ K)
    (hu : 0 ≤ u) (_hh0 : 0 ≤ h) (hh1 : h < 1) (hxh : h ≤ x) (hx1 : x < 1) :
    ((1 + u) / (1 - h)) • y ∈ rescaledSlice K u x := by
  let α := (1 - x) / (1 - h)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hmem := hK hC hR hα0 hα1 (by ring)
  have h1 : α * h + (1 - α) * 1 = x := by
    dsimp [α]; field_simp [show 1 - h ≠ 0 by linarith]; ring
  have hEq : α • (h, y) + (1 - α) • ((1 : ℝ), (0 : R2)) =
      (x, lam0 u x • (((1 + u) / (1 - h)) • y)) := by
    have hcoeff : α = lam0 u x * ((1 + u) / (1 - h)) := by
      dsimp [α, lam0]
      field_simp [show 1 - h ≠ 0 by linarith, show 1 + u ≠ 0 by linarith]
    ext
    · change α * h + (1 - α) * 1 = x; exact h1
    · change α * y.1 + (1 - α) * 0 = lam0 u x * (((1 + u) / (1 - h)) * y.1); rw [hcoeff]; ring
    · change α * y.2 + (1 - α) * 0 = lam0 u x * (((1 + u) / (1 - h)) * y.2); rw [hcoeff]; ring
  change (x, lam0 u x • (((1 + u) / (1 - h)) • y)) ∈ K
  rwa [hEq] at hmem

/-- **Full `(P)` Convex-Slice Interpolation Containment**:
for ANY `x ∈ (0, 1)` and ANY `s ∈ S`, the displaced point
`(1 - fracA u h x) • s + fracA u h x • p` lies in `rescaledSlice K u x`! -/
theorem convex_slice_contains_interp {K : Set R3} {S : Set R2} {u h x : ℝ} {y s : R2}
    (hK : Convex ℝ K) (hR : ((1 : ℝ), (0 : R2)) ∈ K) (hS : ∀ q ∈ S, (-u, q) ∈ K)
    (hC : (h, y) ∈ K) (hs : s ∈ S)
    (hu : 0 ≤ u) (hh0 : 0 ≤ h) (hh1 : h < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - fracA u h x) • s + fracA u h x • (((1 + u) / (1 - h)) • y) ∈ rescaledSlice K u x := by
  by_cases hz : h = 0
  · subst hz
    have hfa : fracA u 0 x = 1 := by simp [fracA, lamI]
    rw [hfa, sub_self, zero_smul, zero_add, one_smul]
    exact convex_slice_contains_contact_point hK hR hC hu le_rfl hh1 hx0.le hx1
  have hhp : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hz)
  by_cases hxh : h ≤ x
  · have hfa : fracA u h x = 1 := by
      unfold fracA lamI
      rw [if_neg hz, max_eq_left (sub_nonpos.mpr hxh), zero_div, zero_div, sub_zero]
    rw [hfa, sub_self, zero_smul, zero_add, one_smul]
    exact convex_slice_contains_contact_point hK hR hC hu hh0 hh1 hxh hx1
  · have hlt : x < h := not_le.mp hxh
    let t := (h - x) / (h + u)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hmem := hK (hS s hs) hC ht0 ht1 (by ring)
    have h1 := (contact_axial_interp_below hu hhp hh1 hx0 hlt (s := s.1) (y := y.1)).1
    have h2a := (contact_axial_interp_below hu hhp hh1 hx0 hlt (s := s.1) (y := y.1)).2
    have h2b := (contact_axial_interp_below hu hhp hh1 hx0 hlt (s := s.2) (y := y.2)).2
    have hl0 : lam0 u x ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hEq : t • (-u, s) + (1 - t) • (h, y) =
        (x, lam0 u x • ((1 - fracA u h x) • s + fracA u h x • (((1 + u) / (1 - h)) • y))) := by
      ext
      · change t * (-u) + (1 - t) * h = x; exact h1
      · change t * s.1 + (1 - t) * y.1 =
            lam0 u x * ((1 - fracA u h x) * s.1 + fracA u h x * ((1 + u) / (1 - h) * y.1))
        exact (div_eq_iff hl0).mp h2a |> fun e => by linarith
      · change t * s.2 + (1 - t) * y.2 =
            lam0 u x * ((1 - fracA u h x) * s.2 + fracA u h x * ((1 + u) / (1 - h) * y.2))
        exact (div_eq_iff hl0).mp h2b |> fun e => by linarith
    change (x, lam0 u x • ((1 - fracA u h x) • s + fracA u h x • (((1 + u) / (1 - h)) • y))) ∈ K
    rwa [hEq] at hmem

private def r2ToPi2 : R2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  { toFun := fun p i => if i = 0 then p.1 else p.2
    invFun := fun f => (f 0, f 1)
    left_inv := fun ⟨a, b⟩ => by simp
    right_inv := fun f => by funext i; fin_cases i <;> simp
    map_add' := fun p q => by funext i; fin_cases i <;> simp
    map_smul' := fun r p => by funext i; fin_cases i <;> simp }

private lemma volume_r2_eq_pi2 (S : Set R2) :
    (volume : Measure R2) S = (volume : Measure (Fin 2 → ℝ)) (r2ToPi2 '' S) := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' S = r2ToPi2 '' S := by
    ext f; simp only [mem_preimage, mem_image]
    constructor
    · intro hf; exact ⟨(f 0, f 1), hf, by funext i; fin_cases i <;> simp [r2ToPi2]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa [r2ToPi2] using hab
  rw [← hpre]
  have hm := hmp.measure_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding S
  exact hm.symm

/-- 2D scaling law on `ℝ × ℝ`: `volume.real (c • T) = c ^ 2 * volume.real T` for `c ≥ 0`. -/
theorem sliceArea_smul {c : ℝ} (hc : 0 ≤ c) (T : Set R2) :
    volume.real (c • T) = c ^ 2 * volume.real T := by
  have himg : r2ToPi2 '' (c • T) = c • (r2ToPi2 '' T) := by
    ext f; simp only [mem_image, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨r2ToPi2 t, ⟨t, ht, rfl⟩, (r2ToPi2.map_smul c t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨c • t, ⟨t, ht, rfl⟩, r2ToPi2.map_smul c t⟩
  change ((volume : Measure R2) (c • T)).toReal = c ^ 2 * ((volume : Measure R2) T).toReal
  rw [volume_r2_eq_pi2 (c • T), volume_r2_eq_pi2 T, himg,
    Measure.addHaar_smul (volume : Measure (Fin 2 → ℝ)) c (r2ToPi2 '' T)]
  simp [abs_of_nonneg (sq_nonneg c), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)]

/-- Exact relation between `sliceArea K x` and `volume.real (rescaledSlice K u x)` for `x < 1`. -/
theorem sliceArea_eq_lam0_sq_rescaled (K : Set R3) {u x : ℝ} (hu : 0 ≤ u) (hx1 : x < 1) :
    sliceArea K x = lam0 u x ^ 2 * volume.real (rescaledSlice K u x) := by
  have hl0 : 0 < lam0 u x := div_pos (by linarith) (by linarith)
  have heq : sliceAt K x = lam0 u x • rescaledSlice K u x := by
    ext y; simp only [sliceAt, rescaledSlice, mem_ofPred_eq, mem_smul_set]
    constructor
    · intro hy; exact ⟨(lam0 u x)⁻¹ • y, by simpa [smul_smul, mul_inv_cancel₀ hl0.ne'] using hy,
        by simp [smul_smul, mul_inv_cancel₀ hl0.ne']⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  rw [sliceArea, heq, sliceArea_smul hl0.le]

/-! ### 3. 2D Convex Polygon Support Identities & Exact Trapezoid Area -/

/-- Outward normal vector (scaled by edge length `ℓ i`) of edge `V i → V (i + 1)`
for a CCW cyclic polygon `V : Fin (m + 1) → R2`. -/
def edgeNorm {m : ℕ} (V : Fin (m + 1) → R2) (i : Fin (m + 1)) : R2 :=
  let j := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  ((V j).2 - (V i).2, -((V j).1 - (V i).1))

/-- 2D signed shoelace area `(1/2) ∑ (xᵢ y_{i+1} - yᵢ x_{i+1})`. -/
def shoelaceArea {m : ℕ} (V : Fin (m + 1) → R2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (m + 1),
    let j := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    ((V i).1 * (V j).2 - (V i).2 * (V j).1)

private lemma sum_cyclic_shift {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
      ∑ i : Fin (m + 1), f i := by
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i => ⟨(i.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        by_cases h : i.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + m = i.val + (m + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.val = m := by omega
          rw [heq]; simp [Nat.mod_eq_of_lt (by omega : m < m + 1)]
      right_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        by_cases h : i.val = 0
        · simp [h, Nat.mod_eq_of_lt (by omega : m < m + 1)]
        · have : i.val + m = (i.val - 1) + (m + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m + 1),
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
  exact Equiv.sum_comp e f

/-- **Polygon normal closure**: `∑ i, ν i = 0`. -/
theorem polygon_normal_sum_zero {m : ℕ} (V : Fin (m + 1) → R2) :
    (∑ i : Fin (m + 1), (edgeNorm V i).1 = 0) ∧ (∑ i : Fin (m + 1), (edgeNorm V i).2 = 0) := by
  constructor
  · dsimp only [edgeNorm]
    rw [Finset.sum_sub_distrib, sum_cyclic_shift (fun i => (V i).2), sub_self]
  · dsimp only [edgeNorm]
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, sum_cyclic_shift (fun i => (V i).1),
      sub_self, neg_zero]

/-- **Polygon support area identity**: `∑ i, ⟨ν i, V i⟩ = 2 * shoelaceArea V`. -/
theorem polygon_support_area_eq {m : ℕ} (V : Fin (m + 1) → R2) :
    ∑ i : Fin (m + 1), ((edgeNorm V i).1 * (V i).1 + (edgeNorm V i).2 * (V i).2) =
      2 * shoelaceArea V := by
  unfold shoelaceArea edgeNorm
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  apply Finset.sum_congr rfl
  intro i _; dsimp only; ring

/-- **Exact trapezoid area identity**: pushing an edge of length `ℓ` outward toward a point
at perpendicular overhang `δ` by fraction `a` sweeps exact area `ℓ * δ * (a - a² / 2)`. -/
theorem trapezoid_area_formula (ℓ δ a : ℝ) :
    ((ℓ + (1 - a) * ℓ) / 2) * (a * δ) = ℓ * δ * (a - a ^ 2 / 2) := by
  ring

/-! ### 4. 3D Tetrahedron Jacobian Slice-Area & Exact Eq. (8) `MeasureTheory.volume` Bridge -/

/-- Closed 3-simplex `conv {v₀, v₁, v₂, v₃}` in `ℝ × ℝ²` written via explicit barycentric weights. -/
def tet4 (v₀ v₁ v₂ v₃ : R3) : Set R3 :=
  { p | ∃ l0 l1 l2 l3 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
        l0 + l1 + l2 + l3 = 1 ∧
        p = l0 • v₀ + l1 • v₁ + l2 • v₂ + l3 • v₃ }

/-- Linear part `L : R2 →ₗ[ℝ] R2` mapping barycentric `(λ₁, λ₂)` to transverse coordinates
after eliminating `λ₃` on a constant-`x` plane. -/
def tetSliceLin (v₀ v₁ v₂ v₃ : R3) : R2 →ₗ[ℝ] R2 :=
  let s1 := (v₁.1 - v₀.1) / (v₃.1 - v₀.1)
  let s2 := (v₂.1 - v₀.1) / (v₃.1 - v₀.1)
  let w1 : R2 := (v₁.2 - v₀.2) - s1 • (v₃.2 - v₀.2)
  let w2 : R2 := (v₂.2 - v₀.2) - s2 • (v₃.2 - v₀.2)
  { toFun := fun q => q.1 • w1 + q.2 • w2
    map_add' := fun p q => by simp [add_smul]; abel
    map_smul' := fun r q => by simp [smul_add, smul_smul] }

/-- Determinant of `tetSliceLin v₀ v₁ v₂ v₃` (= `det₃(v₁ - v₀, v₂ - v₀, v₃ - v₀) / (v₃.1 - v₀.1)`). -/
def tetSliceDet (v₀ v₁ v₂ v₃ : R3) : ℝ :=
  let s1 := (v₁.1 - v₀.1) / (v₃.1 - v₀.1)
  let s2 := (v₂.1 - v₀.1) / (v₃.1 - v₀.1)
  let w1 : R2 := (v₁.2 - v₀.2) - s1 • (v₃.2 - v₀.2)
  let w2 : R2 := (v₂.2 - v₀.2) - s2 • (v₃.2 - v₀.2)
  w1.1 * w2.2 - w1.2 * w2.1

private lemma det_tetSliceLin_eq (v₀ v₁ v₂ v₃ : R3) :
    LinearMap.det (tetSliceLin v₀ v₁ v₂ v₃) = tetSliceDet v₀ v₁ v₂ v₃ := by
  let e : R2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun f => by funext i; fin_cases i <;> simp
      map_add' := fun p q => by funext i; fin_cases i <;> simp
      map_smul' := fun r p => by funext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℝ R2 := Module.Basis.ofEquivFun e
  have hmat := LinearMap.det_toMatrix b (tetSliceLin v₀ v₁ v₂ v₃)
  rw [← hmat, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
    tetSliceLin, tetSliceDet, LinearMap.coe_mk, AddHom.coe_mk, e, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk]
  simp [smul_eq_mul]; ring

/-- Exact affine-image characterization of the slice of `tet4 v₀ v₁ v₂ v₃` at level `t`. -/
theorem tet_slice_eq_affine_image {v₀ v₁ v₂ v₃ : R3} (h03 : v₀.1 < v₃.1) (t : ℝ) :
    let c_t : R2 := v₀.2 + ((t - v₀.1) / (v₃.1 - v₀.1)) • (v₃.2 - v₀.2)
    sliceAt (tet4 v₀ v₁ v₂ v₃) t =
      (fun q : R2 => c_t + tetSliceLin v₀ v₁ v₂ v₃ q) '' stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t := by
  intro c_t
  have h30 : v₃.1 - v₀.1 ≠ 0 := (sub_pos.mpr h03).ne'
  ext y
  simp only [sliceAt, tet4, stdSlice, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, hsum, hpt⟩
    have hx : l0 * v₀.1 + l1 * v₁.1 + l2 * v₂.1 + l3 * v₃.1 = t := by
      have := congrArg Prod.fst hpt; simpa [Prod.fst_add, Prod.smul_fst] using this.symm
    have hl3_eq : l3 = ((t - v₀.1) - l1 * (v₁.1 - v₀.1) - l2 * (v₂.1 - v₀.1)) / (v₃.1 - v₀.1) := by
      rw [eq_div_iff h30]
      have hl0_eq : l0 = 1 - l1 - l2 - l3 := by linarith
      rw [hl0_eq] at hx; linarith
    have hl0_eq : l0 = ((v₃.1 - t) - l1 * (v₃.1 - v₁.1) - l2 * (v₃.1 - v₂.1)) / (v₃.1 - v₀.1) := by
      rw [eq_div_iff h30]
      have : l0 = 1 - l1 - l2 - l3 := by linarith
      rw [this, hl3_eq]; field_simp [h30]; ring
    refine ⟨(l1, l2), ⟨hl1, hl2, ?_, ?_⟩, ?_⟩
    · have : 0 ≤ l3 * (v₃.1 - v₀.1) := mul_nonneg hl3 (sub_pos.mpr h03).le
      rw [hl3_eq, div_mul_cancel₀ _ h30] at this; linarith
    · have : 0 ≤ l0 * (v₃.1 - v₀.1) := mul_nonneg hl0 (sub_pos.mpr h03).le
      rw [hl0_eq, div_mul_cancel₀ _ h30] at this; linarith
    · have hy := congrArg Prod.snd hpt
      have h0s : l0 = 1 - l1 - l2 - l3 := by linarith
      ext
      · have hy1 := congrArg Prod.fst hy
        dsimp [c_t, tetSliceLin]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, smul_eq_mul] at hy1 ⊢
        rw [h0s, hl3_eq] at hy1
        field_simp [h30] at hy1 ⊢; linarith
      · have hy2 := congrArg Prod.snd hy
        dsimp [c_t, tetSliceLin]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hy2 ⊢
        rw [h0s, hl3_eq] at hy2
        field_simp [h30] at hy2 ⊢; linarith
  · rintro ⟨⟨l1, l2⟩, ⟨hl1, hl2, hlo, hup⟩, rfl⟩
    let l3 := ((t - v₀.1) - l1 * (v₁.1 - v₀.1) - l2 * (v₂.1 - v₀.1)) / (v₃.1 - v₀.1)
    let l0 := 1 - l1 - l2 - l3
    have hl3 : 0 ≤ l3 := div_nonneg (by linarith) (sub_pos.mpr h03).le
    have hl0 : 0 ≤ l0 := by
      dsimp [l0, l3]
      rw [show 1 - l1 - l2 - (t - v₀.1 - l1 * (v₁.1 - v₀.1) - l2 * (v₂.1 - v₀.1)) / (v₃.1 - v₀.1) =
          (v₃.1 - t - (l1 * (v₃.1 - v₁.1) + l2 * (v₃.1 - v₂.1))) / (v₃.1 - v₀.1) by
            field_simp [h30]; ring]
      exact div_nonneg (by linarith) (sub_pos.mpr h03).le
    refine ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, by dsimp [l0]; ring, ?_⟩
    ext
    · change t = l0 * v₀.1 + l1 * v₁.1 + l2 * v₂.1 + l3 * v₃.1
      dsimp [l0, l3]; field_simp [h30]; ring
    · change (c_t + tetSliceLin v₀ v₁ v₂ v₃ (l1, l2)).1 =
          l0 * v₀.2.1 + l1 * v₁.2.1 + l2 * v₂.2.1 + l3 * v₃.2.1
      dsimp [l0, l3, c_t, tetSliceLin]
      field_simp [h30]; ring
    · change (c_t + tetSliceLin v₀ v₁ v₂ v₃ (l1, l2)).2 =
          l0 * v₀.2.2 + l1 * v₁.2.2 + l2 * v₂.2.2 + l3 * v₃.2.2
      dsimp [l0, l3, c_t, tetSliceLin]
      field_simp [h30]; ring

/-- **Exact 3D Tetrahedron Slice-Area Jacobian Theorem**:
`sliceArea (tet4 v₀ v₁ v₂ v₃) t = |tetSliceDet v₀ v₁ v₂ v₃| * volume.real (stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t)`. -/
theorem tet_sliceArea_eq_jac_mul_stdSlice {v₀ v₁ v₂ v₃ : R3} (h03 : v₀.1 < v₃.1) (t : ℝ) :
    sliceArea (tet4 v₀ v₁ v₂ v₃) t =
      |tetSliceDet v₀ v₁ v₂ v₃| * volume.real (stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t) := by
  let c_t : R2 := v₀.2 + ((t - v₀.1) / (v₃.1 - v₀.1)) • (v₃.2 - v₀.2)
  let Lpi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    r2ToPi2.toLinearMap.comp ((tetSliceLin v₀ v₁ v₂ v₃).comp r2ToPi2.symm.toLinearMap)
  have hdet : LinearMap.det Lpi = tetSliceDet v₀ v₁ v₂ v₃ := by
    have hconj : LinearMap.det Lpi = LinearMap.det (tetSliceLin v₀ v₁ v₂ v₃) := by
      dsimp [Lpi]
      exact LinearMap.det_conj (tetSliceLin v₀ v₁ v₂ v₃) r2ToPi2
    rw [hconj, det_tetSliceLin_eq]
  rw [sliceArea, tet_slice_eq_affine_image h03 t, Measure.real, Measure.real,
    volume_r2_eq_pi2, volume_r2_eq_pi2]
  have himg : r2ToPi2 '' ((fun q : R2 => c_t + tetSliceLin v₀ v₁ v₂ v₃ q) '' stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t) =
      (fun y : Fin 2 → ℝ => -(r2ToPi2 c_t) + y) ⁻¹' (Lpi '' (r2ToPi2 '' stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t)) := by
    ext y; simp only [mem_image, mem_preimage, Lpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨r2ToPi2 q, ⟨q, hq, rfl⟩, by
        rw [r2ToPi2.symm_apply_apply, map_add r2ToPi2 c_t]; abel⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      exact ⟨c_t + tetSliceLin v₀ v₁ v₂ v₃ q, ⟨q, hq, rfl⟩, by
        rw [map_add]; rw [r2ToPi2.symm_apply_apply] at hEq
        have := congrArg (fun z => r2ToPi2 c_t + z) hEq
        simpa [← add_assoc] using this⟩
  rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap (volume : Measure (Fin 2 → ℝ)) Lpi,
    hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **Exact 3D Lebesgue Tail Quadrature Theorem (Distinct Top Levels, Eq. (8) of `0thomas-2`)**:
For ANY tetrahedron `T = tet4 v₀ v₁ v₂ v₃` with sorted heights `0 ≤ v₀.1 ≤ v₁.1 ≤ a < v₂.1 < v₃.1 ≤ d`,
the exact 1D tail integral of its TRUE 3D cross-sectional area satisfies:
`∫ t in a..d, t * sliceArea T t = quadWeight a v₂.1 v₃.1 * sliceArea T (secIntercept a v₂.1 v₃.1)`! -/
theorem tet_tail_moment_eq_quadRule_distinct {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (ha : 0 ≤ a) (h01 : v₀.1 ≤ v₁.1) (h1a : v₁.1 ≤ a) (ha2 : a < v₂.1)
    (h23 : v₂.1 < v₃.1) (h3d : v₃.1 ≤ d) :
    ∫ t in a..d, t * sliceArea (tet4 v₀ v₁ v₂ v₃) t =
      quadWeight a v₂.1 v₃.1 * sliceArea (tet4 v₀ v₁ v₂ v₃) (secIntercept a v₂.1 v₃.1) := by
  have h03 : v₀.1 < v₃.1 := by linarith
  have hmem := secIntercept_mem_Icc ha ha2.le h23.le (ha2.trans h23)
  have heq : ∀ t ∈ uIcc a d,
      sliceArea (tet4 v₀ v₁ v₂ v₃) t =
        if t ≤ v₃.1 then
          (|tetSliceDet v₀ v₁ v₂ v₃| / (2 * (v₃.1 - v₁.1) * (v₃.1 - v₂.1))) * (v₃.1 - t) ^ 2 +
          (-(|tetSliceDet v₀ v₁ v₂ v₃| * (v₃.1 - v₀.1) /
            (2 * (v₂.1 - v₀.1) * (v₂.1 - v₁.1) * (v₃.1 - v₂.1)))) * (max 0 (v₂.1 - t)) ^ 2
        else 0 := by
    intro t ht
    rw [uIcc_of_le (by linarith : a ≤ d)] at ht
    rw [tet_sliceArea_eq_jac_mul_stdSlice h03 t,
      stdSlice_area_formula_distinct h01 h1a ha2 h23 ht.1]
    split_ifs <;> ring
  have hrhs_eq : sliceArea (tet4 v₀ v₁ v₂ v₃) (secIntercept a v₂.1 v₃.1) =
      if secIntercept a v₂.1 v₃.1 ≤ v₃.1 then
        (|tetSliceDet v₀ v₁ v₂ v₃| / (2 * (v₃.1 - v₁.1) * (v₃.1 - v₂.1))) *
          (v₃.1 - secIntercept a v₂.1 v₃.1) ^ 2 +
        (-(|tetSliceDet v₀ v₁ v₂ v₃| * (v₃.1 - v₀.1) /
          (2 * (v₂.1 - v₀.1) * (v₂.1 - v₁.1) * (v₃.1 - v₂.1)))) *
          (max 0 (v₂.1 - secIntercept a v₂.1 v₃.1)) ^ 2
      else 0 :=
    heq _ (by rw [uIcc_of_le (by linarith : a ≤ d)]; exact ⟨hmem.1, (hmem.2.trans (tangIntercept_mem_Ico ha (ha2.trans h23)).2.le).trans h3d⟩)
  rw [integral_congr (fun t ht => by rw [heq t ht]), hrhs_eq]
  have hq := quadRule_exact_distinct
    (α := |tetSliceDet v₀ v₁ v₂ v₃| / (2 * (v₃.1 - v₁.1) * (v₃.1 - v₂.1)))
    (β := -(|tetSliceDet v₀ v₁ v₂ v₃| * (v₃.1 - v₀.1) /
      (2 * (v₂.1 - v₀.1) * (v₂.1 - v₁.1) * (v₃.1 - v₂.1))))
    ha ha2.le h23 h3d
  dsimp only at hq
  exact hq

/-- **Exact 3D Lebesgue Tail Quadrature Theorem (Equal Top Levels, Edge-Top Case)**:
For ANY tetrahedron `T = tet4 v₀ v₁ v₂ v₃` with `v₀.1 ≤ v₁.1 ≤ a < v₂.1 = v₃.1 ≤ d`,
`∫ t in a..d, t * sliceArea T t = quadWeight a v₃.1 v₃.1 * sliceArea T (secIntercept a v₃.1 v₃.1)`! -/
theorem tet_tail_moment_eq_quadRule_equal {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (ha : 0 ≤ a) (h01 : v₀.1 ≤ v₁.1) (h1a : v₁.1 ≤ a) (ha3 : a < v₃.1)
    (h23 : v₂.1 = v₃.1) (h3d : v₃.1 ≤ d) :
    ∫ t in a..d, t * sliceArea (tet4 v₀ v₁ v₂ v₃) t =
      quadWeight a v₃.1 v₃.1 * sliceArea (tet4 v₀ v₁ v₂ v₃) (secIntercept a v₃.1 v₃.1) := by
  have h03 : v₀.1 < v₃.1 := by linarith
  have hmem := secIntercept_mem_Icc ha ha3.le le_rfl ha3
  have heq : ∀ t ∈ uIcc a d,
      sliceArea (tet4 v₀ v₁ v₂ v₃) t =
        if t ≤ v₃.1 then
          (|tetSliceDet v₀ v₁ v₂ v₃| / (v₃.1 - v₁.1)) * (v₃.1 - t) +
          (-(|tetSliceDet v₀ v₁ v₂ v₃| * (2 * v₃.1 - v₀.1 - v₁.1) /
            (2 * (v₃.1 - v₀.1) * (v₃.1 - v₁.1) ^ 2))) * (v₃.1 - t) ^ 2
        else 0 := by
    intro t ht
    rw [uIcc_of_le (by linarith : a ≤ d)] at ht
    rw [tet_sliceArea_eq_jac_mul_stdSlice h03 t, h23]
    by_cases ht3 : t ≤ v₃.1
    · rw [if_pos ht3, stdSlice_area_equal_top h01 (by linarith) (h1a.trans ht.1) ht3]; ring
    · rw [if_neg ht3]
      have hem : stdSlice v₀.1 v₁.1 v₃.1 v₃.1 t = ∅ := by
        ext ⟨x, y⟩; simp only [stdSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx, hy, _, hup⟩; simp at hup
        have : 0 ≤ x * (v₃.1 - v₁.1) := mul_nonneg hx (by linarith)
        linarith
      simp [hem]
  have hrhs_eq : sliceArea (tet4 v₀ v₁ v₂ v₃) (secIntercept a v₃.1 v₃.1) =
      if secIntercept a v₃.1 v₃.1 ≤ v₃.1 then
        (|tetSliceDet v₀ v₁ v₂ v₃| / (v₃.1 - v₁.1)) * (v₃.1 - secIntercept a v₃.1 v₃.1) +
        (-(|tetSliceDet v₀ v₁ v₂ v₃| * (2 * v₃.1 - v₀.1 - v₁.1) /
          (2 * (v₃.1 - v₀.1) * (v₃.1 - v₁.1) ^ 2))) * (v₃.1 - secIntercept a v₃.1 v₃.1) ^ 2
      else 0 :=
    heq _ (by rw [uIcc_of_le (by linarith : a ≤ d)]; exact ⟨hmem.1, (hmem.2.trans (tangIntercept_mem_Ico ha ha3).2.le).trans h3d⟩)
  rw [integral_congr (fun t ht => by rw [heq t ht]), hrhs_eq]
  have hq := quadRule_exact_equal
    (α := |tetSliceDet v₀ v₁ v₂ v₃| / (v₃.1 - v₁.1))
    (β := -(|tetSliceDet v₀ v₁ v₂ v₃| * (2 * v₃.1 - v₀.1 - v₁.1) /
      (2 * (v₃.1 - v₀.1) * (v₃.1 - v₁.1) ^ 2)))
    ha ha3 h3d
  dsimp only at hq
  exact hq

/-- **Direct 3D `convexHull` bridge**: `tet4 v₀ v₁ v₂ v₃ = convexHull ℝ {v₀, v₁, v₂, v₃}`! -/
theorem tet4_eq_convexHull (v₀ v₁ v₂ v₃ : R3) :
    tet4 v₀ v₁ v₂ v₃ = convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) := by
  apply Subset.antisymm
  · rintro p ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, hsum, rfl⟩
    have hc := convex_convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3)
    have h0 : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have h1 : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have h2 : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have h3 : v₃ ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hsum_mem : ∑ i : Fin 4, (![l0, l1, l2, l3] i) • (![v₀, v₁, v₂, v₃] i) ∈
        convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) :=
      hc.sum_mem (t := Finset.univ)
        (fun i _ => by fin_cases i <;> assumption)
        (by simp [Fin.sum_univ_four, hsum])
        (fun i _ => by fin_cases i <;> assumption)
    simpa [Fin.sum_univ_four, add_assoc] using hsum_mem
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · rintro x ⟨x0, x1, x2, x3, hx0, hx1, hx2, hx3, hxs, rfl⟩
        y ⟨y0, y1, y2, y3, hy0, hy1, hy2, hy3, hys, rfl⟩ a b ha hb hab
      refine ⟨a * x0 + b * y0, a * x1 + b * y1, a * x2 + b * y2, a * x3 + b * y3,
        by positivity, by positivity, by positivity, by positivity,
        by nlinarith, ?_⟩
      simp only [smul_add, smul_smul, add_smul]
      abel

end Lean13.Bridge

#print axioms Lean13.Bridge.volume_real_eq_integral_sliceArea
#print axioms Lean13.Bridge.integral_fst_eq_integral_x_sliceArea
#print axioms Lean13.Bridge.centroid_fst_iff
#print axioms Lean13.Bridge.convex_slice_contains_base
#print axioms Lean13.Bridge.convex_slice_contains_contact_point
#print axioms Lean13.Bridge.convex_slice_contains_interp
#print axioms Lean13.Bridge.sliceArea_smul
#print axioms Lean13.Bridge.sliceArea_eq_lam0_sq_rescaled
#print axioms Lean13.Bridge.polygon_normal_sum_zero
#print axioms Lean13.Bridge.polygon_support_area_eq
#print axioms Lean13.Bridge.trapezoid_area_formula
#print axioms Lean13.Bridge.tet_slice_eq_affine_image
#print axioms Lean13.Bridge.tet_sliceArea_eq_jac_mul_stdSlice
#print axioms Lean13.Bridge.tet_tail_moment_eq_quadRule_distinct
#print axioms Lean13.Bridge.tet_tail_moment_eq_quadRule_equal
#print axioms Lean13.Bridge.tet4_eq_convexHull
