import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
import TailQuadrature
import PolyhedronBridge
import FullPolyhedronQuad

/-!
# Complete End-to-End 3D `convexHull ℝ V` Eq. (8) Quadrature (`FullPolyhedronQuadExt.lean`)

Completes the zero-triangulation 3D `MeasureTheory.volume` Eq. (8) suite started in
`FullPolyhedronQuad.lean`:

1. **`convexHull_tail_volume_moment_one_vertex`**:
   Exact 3D Lebesgue set-integral `∫ p in convexHull ℝ V ∩ {p | a ≤ p.1}, p.1 =
   quadWeight a a P.1 * sliceArea (convexHull ℝ V) a` when `P ∈ V` and all other `v.1 ≤ a`.
2. **`volume_real_minkowski_seg_horz`**:
   For ANY nonempty compact convex `B ⊆ ℝ²` and `r ≥ 0`,
   `volume.real (B + seg (0, 0) (r, 0)) = volume.real B + r * (sSup (snd '' B) - sInf (snd '' B))`.
3. **`convexHull_tail_quadRule_equal`** & **`convexHull_tail_volume_moment_equal`**:
   Exact 3D `convexHull ℝ V` Eq. (8) one-point tail quadrature for the **equal-top case**
   `0 ≤ a < Q.1 = P.1 = D ≤ d` (`P ≠ Q`, all other `v.1 ≤ a`, `((V.erase P).erase Q).Nonempty`),
   via orthogonal rotation + Minkowski segment-sum area formula + `TailQuadrature.quadRule_exact_equal`!
-/

noncomputable section
namespace Lean13.FullQuadExt

open Real Set MeasureTheory intervalIntegral
open Lean13.TailQuad Lean13.Bridge Lean13.FullQuad

abbrev R3 := ℝ × (ℝ × ℝ)
abbrev R2 := ℝ × ℝ

/-! ### 1. Exact 3D Lebesgue 1-Vertex Tail Quadrature on `convexHull ℝ V` -/

theorem convexHull_tail_volume_moment_one_vertex (V : Finset R3) {P : R3} {a d : ℝ}
    (hPV : P ∈ V) (hother : ∀ v ∈ V, v ≠ P → v.1 ≤ a)
    (ha : 0 ≤ a) (haD : a < P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ p in K ∩ { p : R3 | a ≤ p.1 }, p.1 = quadWeight a a P.1 * sliceArea K a := by
  intro K
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hKcl : IsClosed K := by
    let S : Set (V → ℝ) := { w | (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1 }
    have hScl : IsClosed S :=
      IsClosed.inter
        (by change IsClosed { w : V → ℝ | ∀ v : V, 0 ≤ w v }
            simpa only [Set.ofPred_forall] using
              isClosed_iInter fun v : V => isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply v))
        (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const)
    have hScomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl
      fun w hw v _ => ⟨hw.1 v, (Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)).trans_eq hw.2⟩
    have himg : K = (fun w : V → ℝ => ∑ v : V, w v • (v : R3)) '' S := by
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
    exact (himg ▸ hScomp.image (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)).isClosed
  have hKmeas : MeasurableSet (K ∩ { p : R3 | a ≤ p.1 }) :=
    hKcl.measurableSet.inter (measurableSet_le measurable_const measurable_fst)
  have hsub : K ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpK, hpa⟩
    refine ⟨⟨hpa, ?_⟩, (hKsub hpK).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpK
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d := Finset.sum_le_sum fun v hv => by
      apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
      by_cases hvP : v = P
      · rw [hvP]; exact hDd
      · exact (hother v hv hvP).trans (haD.le.trans hDd)
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea (by linarith : a ≤ d) hM hKmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d, sliceArea (K ∩ { p : R3 | a ≤ p.1 }) t = sliceArea K t := by
    intro t ht; rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ K ∧ a ≤ t ↔ (t, y) ∈ K
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]
  exact convexHull_tail_quadRule_one_vertex V hPV hother ha haD hDd

/-! ### 2. Minkowski Sum with Horizontal Segment & Orthogonal Area Preservation -/

private def r2Pi : R2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  { toFun := fun p i => match i with | 0 => p.1 | 1 => p.2
    map_add' := fun p q => by funext i; fin_cases i <;> rfl
    map_smul' := fun r p => by funext i; fin_cases i <;> rfl
    invFun := fun f => (f 0, f 1)
    left_inv := fun _ => rfl
    right_inv := fun f => by funext i; fin_cases i <;> rfl }

private lemma vol_r2_eq_pi (S : Set R2) :
    (volume : Measure R2) S = (volume : Measure (Fin 2 → ℝ)) (r2Pi '' S) := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' S = r2Pi '' S := by
    ext f; simp only [mem_preimage, mem_image]
    constructor
    · intro hf; exact ⟨(f 0, f 1), hf, by funext i; fin_cases i <;> simp [r2Pi]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa [r2Pi] using hab
  rw [← hpre]
  exact (hmp.measure_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding S).symm

/-- Exact area scaling of ANY linear map on `ℝ²`: `volume.real (L '' S) = |det L| * volume.real S`. -/
lemma volume_real_linear_image (L : R2 →ₗ[ℝ] R2) (S : Set R2) :
    volume.real (L '' S) = |LinearMap.det L| * volume.real S := by
  let Lpi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    r2Pi.toLinearMap.comp (L.comp r2Pi.symm.toLinearMap)
  have hdet : LinearMap.det Lpi = LinearMap.det L := LinearMap.det_conj L r2Pi
  have himg : r2Pi '' (L '' S) = Lpi '' (r2Pi '' S) := by
    ext y; simp only [mem_image, Lpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r2Pi x, ⟨x, hx, rfl⟩, by simp [r2Pi.symm_apply_apply]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨L x, ⟨x, hx, rfl⟩, by simp [r2Pi.symm_apply_apply]⟩
  rw [Measure.real, Measure.real, vol_r2_eq_pi, vol_r2_eq_pi S, himg,
    Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **Minkowski Sum with a Horizontal Segment**:
for ANY nonempty compact convex `B ⊆ ℝ²` and `r ≥ 0`,
`volume.real { p | ∃ b ∈ B, ∃ θ ∈ Icc 0 1, p = (b.1 + θ * r, b.2) } =
  volume.real B + r * (sSup (Prod.snd '' B) - sInf (Prod.snd '' B))`. -/
theorem volume_real_minkowski_seg_horz {B : Set R2} {r : ℝ}
    (hBne : B.Nonempty) (hBcomp : IsCompact B) (hBconv : Convex ℝ B) (hr : 0 ≤ r) :
    let Br : Set R2 := { p | ∃ b ∈ B, ∃ θ ∈ Icc (0 : ℝ) 1, p = (b.1 + θ * r, b.2) }
    volume.real Br = volume.real B + r * (sSup (Prod.snd '' B) - sInf (Prod.snd '' B)) := by
  intro Br
  let η₀ := sInf (Prod.snd '' B)
  let η₁ := sSup (Prod.snd '' B)
  have hYcomp : IsCompact (Prod.snd '' B) := hBcomp.image continuous_snd
  have hYne : (Prod.snd '' B).Nonempty := hBne.image _
  have hη₀_mem : η₀ ∈ Prod.snd '' B := hYcomp.isClosed.csInf_mem hYne hYcomp.bddBelow
  have hη₁_mem : η₁ ∈ Prod.snd '' B := hYcomp.isClosed.csSup_mem hYne hYcomp.bddAbove
  have hη_le : η₀ ≤ η₁ := csInf_le hYcomp.bddBelow hη₁_mem
  -- Slice `S η := { x | (x, η) ∈ B }` is a nonempty compact interval `[l η, u η]` for every `η ∈ [η₀, η₁]`!
  let S : ℝ → Set ℝ := fun η => { x | (x, η) ∈ B }
  have hS_ne : ∀ η ∈ Icc η₀ η₁, (S η).Nonempty := by
    intro η hη
    obtain ⟨p₀, hp₀, hp₀2⟩ := hη₀_mem
    obtain ⟨p₁, hp₁, hp₁2⟩ := hη₁_mem
    by_cases hEq : η₀ = η₁
    · have : η = η₀ := le_antisymm (hEq ▸ hη.2) hη.1
      exact ⟨p₀.1, by rwa [this, ← hp₀2]⟩
    · have hlt : η₀ < η₁ := lt_of_le_of_ne hη_le hEq
      let α := (η₁ - η) / (η₁ - η₀)
      let β := (η - η₀) / (η₁ - η₀)
      have hα : 0 ≤ α := div_nonneg (by linarith [hη.2]) (by linarith)
      have hβ : 0 ≤ β := div_nonneg (by linarith [hη.1]) (by linarith)
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      refine ⟨α * p₀.1 + β * p₁.1, ?_⟩
      have hm := hBconv hp₀ hp₁ hα hβ hαβ
      have hEqp : α • p₀ + β • p₁ = (α * p₀.1 + β * p₁.1, η) := by
        ext
        · rfl
        · change α * p₀.2 + β * p₁.2 = η; rw [hp₀2, hp₁2]
          dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rwa [hEqp] at hm
  have hS_comp : ∀ η : ℝ, IsCompact (S η) := fun η => by
    obtain ⟨M, hM⟩ := hBcomp.isBounded.subset_closedBall (0 : R2)
    refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset
      (hBcomp.isClosed.preimage (continuous_id.prodMk continuous_const)) ?_
    intro x hx
    have hball := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hx_le : |x| ≤ ‖(x, η)‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (x, η)
    exact abs_le.mp (hx_le.trans hball)
  have hS_eq_Icc : ∀ η ∈ Icc η₀ η₁, S η = Icc (sInf (S η)) (sSup (S η)) := by
    intro η hη
    have hne := hS_ne η hη
    have hcomp := hS_comp η
    apply Subset.antisymm
    · exact fun x hx => ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
    · intro x hx
      have h1 : sInf (S η) ∈ S η := hcomp.isClosed.csInf_mem hne hcomp.bddBelow
      have h2 : sSup (S η) ∈ S η := hcomp.isClosed.csSup_mem hne hcomp.bddAbove
      by_cases hEq : sInf (S η) = sSup (S η)
      · have : x = sInf (S η) := le_antisymm (hEq ▸ hx.2) hx.1
        rwa [this]
      · have hlt : sInf (S η) < sSup (S η) := lt_of_le_of_ne (csInf_le hcomp.bddBelow h2) hEq
        let α := (sSup (S η) - x) / (sSup (S η) - sInf (S η))
        let β := (x - sInf (S η)) / (sSup (S η) - sInf (S η))
        have hα : 0 ≤ α := div_nonneg (by linarith [hx.2]) (by linarith)
        have hβ : 0 ≤ β := div_nonneg (by linarith [hx.1]) (by linarith)
        have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hm := hBconv h1 h2 hα hβ hαβ
        have hEqp : α • (sInf (S η), η) + β • (sSup (S η), η) = (x, η) := by
          ext
          · change α * sInf (S η) + β * sSup (S η) = x
            dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
          · change α * η + β * η = η
            dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
        change (x, η) ∈ B; rwa [hEqp] at hm
  have hS_out : ∀ η ∉ Icc η₀ η₁, S η = ∅ := by
    intro η hη; ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    exact hη ⟨csInf_le hYcomp.bddBelow ⟨(x, η), hx, rfl⟩, le_csSup hYcomp.bddAbove ⟨(x, η), hx, rfl⟩⟩
  -- Horizontal slice of `Br` at `η` is `[sInf (S η), sSup (S η) + r]`!
  let Sr : ℝ → Set ℝ := fun η => { x | (x, η) ∈ Br }
  have hSr_eq : ∀ η ∈ Icc η₀ η₁, Sr η = Icc (sInf (S η)) (sSup (S η) + r) := by
    intro η hη
    have hne := hS_ne η hη
    have hcomp := hS_comp η
    apply Subset.antisymm
    · rintro x ⟨b, hb, θ, hθ, hEq⟩
      have hb2 : b.2 = η := (congrArg Prod.snd hEq).symm
      have hx_eq : x = b.1 + θ * r := congrArg Prod.fst hEq
      have hbS : b.1 ∈ S η := by change (b.1, η) ∈ B; rwa [← hb2]
      refine ⟨?_, ?_⟩
      · linarith [csInf_le hcomp.bddBelow hbS, mul_nonneg hθ.1 hr]
      · linarith [le_csSup hcomp.bddAbove hbS, mul_le_mul_of_nonneg_right hθ.2 hr]
    · intro x hx
      let l := sInf (S η)
      let u := sSup (S η)
      have hl_mem : (l, η) ∈ B := hcomp.isClosed.csInf_mem hne hcomp.bddBelow
      have hu_mem : (u, η) ∈ B := hcomp.isClosed.csSup_mem hne hcomp.bddAbove
      by_cases hxu : x ≤ u
      · exact ⟨(x, η), show (x, η) ∈ B from (hS_eq_Icc η hη).symm.subset ⟨hx.1, hxu⟩,
          0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · have hr_pos : 0 < r := by linarith [hx.2]
        exact ⟨(u, η), hu_mem, (x - u) / r, ⟨div_nonneg (by linarith) hr_pos.le,
          (div_le_one hr_pos).mpr (by linarith [hx.2])⟩, by
            ext; · dsimp; field_simp [hr_pos.ne']; ring
            · rfl⟩
  have hSr_out : ∀ η ∉ Icc η₀ η₁, Sr η = ∅ := by
    intro η hη; ext x; simp only [Sr, Br, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨b, hb, θ, _, hEq⟩
    have hb2 : b.2 = η := (congrArg Prod.snd hEq).symm
    have hmem : η ∈ Prod.snd '' B := ⟨b, hb, hb2⟩
    exact hη ⟨csInf_le hYcomp.bddBelow hmem, le_csSup hYcomp.bddAbove hmem⟩
  -- Measurability & Fubini on `B` and `Br` (exchanging coords `(x, y) ↦ (y, x)`!)
  have hBr_comp : IsCompact Br := by
    have heq : Br = (fun p : R2 × ℝ => (p.1.1 + p.2 * r, p.1.2)) '' (B ×ˢ Icc (0 : ℝ) 1) := by
      ext p; simp only [Br, mem_image, mem_prod, mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, θ, hθ, rfl⟩; exact ⟨(b, θ), ⟨hb, hθ⟩, rfl⟩
      · rintro ⟨⟨b, θ⟩, ⟨hb, hθ⟩, rfl⟩; exact ⟨b, hb, θ, hθ, rfl⟩
    rw [heq]; exact (hBcomp.prod isCompact_Icc).image (by fun_prop)
  have hvol_B : (volume : Measure R2) B = ∫⁻ η in Icc η₀ η₁, volume (S η) := by
    rw [show (volume : Measure R2) B = ∫⁻ p : R2, B.indicator (fun _ => (1 : ENNReal)) p by
          rw [lintegral_indicator hBcomp.isClosed.measurableSet, setLIntegral_one],
        Measure.volume_eq_prod ℝ ℝ,
        lintegral_prod_symm _ (measurable_const.indicator hBcomp.isClosed.measurableSet).aemeasurable]
    have hinner : ∀ η : ℝ, ∫⁻ x : ℝ, B.indicator (fun _ => (1 : ENNReal)) (x, η) =
        (Icc η₀ η₁).indicator (fun η => volume (S η)) η := by
      intro η
      by_cases hη : η ∈ Icc η₀ η₁
      · rw [Set.indicator_of_mem hη]
        have hf : (fun x : ℝ => B.indicator (fun _ => (1 : ENNReal)) (x, η)) = (S η).indicator (fun _ => 1) := by
          funext x; by_cases hx : (x, η) ∈ B
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ S η from hx)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ S η from hx)]
        rw [hf, lintegral_indicator (hS_comp η).isClosed.measurableSet, setLIntegral_one]
      · rw [Set.indicator_of_notMem hη]
        have hf : (fun x : ℝ => B.indicator (fun _ => (1 : ENNReal)) (x, η)) = fun _ => 0 := by
          funext x
          have hnm : (x, η) ∉ B := fun hx => by
            have := hS_out η hη; rw [Set.eq_empty_iff_forall_notMem] at this; exact this x hx
          rw [Set.indicator_of_notMem hnm]
        rw [hf, lintegral_zero]
    simp_rw [hinner, lintegral_indicator measurableSet_Icc]
  have hvol_Br : (volume : Measure R2) Br = ∫⁻ η in Icc η₀ η₁, volume (Sr η) := by
    rw [show (volume : Measure R2) Br = ∫⁻ p : R2, Br.indicator (fun _ => (1 : ENNReal)) p by
          rw [lintegral_indicator hBr_comp.isClosed.measurableSet, setLIntegral_one],
        Measure.volume_eq_prod ℝ ℝ,
        lintegral_prod_symm _ (measurable_const.indicator hBr_comp.isClosed.measurableSet).aemeasurable]
    have hinner : ∀ η : ℝ, ∫⁻ x : ℝ, Br.indicator (fun _ => (1 : ENNReal)) (x, η) =
        (Icc η₀ η₁).indicator (fun η => volume (Sr η)) η := by
      intro η
      by_cases hη : η ∈ Icc η₀ η₁
      · rw [Set.indicator_of_mem hη]
        have hf : (fun x : ℝ => Br.indicator (fun _ => (1 : ENNReal)) (x, η)) = (Sr η).indicator (fun _ => 1) := by
          funext x; by_cases hx : (x, η) ∈ Br
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Sr η from hx)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Sr η from hx)]
        have hSr_meas : MeasurableSet (Sr η) :=
          (hBr_comp.isClosed.preimage (continuous_id.prodMk continuous_const)).measurableSet
        rw [hf, lintegral_indicator hSr_meas, setLIntegral_one]
      · rw [Set.indicator_of_notMem hη]
        have hf : (fun x : ℝ => Br.indicator (fun _ => (1 : ENNReal)) (x, η)) = fun _ => 0 := by
          funext x
          have hnm : (x, η) ∉ Br := fun hx => by
            have := hSr_out η hη; rw [Set.eq_empty_iff_forall_notMem] at this; exact this x hx
          rw [Set.indicator_of_notMem hnm]
        rw [hf, lintegral_zero]
    simp_rw [hinner, lintegral_indicator measurableSet_Icc]
  have hadd : ∀ η ∈ Icc η₀ η₁, volume (Sr η) = volume (S η) + ENNReal.ofReal r := by
    intro η hη
    have hlu : 0 ≤ sSup (S η) - sInf (S η) :=
      sub_nonneg.mpr (csInf_le (hS_comp η).bddBelow
        ((hS_comp η).isClosed.csSup_mem (hS_ne η hη) (hS_comp η).bddAbove))
    calc volume (Sr η)
        = volume (Icc (sInf (S η)) (sSup (S η) + r)) := by rw [hSr_eq η hη]
      _ = ENNReal.ofReal (sSup (S η) + r - sInf (S η)) := Real.volume_Icc
      _ = ENNReal.ofReal ((sSup (S η) - sInf (S η)) + r) := by ring_nf
      _ = ENNReal.ofReal (sSup (S η) - sInf (S η)) + ENNReal.ofReal r := ENNReal.ofReal_add hlu hr
      _ = volume (Icc (sInf (S η)) (sSup (S η))) + ENNReal.ofReal r := by rw [Real.volume_Icc]
      _ = volume (S η) + ENNReal.ofReal r := by rw [← hS_eq_Icc η hη]
  have hmeas_S : AEMeasurable (fun η : ℝ => volume (S η)) (volume.restrict (Icc η₀ η₁)) := by
    have h1 : (fun η : ℝ => volume (S η)) = fun η => ∫⁻ x : ℝ, B.indicator (fun _ => (1 : ENNReal)) (x, η) := by
      funext η
      have hf : (fun x : ℝ => B.indicator (fun _ => (1 : ENNReal)) (x, η)) = (S η).indicator (fun _ => 1) := by
        funext x; by_cases hx : (x, η) ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ S η from hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ S η from hx)]
      rw [hf, lintegral_indicator (hS_comp η).isClosed.measurableSet, setLIntegral_one]
    rw [h1]
    exact (Measurable.lintegral_prod_left' (measurable_const.indicator hBcomp.isClosed.measurableSet)).aemeasurable
  have htot : (volume : Measure R2) Br =
      (volume : Measure R2) B + ENNReal.ofReal r * ENNReal.ofReal (η₁ - η₀) := by
    rw [hvol_Br, hvol_B, setLIntegral_congr_fun measurableSet_Icc hadd,
      lintegral_add_left' hmeas_S, setLIntegral_const, Real.volume_Icc]
  rw [Measure.real, Measure.real, htot,
    ENNReal.toReal_add hBcomp.measure_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (sub_nonneg.mpr hη_le)]

/-! ### 3. End-to-End 3D `convexHull ℝ V` Eq. (8) Equal-Top Quadrature -/

/-- **End-to-End 3D `convexHull ℝ V` Eq. (8) Exact One-Point Tail Quadrature (Equal Top Levels)**:
For ANY finite vertex set `V : Finset R3` with `P, Q ∈ V` (`P ≠ Q`, `0 ≤ a < Q.1 = P.1 = D ≤ d`),
at least one vertex with `x ≤ a`, and every vertex other than `P, Q` satisfying `v.1 ≤ a`:
`∫ t in a..d, t * sliceArea (convexHull ℝ V) t = quadWeight a P.1 P.1 * sliceArea (convexHull ℝ V) (secIntercept a P.1 P.1)`. -/
theorem convexHull_tail_quadRule_equal (V : Finset R3) {P Q : R3} {a d : ℝ}
    (hPV : P ∈ V) (hQV : Q ∈ V) (hPQ : P ≠ Q)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q → v.1 ≤ a)
    (hRne : ((V.erase P).erase Q).Nonempty)
    (ha : 0 ≤ a) (haD : a < P.1) (hQP : Q.1 = P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ t in a..d, t * sliceArea K t =
      quadWeight a P.1 P.1 * sliceArea K (secIntercept a P.1 P.1) := by
  intro K
  set D := P.1
  set B_a := sliceAt K a
  have hBne : B_a.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hRne
    have hv₀V : v₀ ∈ V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀)
    have hv₀a : v₀.1 ≤ a := hother v₀ hv₀V (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₀))
      (Finset.ne_of_mem_erase hv₀)
    let α := (D - a) / (D - v₀.1)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hpt := convex_convexHull ℝ (V : Set R3)
      (subset_convexHull ℝ _ hv₀V) (subset_convexHull ℝ _ hPV) hα0 hα1 (by ring)
    have hpt1 : (α • v₀ + (1 - α) • P).1 = a := by
      change α * v₀.1 + (1 - α) * D = a; dsimp [α]; field_simp [show D - v₀.1 ≠ 0 by linarith]; ring
    refine ⟨(α • v₀ + (1 - α) • P).2, ?_⟩
    change (a, (α • v₀ + (1 - α) • P).2) ∈ K
    rwa [show (a, (α • v₀ + (1 - α) • P).2) = α • v₀ + (1 - α) • P by ext <;> [exact hpt1.symm; rfl; rfl]]
  have hBcomp : IsCompact B_a := sliceAt_isCompact_convexHull V a
  have hBconv : Convex ℝ B_a := sliceAt_convex (convex_convexHull ℝ _) a
  let w : R2 := Q.2 - P.2
  have hw_ne : w ≠ 0 := by
    intro h
    have h2 : Q.2 = P.2 := sub_eq_zero.mp h
    exact hPQ (Prod.ext hQP.symm h2.symm)
  let L : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by
    by_contra h; push Not at h
    have h1 : w.1 = 0 := by nlinarith
    have h2 : w.2 = 0 := by nlinarith
    exact hw_ne (Prod.ext h1 h2))
  -- Orthogonal rotation `R` sending `w` to `(L, 0)` with `det R = 1`
  let R : R2 →ₗ[ℝ] R2 :=
    { toFun := fun p => ((w.1 * p.1 + w.2 * p.2) / L, (-w.2 * p.1 + w.1 * p.2) / L)
      map_add' := fun p q => by ext <;> (dsimp; ring)
      map_smul' := fun r p => by ext <;> (dsimp; ring) }
  have hR_det : LinearMap.det R = 1 := by
    let B := Pi.basisFun ℝ (Fin 2)
    let Rpi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      r2Pi.toLinearMap.comp (R.comp r2Pi.symm.toLinearMap)
    rw [← LinearMap.det_conj R r2Pi]
    change LinearMap.det Rpi = 1
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix B B Rpi 0 0 = w.1 / L := by simp [B, Rpi, R, r2Pi]
    have h01 : LinearMap.toMatrix B B Rpi 0 1 = w.2 / L := by simp [B, Rpi, R, r2Pi]
    have h10 : LinearMap.toMatrix B B Rpi 1 0 = -w.2 / L := by simp [B, Rpi, R, r2Pi]
    have h11 : LinearMap.toMatrix B B Rpi 1 1 = w.1 / L := by simp [B, Rpi, R, r2Pi]
    rw [h00, h01, h10, h11]
    have hsq : L ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hL_pos.ne']; linarith
  have hR_w : R w = (L, 0) := by
    have hsq : L ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    ext
    · change (w.1 * w.1 + w.2 * w.2) / L = L; field_simp [hL_pos.ne']; linarith
    · change (-w.2 * w.1 + w.1 * w.2) / L = 0; ring
  have hR_area : ∀ S : Set R2, volume.real (R '' S) = volume.real S := by
    intro S; rw [volume_real_linear_image, hR_det, abs_one, one_mul]
  let B' : Set R2 := R '' B_a
  have hB'ne : B'.Nonempty := hBne.image _
  have hB'comp : IsCompact B' := hBcomp.image (by unfold R; fun_prop)
  have hB'conv : Convex ℝ B' := hBconv.linear_image R
  let W : ℝ := sSup (Prod.snd '' B') - sInf (Prod.snd '' B')
  let α : ℝ := L * W / (D - a)
  let β : ℝ := (volume.real B_a - L * W) / (D - a) ^ 2
  let g : ℝ → ℝ := fun t => if t ≤ D then α * (D - t) + β * (D - t) ^ 2 else 0
  have hD_an : D - a ≠ 0 := (sub_pos.mpr haD).ne'
  -- Pointwise slice area formula on `[a, d]`
  have hEq_pt : ∀ t ∈ Ico a d, sliceArea K t = g t := by
    intro t ht
    by_cases htD : t ≤ D
    · dsimp only [g]; rw [if_pos htD]
      by_cases hta : t = a
      · subst hta; dsimp only [α, β]; rw [sliceArea]; field_simp [hD_an]; ring
      · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        let s := (t - a) / (D - a)
        have hs0 : 0 < s := div_pos (sub_pos.mpr hat) (sub_pos.mpr haD)
        have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr haD)).mpr (by linarith)
        have h1s_eq : 1 - s = (D - t) / (D - a) := by dsimp [s]; field_simp [hD_an]; ring
        have h1s_nn : 0 ≤ 1 - s := by rw [h1s_eq]; exact div_nonneg (by linarith) (sub_pos.mpr haD).le
        have hm := sliceAt_convexHull_mid V hPV hQV hPQ hother hRne hat (hQP.symm ▸ htD) hQP.le
        dsimp only at hm
        -- `R '' sliceAt K t` is a translate of `((1 - s) • B') + seg (0, 0) (s * L, 0)`!
        let C : Set R2 := (fun b : R2 => (1 - s) • b) '' B'
        let Cr : Set R2 := { p | ∃ b ∈ C, ∃ θ ∈ Icc (0 : ℝ) 1, p = (b.1 + θ * (s * L), b.2) }
        have hshift : R '' sliceAt K t = (fun p : R2 => s • R P.2 + p) '' Cr := by
          rw [hm, hQP]
          have hhull : convexHull ℝ (phi a D t P.2 '' B_a ∪ phi a D t Q.2 '' B_a) =
              { y | ∃ b ∈ B_a, ∃ θ ∈ Icc (0 : ℝ) 1, y = phi a D t P.2 b + (θ * s) • w } := by
            apply Subset.antisymm
            · refine convexHull_min ?_ ?_
              · rintro y (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
                · exact ⟨b, hb, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
                · exact ⟨b, hb, 1, ⟨zero_le_one, le_rfl⟩, by
                    ext <;> (change _ = _; unfold phi; dsimp [s, w]; ring)⟩
              · rintro _ ⟨b₁, hb₁, θ₁, hθ₁, rfl⟩ _ ⟨b₂, hb₂, θ₂, hθ₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc12
                refine ⟨c₁ • b₁ + c₂ • b₂, hBconv hb₁ hb₂ hc₁ hc₂ hc12,
                  c₁ * θ₁ + c₂ * θ₂,
                  ⟨add_nonneg (mul_nonneg hc₁ hθ₁.1) (mul_nonneg hc₂ hθ₂.1),
                    by nlinarith [hθ₁.2, hθ₂.2]⟩, ?_⟩
                have h1s : (D - t) / (D - a) = 1 - s := by
                  dsimp [s]; field_simp [(sub_pos.mpr haD).ne']; ring
                ext
                · unfold phi; rw [h1s]
                  change c₁ * ((1 - s) * b₁.1 + s * P.2.1 + θ₁ * s * w.1) +
                      c₂ * ((1 - s) * b₂.1 + s * P.2.1 + θ₂ * s * w.1) =
                    (1 - s) * (c₁ * b₁.1 + c₂ * b₂.1) + s * P.2.1 + (c₁ * θ₁ + c₂ * θ₂) * s * w.1
                  linear_combination (s * P.2.1) * hc12
                · unfold phi; rw [h1s]
                  change c₁ * ((1 - s) * b₁.2 + s * P.2.2 + θ₁ * s * w.2) +
                      c₂ * ((1 - s) * b₂.2 + s * P.2.2 + θ₂ * s * w.2) =
                    (1 - s) * (c₁ * b₁.2 + c₂ * b₂.2) + s * P.2.2 + (c₁ * θ₁ + c₂ * θ₂) * s * w.2
                  linear_combination (s * P.2.2) * hc12
            · rintro _ ⟨b, hb, θ, hθ, rfl⟩
              have hcomb : phi a D t P.2 b + (θ * s) • w =
                  (1 - θ) • phi a D t P.2 b + θ • phi a D t Q.2 b := by
                ext <;> (change _ = _; unfold phi; dsimp [s, w]; ring)
              rw [hcomb]
              exact convex_convexHull ℝ (phi a D t P.2 '' B_a ∪ phi a D t Q.2 '' B_a)
                (subset_convexHull ℝ _ (Or.inl ⟨b, hb, rfl⟩))
                (subset_convexHull ℝ _ (Or.inr ⟨b, hb, rfl⟩))
                (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
          rw [hhull]
          ext y; simp only [mem_image, Cr, C, mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨b, hb, θ, hθ, rfl⟩, rfl⟩
            refine ⟨R ((1 - s) • b) + (θ * (s * L), 0),
              ⟨(1 - s) • R b, ⟨R b, ⟨b, hb, rfl⟩, rfl⟩, θ, hθ, ?_⟩, ?_⟩
            · rw [R.map_smul]; ext <;> simp
            · have : R (phi a D t P.2 b + (θ * s) • w) =
                  s • R P.2 + (1 - s) • R b + (θ * s) • R w := by
                have hphi_eq : phi a D t P.2 b = (1 - s) • b + s • P.2 := by
                  ext <;> (unfold phi; dsimp [s]; rw [h1s_eq])
                rw [hphi_eq, map_add, map_add, map_smul, map_smul, map_smul]; abel
              rw [this, hR_w, R.map_smul]; ext <;> (simp; try ring)
          · rintro ⟨p, ⟨c, ⟨b', ⟨b, hb, rfl⟩, rfl⟩, θ, hθ, rfl⟩, rfl⟩
            refine ⟨phi a D t P.2 b + (θ * s) • w, ⟨b, hb, θ, hθ, rfl⟩, ?_⟩
            have hphi_eq : phi a D t P.2 b = (1 - s) • b + s • P.2 := by
              ext <;> (unfold phi; dsimp [s]; rw [h1s_eq])
            rw [hphi_eq, map_add, map_add, map_smul, map_smul, map_smul, hR_w]
            ext <;> (simp; try ring)
        have hCne : C.Nonempty := hB'ne.image _
        have hCcomp : IsCompact C := hB'comp.image (by fun_prop)
        have hCconv : Convex ℝ C := hB'conv.smul (1 - s)
        have htrans : volume.real ((fun p : R2 => s • R P.2 + p) '' Cr) = volume.real Cr := by
          have := volume_real_affine_homothet (s := 1) zero_le_one (s • R P.2) Cr
          simpa [add_comm] using this
        have hCr_area := volume_real_minkowski_seg_horz hCne hCcomp hCconv (mul_nonneg hs0.le hL_pos.le)
        have hC_area : volume.real C = (1 - s) ^ 2 * volume.real B_a := by
          have h1 := volume_real_affine_homothet h1s_nn (0 : R2) B'
          have hCeq : C = (fun b : R2 => (1 - s) • b + (0 : R2)) '' B' := by
            ext p; simp [C]
          rw [hCeq, h1, hR_area]
        have hC_width : sSup (Prod.snd '' C) - sInf (Prod.snd '' C) = (1 - s) * W := by
          have himg2 : Prod.snd '' C = (fun y : ℝ => (1 - s) * y) '' (Prod.snd '' B') := by
            ext y; simp only [C, mem_image]
            constructor
            · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩; exact ⟨b'.2, ⟨b', hb', rfl⟩, rfl⟩
            · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩; exact ⟨(1 - s) • b', ⟨b', hb', rfl⟩, rfl⟩
          rw [himg2]
          have hYcomp : IsCompact (Prod.snd '' B') := hB'comp.image continuous_snd
          have hYne : (Prod.snd '' B').Nonempty := hB'ne.image _
          have hsup : sSup ((fun y : ℝ => (1 - s) * y) '' (Prod.snd '' B')) =
              (1 - s) * sSup (Prod.snd '' B') := by
            apply le_antisymm
            · refine csSup_le (hYne.image _) ?_
              rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hYcomp.bddAbove hy) h1s_nn
            · have hm := hYcomp.isClosed.csSup_mem hYne hYcomp.bddAbove
              exact le_csSup ((hYcomp.image (by fun_prop)).bddAbove) ⟨_, hm, rfl⟩
          have hinf : sInf ((fun y : ℝ => (1 - s) * y) '' (Prod.snd '' B')) =
              (1 - s) * sInf (Prod.snd '' B') := by
            apply le_antisymm
            · have hm := hYcomp.isClosed.csInf_mem hYne hYcomp.bddBelow
              exact csInf_le ((hYcomp.image (by fun_prop)).bddBelow) ⟨_, hm, rfl⟩
            · refine le_csInf (hYne.image _) ?_
              rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hYcomp.bddBelow hy) h1s_nn
          rw [hsup, hinf]; dsimp [W]; ring
        rw [sliceArea, ← hR_area (sliceAt K t), hshift, htrans, hCr_area, hC_area, hC_width, h1s_eq]
        have hs_eq : s = 1 - (D - t) / (D - a) := by linarith
        rw [hs_eq]; dsimp only [α, β]; field_simp [hD_an]; ring
    · dsimp only [g]; rw [if_neg htD]
      have hem : sliceAt K t = ∅ := by
        ext y; simp only [sliceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        obtain ⟨w', hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V (t, y)).mp hy
        have hx : ∑ v ∈ V, w' v * v.1 = t := by
          have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
        have hle : ∑ v ∈ V, w' v * v.1 ≤ ∑ v ∈ V, w' v * D := Finset.sum_le_sum fun v hv => by
          apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
          by_cases hvP : v = P
          · rw [hvP]
          · by_cases hvQ : v = Q
            · rw [hvQ, hQP]
            · exact (hother v hv hvP hvQ).trans haD.le
        rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
      simp [sliceArea, hem]
  have hint_eq : ∫ t in a..d, t * sliceArea K t = ∫ t in a..d, t * g t := by
    apply intervalIntegral.integral_congr_ae
    have haed : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
    filter_upwards [haed] with t htnd ht
    rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    rw [hEq_pt t ⟨ht.1.le, lt_of_le_of_ne ht.2 htnd⟩]
  have hf_mem := secIntercept_mem_Icc ha haD.le le_rfl haD
  have hf_lt : secIntercept a D D < D := hf_mem.2.trans_lt (tangIntercept_mem_Ico ha haD).2
  rw [hint_eq, hEq_pt _ ⟨hf_mem.1, hf_lt.trans_le hDd⟩]
  exact quadRule_exact_equal ha haD hDd

/-- **End-to-End 3D Lebesgue Set-Integral Eq. (8) for `convexHull ℝ V` (Equal Top Levels)**:
`∫ p in convexHull ℝ V ∩ {p | a ≤ p.1}, p.1 =
  quadWeight a P.1 P.1 * sliceArea (convexHull ℝ V) (secIntercept a P.1 P.1)`! -/
theorem convexHull_tail_volume_moment_equal (V : Finset R3) {P Q : R3} {a d : ℝ}
    (hPV : P ∈ V) (hQV : Q ∈ V) (hPQ : P ≠ Q)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q → v.1 ≤ a)
    (hRne : ((V.erase P).erase Q).Nonempty)
    (ha : 0 ≤ a) (haD : a < P.1) (hQP : Q.1 = P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ p in K ∩ { p : R3 | a ≤ p.1 }, p.1 =
      quadWeight a P.1 P.1 * sliceArea K (secIntercept a P.1 P.1) := by
  intro K
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hKcl : IsClosed K := by
    let S : Set (V → ℝ) := { w | (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1 }
    have hScl : IsClosed S :=
      IsClosed.inter
        (by change IsClosed { w : V → ℝ | ∀ v : V, 0 ≤ w v }
            simpa only [Set.ofPred_forall] using
              isClosed_iInter fun v : V => isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply v))
        (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const)
    have hScomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl
      fun w hw v _ => ⟨hw.1 v, (Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)).trans_eq hw.2⟩
    have himg : K = (fun w : V → ℝ => ∑ v : V, w v • (v : R3)) '' S := by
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
    exact (himg ▸ hScomp.image (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)).isClosed
  have hKmeas : MeasurableSet (K ∩ { p : R3 | a ≤ p.1 }) :=
    hKcl.measurableSet.inter (measurableSet_le measurable_const measurable_fst)
  have hsub : K ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpK, hpa⟩
    refine ⟨⟨hpa, ?_⟩, (hKsub hpK).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpK
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d := Finset.sum_le_sum fun v hv => by
      apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
      by_cases hvP : v = P
      · rw [hvP]; exact hDd
      · by_cases hvQ : v = Q
        · rw [hvQ, hQP]; exact hDd
        · exact (hother v hv hvP hvQ).trans (haD.le.trans hDd)
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea (by linarith : a ≤ d) hM hKmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d, sliceArea (K ∩ { p : R3 | a ≤ p.1 }) t = sliceArea K t := by
    intro t ht; rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ K ∧ a ≤ t ↔ (t, y) ∈ K
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]
  exact convexHull_tail_quadRule_equal V hPV hQV hPQ hother hRne ha haD hQP hDd

end Lean13.FullQuadExt

#print axioms Lean13.FullQuadExt.convexHull_tail_volume_moment_one_vertex
#print axioms Lean13.FullQuadExt.volume_real_linear_image
#print axioms Lean13.FullQuadExt.volume_real_minkowski_seg_horz
#print axioms Lean13.FullQuadExt.convexHull_tail_quadRule_equal
#print axioms Lean13.FullQuadExt.convexHull_tail_volume_moment_equal
