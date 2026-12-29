import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import ContactSupport
import LayerCert
import TailQuadrature
import TailT2
import BackwardTransfer
import PolyhedronBridge
import FullPolyhedronQuad
import FullPolyhedronQuadExt
import PolyhedronT2Bridge
import MixedAreaBridge
import StressField
import StressFieldExt
import OriginalDefBridge

/-!
# Unified End-to-End Master Theorem (`MasterV13Theorem.lean`)

Imports all 13 verified `lean13/` modules and establishes **end-to-end theorems directly
from the exact original geometric problem definition** `IsMonoUnstable V G R` (a 3D
full-dimensional homogeneous solid convex polyhedron with uniform-density centroid `G`
and unique unstable equilibrium point `R`):

1. **Orthonormal Similarity to Standard Frame (`exists_orthonormal_rotMap`,
   `monoUnstable_standard_frame`)**:
   Every `IsMonoUnstable V G R` maps by an explicit orientation-preserving similarity
   `Φ : E3 → R3` (unit-determinant 3×3 orthogonal rotation composed with translation by `-G`
   and rescaling by `s = ‖R - G‖⁻¹`) to `V' = V.image Φ ⊆ R3` and
   `K' = convexHull ℝ (V' : Set R3)` satisfying:
   - `(1, (0, 0)) ∈ V'`, `K' ⊆ Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)`;
   - `0 < volume.real K'`;
   - `∫ p in K', p.1 = 0` and `∫ x in (-1 : ℝ)..1, x * sliceArea K' x = 0`;
   - Every `v ∈ V` satisfies `(Φ v).1 = inner ℝ u (s • (v - G))` with a blocking
     `Walk k u (s • (v - G))` of length `k < V.card`.
2. **Exact Convex Slice-Area Homothety & Axial Moment Balance (`sliceArea_homothet_pos_ge`,
   `sliceArea_homothet_neg_le`, `monoUnstable_sliceArea_zero_pos`,
   `monoUnstable_moment_balance_ge`)**:
   - `∀ x ∈ Icc 0 1, (1 - x) ^ 2 * sliceArea K' 0 ≤ sliceArea K' x`;
   - `∀ t ∈ Icc 0 1, sliceArea K' (-t) ≤ (1 + t) ^ 2 * sliceArea K' 0`;
   - `0 < sliceArea K' 0`;
   - `sliceArea K' 0 / 12 ≤ ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t)`.
3. **End-to-End Depth, Blocking-Height & Vertex-Count Lower Bounds Directly from
   `IsMonoUnstable V G R`**:
   - **`monoUnstable_exists_depth_ge_one_third`**:
     `∃ v ∈ V, (1 / 3 : ℝ) ≤ -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (v - G))`.
   - **`monoUnstable_blocking_depth_ge_four`**:
     `∃ v ∈ V, ∀ k ≤ 3, ¬ Nonempty (Walk k (R - G) (v - G))`
     (combining exact 3D volume balance with `BackwardTransfer.path3_last1`).
   - **`monoUnstable_card_ge_five`**: `5 ≤ V.card` (no tetrahedron is mono-unstable).
   - **`monoUnstable_card_ge_six`**: `6 ≤ V.card` (no 5-vertex convex polyhedron is
     mono-unstable, end-to-end via `FullPolyhedronQuadExt.convexHull_tail_volume_moment_one_vertex`
     and `BackwardTransfer.path4_last1`).
-/

noncomputable section
namespace Lean13.Master

open Set Filter Topology MeasureTheory
open Lean13.Support
open Lean13.Bridge
open Lean13.TailQuad
open Lean13.FullQuad
open Lean13.OriginalDef

/-! ### 1. Measure Preservation & Linear Image Scaling on `R3 = ℝ × (ℝ × ℝ)` -/

private def r3Pi : R3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, (f 1, f 2))
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

private def r3PiME : (Fin 3 → ℝ) ≃ᵐ R3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))

private lemma r3PiME_apply (f : Fin 3 → ℝ) : r3PiME f = r3Pi.symm f := by
  ext <;> rfl

private lemma volume_preserving_r3PiME :
    MeasurePreserving r3PiME (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) := by
  have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h2.comp h1

private lemma vol_r3_eq_pi (S : Set R3) :
    (volume : Measure R3) S = (volume : Measure (Fin 3 → ℝ)) (r3Pi '' S) := by
  have hpre : r3PiME ⁻¹' S = r3Pi '' S := by
    ext f; simp only [mem_preimage, mem_image, r3PiME_apply]
    constructor
    · intro hf; exact ⟨r3Pi.symm f, hf, r3Pi.apply_symm_apply f⟩
    · rintro ⟨p, hp, rfl⟩; rwa [r3Pi.symm_apply_apply]
  rw [← hpre]
  exact (volume_preserving_r3PiME.measure_preimage_emb r3PiME.measurableEmbedding S).symm

/-- Exact 3D Lebesgue volume scaling under any linear map `L : R3 →ₗ[ℝ] R3`. -/
lemma volume_image_linear_R3 (L : R3 →ₗ[ℝ] R3) (S : Set R3) :
    (volume : Measure R3) (L '' S) = ENNReal.ofReal |LinearMap.det L| * (volume : Measure R3) S := by
  let Lpi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    r3Pi.toLinearMap.comp (L.comp r3Pi.symm.toLinearMap)
  have hdet : LinearMap.det Lpi = LinearMap.det L := LinearMap.det_conj L r3Pi
  have himg : r3Pi '' (L '' S) = Lpi '' (r3Pi '' S) := by
    ext y; simp only [mem_image, Lpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r3Pi x, ⟨x, hx, rfl⟩, by simp [r3Pi.symm_apply_apply]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨L x, ⟨x, hx, rfl⟩, by simp [r3Pi.symm_apply_apply]⟩
  rw [vol_r3_eq_pi, vol_r3_eq_pi S, himg, Measure.addHaar_image_linearMap, hdet]

lemma volume_preserving_of_det_one (L : R3 ≃ₗ[ℝ] R3) (hdet : LinearMap.det L.toLinearMap = 1) :
    MeasurePreserving L (volume : Measure R3) (volume : Measure R3) := by
  have hm : Measurable (L : R3 → R3) := L.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have himg : L ⁻¹' S = L.symm.toLinearMap '' S := by
    ext x; simp only [mem_preimage, mem_image, LinearEquiv.coe_toLinearMap]
    exact ⟨fun hx => ⟨L x, hx, L.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ => by rw [← hxy, L.apply_symm_apply]; exact hy⟩
  have hdet_symm : LinearMap.det L.symm.toLinearMap = 1 := by
    have hmul : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
      have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => by simp
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, hdet, one_mul] at hmul
    exact hmul
  rw [himg, volume_image_linear_R3, hdet_symm, abs_one, ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_add_right_R3 (c : R3) :
    MeasurePreserving (fun z : R3 => z + c) (volume : Measure R3) (volume : Measure R3) := by
  have h1 := measurePreserving_add_right (volume : Measure ℝ) c.1
  have h2 := measurePreserving_add_right (volume : Measure ℝ) c.2.1
  have h3 := measurePreserving_add_right (volume : Measure ℝ) c.2.2
  exact h1.prod (h2.prod h3)

/-! ### 2. Explicit Orientation-Preserving Orthogonal Frame for Any Unit Vector `u : E3` -/

/-- Given any unit vector `u : E3`, construct an explicit unit-determinant orthogonal
linear equivalence `Q : R3 ≃ₗ[ℝ] R3` whose first coordinate is `inner ℝ u p`, mapping
`e3EquivR3 u ↦ (1, (0, 0))` and preserving Euclidean norm squared. -/
theorem exists_orthonormal_rotMap (u : E3) (hu : ‖u‖ = 1) :
    ∃ Q : R3 ≃ₗ[ℝ] R3,
      LinearMap.det Q.toLinearMap = 1 ∧
      (∀ p : E3, (Q (e3EquivR3 p)).1 = inner ℝ u p) ∧
      Q (e3EquivR3 u) = (1, (0, 0)) ∧
      (∀ p : E3, (Q (e3EquivR3 p)).1 ^ 2 + (Q (e3EquivR3 p)).2.1 ^ 2 +
        (Q (e3EquivR3 p)).2.2 ^ 2 = ‖p‖ ^ 2) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    linarith
  -- Construct an explicit unit vector `e₁` orthogonal to `u`.
  have he1 : ∃ a0 a1 a2 : ℝ,
      a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1 ∧ u 0 * a0 + u 1 * a1 + u 2 * a2 = 0 := by
    by_cases h0 : u 0 ^ 2 ≤ 1 / 2
    · let r := Real.sqrt (1 - u 0 ^ 2)
      have hr2 : r ^ 2 = 1 - u 0 ^ 2 := Real.sq_sqrt (by linarith)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      refine ⟨(1 - u 0 ^ 2) / r, -(u 0 * u 1) / r, -(u 0 * u 2) / r, ?_, ?_⟩
      · field_simp [hr_pos.ne']
        nlinarith [hr2, hu2]
      · field_simp [hr_pos.ne']
        linear_combination -u 0 * hu2
    · let r := Real.sqrt (1 - u 1 ^ 2)
      have hr2 : r ^ 2 = 1 - u 1 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (u 2)])
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (u 2)])
      refine ⟨-(u 1 * u 0) / r, (1 - u 1 ^ 2) / r, -(u 1 * u 2) / r, ?_, ?_⟩
      · field_simp [hr_pos.ne']
        nlinarith [hr2, hu2]
      · field_simp [hr_pos.ne']
        linear_combination -u 1 * hu2
  obtain ⟨a0, a1, a2, ha_norm, hua⟩ := he1
  -- Set `e₂ = u × e₁`.
  let b0 : ℝ := u 1 * a2 - u 2 * a1
  let b1 : ℝ := u 2 * a0 - u 0 * a2
  let b2 : ℝ := u 0 * a1 - u 1 * a0
  have hb_norm : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 := by
    dsimp [b0, b1, b2]
    nlinarith [hu2, ha_norm, hua]
  have hub : u 0 * b0 + u 1 * b1 + u 2 * b2 = 0 := by dsimp [b0, b1, b2]; ring
  have hab : a0 * b0 + a1 * b1 + a2 * b2 = 0 := by dsimp [b0, b1, b2]; ring
  have hdet_alg : u 0 * (a1 * b2 - a2 * b1) - u 1 * (a0 * b2 - a2 * b0) +
      u 2 * (a0 * b1 - a1 * b0) = 1 := by
    dsimp [b0, b1, b2]
    nlinarith [hu2, ha_norm, hua]
  -- Orthonormality of columns (`Qᵀ Q = I`) follows from `Q Qᵀ = I` via 3×3 matrix algebra:
  -- In fact we can check `Qᵀ Q = I` directly on the explicit cross-product entries!
  have hcol0 : u 0 ^ 2 + a0 ^ 2 + b0 ^ 2 = 1 := by
    dsimp [b0]
    linear_combination (a1 ^ 2 + a2 ^ 2) * hu2 + (1 - u 0 ^ 2) * ha_norm +
      (u 0 * a0 - u 1 * a1 - u 2 * a2) * hua
  have hcol1 : u 1 ^ 2 + a1 ^ 2 + b1 ^ 2 = 1 := by
    dsimp [b1]
    linear_combination (a2 ^ 2 + a0 ^ 2) * hu2 + (1 - u 1 ^ 2) * ha_norm +
      (u 1 * a1 - u 2 * a2 - u 0 * a0) * hua
  have hcol2 : u 2 ^ 2 + a2 ^ 2 + b2 ^ 2 = 1 := by
    dsimp [b2]
    linear_combination (a0 ^ 2 + a1 ^ 2) * hu2 + (1 - u 2 ^ 2) * ha_norm +
      (u 2 * a2 - u 0 * a0 - u 1 * a1) * hua
  have hcol01 : u 0 * u 1 + a0 * a1 + b0 * b1 = 0 := by
    dsimp [b0, b1]
    linear_combination -a0 * a1 * hu2 - u 0 * u 1 * ha_norm + (u 1 * a0 + u 0 * a1) * hua
  have hcol02 : u 0 * u 2 + a0 * a2 + b0 * b2 = 0 := by
    dsimp [b0, b2]
    linear_combination -a0 * a2 * hu2 - u 0 * u 2 * ha_norm + (u 2 * a0 + u 0 * a2) * hua
  have hcol12 : u 1 * u 2 + a1 * a2 + b1 * b2 = 0 := by
    dsimp [b1, b2]
    linear_combination -a1 * a2 * hu2 - u 1 * u 2 * ha_norm + (u 2 * a1 + u 1 * a2) * hua
  let Q : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun q =>
        (u 0 * q.1 + u 1 * q.2.1 + u 2 * q.2.2,
         (a0 * q.1 + a1 * q.2.1 + a2 * q.2.2,
          b0 * q.1 + b1 * q.2.1 + b2 * q.2.2))
      invFun := fun r =>
        (u 0 * r.1 + a0 * r.2.1 + b0 * r.2.2,
         (u 1 * r.1 + a1 * r.2.1 + b1 * r.2.2,
          u 2 * r.1 + a2 * r.2.1 + b2 * r.2.2))
      map_add' := fun _ _ => by ext <;> (simp; try ring)
      map_smul' := fun _ _ => by ext <;> simp <;> ring
      left_inv := fun q => by
        ext <;> dsimp
        · linear_combination q.1 * hcol0 + q.2.1 * hcol01 + q.2.2 * hcol02
        · linear_combination q.1 * hcol01 + q.2.1 * hcol1 + q.2.2 * hcol12
        · linear_combination q.1 * hcol02 + q.2.1 * hcol12 + q.2.2 * hcol2
      right_inv := fun r => by
        ext <;> dsimp
        · linear_combination r.1 * hu2 + r.2.1 * hua + r.2.2 * hub
        · linear_combination r.1 * hua + r.2.1 * ha_norm + r.2.2 * hab
        · linear_combination r.1 * hub + r.2.1 * hab + r.2.2 * hb_norm }
  have hdet : LinearMap.det Q.toLinearMap = 1 := by
    let Qpi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      r3Pi.toLinearMap.comp (Q.toLinearMap.comp r3Pi.symm.toLinearMap)
    rw [← LinearMap.det_conj Q.toLinearMap r3Pi]
    change LinearMap.det Qpi = 1
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    rw [Matrix.det_fin_three]
    have hM : ∀ i j : Fin 3,
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) Qpi i j =
          Qpi (Pi.single j 1) i := by
      intro i j
      rw [LinearMap.toMatrix_apply]
      simp [Pi.basisFun_apply]
    simp_rw [hM]
    simp [Qpi, r3Pi, Q]
    linarith [hdet_alg]
  refine ⟨Q, hdet, ?_, ?_, ?_⟩
  · intro p
    simp only [Q, e3EquivR3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_mk]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    ring
  · ext <;> simp only [Q, e3EquivR3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_mk]
    · linear_combination hu2
    · linear_combination hua
    · linear_combination hub
  · intro p
    simp only [Q, e3EquivR3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.coe_mk]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linear_combination (p 0) ^ 2 * hcol0 + (p 1) ^ 2 * hcol1 + (p 2) ^ 2 * hcol2 +
      2 * p 0 * p 1 * hcol01 + 2 * p 0 * p 2 * hcol02 + 2 * p 1 * p 2 * hcol12

/-! ### 3. End-to-End Standard Frame Reduction from `IsMonoUnstable V G R` -/

/-- **Standard Frame Theorem**: Every `IsMonoUnstable V G R` maps by an explicit similarity
`Φ : E3 → R3` to `V' = V.image Φ` and `K' = convexHull ℝ (V' : Set R3)` with unit root
`(1, (0, 0)) ∈ V'`, `K' ⊆ [-1, 1]³`, `0 < volume.real K'`, vanishing 3D Lebesgue first-axis
integral `∫ p in K', p.1 = 0`, vanishing slice-area moment `∫ x in (-1)..1, x * sliceArea K' x = 0`,
and coordinate projection `(Φ v).1 = inner ℝ u (s • (v - G))`. -/
theorem monoUnstable_standard_frame {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    let s := ‖R - G‖⁻¹
    let u := s • (R - G)
    ∃ Φ : E3 → R3,
      let V' := V.image Φ
      let K' := convexHull ℝ (V' : Set R3)
      Φ R = (1, (0, 0)) ∧
      (∀ v : E3, (Φ v).1 = inner ℝ u (s • (v - G))) ∧
      (∀ v ∈ V, -1 ≤ (Φ v).1 ∧ (Φ v).1 ≤ 1) ∧
      K' ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      0 < volume.real K' ∧
      (∫ p in K', p.1 = 0) ∧
      (∫ x in (-1 : ℝ)..1, x * sliceArea K' x = 0) := by
  classical
  intro s u
  have hRpos : 0 < ‖R - G‖ := h.root_norm_pos
  have hs_pos : 0 < s := inv_pos.mpr hRpos
  have hwalks := monoUnstable_normalized_walks h
  have hu_norm : ‖u‖ = 1 := hwalks.1
  obtain ⟨Q, hQdet, hQfst, hQu, hQnorm⟩ := exists_orthonormal_rotMap u hu_norm
  -- Define affine map `Φ p = s • Q (e3EquivR3 (p - G))`.
  let Φaff : E3 →ᵃ[ℝ] R3 :=
    { toFun := fun p => s • Q (e3EquivR3 (p - G))
      linear := s • (Q.toLinearMap.comp e3EquivR3.toLinearMap)
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hsub : v + p - G = (p - G) + v := by abel
        rw [hsub, map_add, map_add, smul_add]; abel }
  let Φ : E3 → R3 := Φaff
  have hΦ_apply : ∀ p, Φ p = s • Q (e3EquivR3 (p - G)) := fun _ => rfl
  let V' : Finset R3 := V.image Φ
  let K : Set E3 := convexHull ℝ (V : Set E3)
  let K' : Set R3 := convexHull ℝ (V' : Set R3)
  have hK'_eq : K' = Φ '' K := by
    dsimp [K', K, V', Φ]
    rw [Finset.coe_image, ← AffineMap.image_convexHull Φaff (V : Set E3)]
  have hΦR : Φ R = (1, (0, 0)) := by
    rw [hΦ_apply]
    have hsm : s • Q (e3EquivR3 (R - G)) = Q (e3EquivR3 u) := by
      dsimp [u]; rw [map_smul, map_smul]
    rw [hsm, hQu]
  have hΦfst : ∀ v : E3, (Φ v).1 = inner ℝ u (s • (v - G)) := by
    intro v
    rw [hΦ_apply]
    have h1 : (s • Q (e3EquivR3 (v - G))).1 = (Q (e3EquivR3 (s • (v - G)))).1 := by
      rw [map_smul, map_smul]
    rw [h1, hQfst]
  have hV_box : ∀ v ∈ V, Φ v ∈ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro v hv
    obtain ⟨_, _, _, hnv⟩ := hwalks.2 v hv
    have hsq := hQnorm (s • (v - G))
    have heq : Φ v = Q (e3EquivR3 (s • (v - G))) := by
      rw [hΦ_apply, map_smul, map_smul]
    rw [heq]
    have hnorm1 : ‖s • (v - G)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (s • (v - G))]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (Q (e3EquivR3 (s • (v - G)))).1,
      sq_nonneg (Q (e3EquivR3 (s • (v - G)))).2.1, sq_nonneg (Q (e3EquivR3 (s • (v - G)))).2.2]
  have hK'_sub : K' ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine convexHull_min ?_ ((convex_Icc (-1 : ℝ) 1).prod ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
    exact hV_box v hv
  -- Relate `Φ` to a pure scaling + orthogonal map + translation on `R3`:
  -- `Φ p = L (e3EquivR3 p - e3EquivR3 G)` where `L q = s • Q q`.
  let L : R3 ≃ₗ[ℝ] R3 := Q.trans (LinearEquiv.smulOfNeZero ℝ R3 s hs_pos.ne')
  have hL_apply : ∀ q : R3, L q = s • Q q := fun _ => rfl
  have hLdet : LinearMap.det L.toLinearMap = s ^ 3 := by
    have hcomp : L.toLinearMap = (s • (LinearMap.id : R3 →ₗ[ℝ] R3)).comp Q.toLinearMap :=
      LinearMap.ext fun q => by simp [L]
    rw [hcomp, LinearMap.det_comp, hQdet, mul_one, LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hfin : Module.finrank ℝ R3 = 3 := by
      change Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    rw [hfin]
  let K0 : Set R3 := e3EquivR3 '' K
  let K0t : Set R3 := (fun q : R3 => q + (-e3EquivR3 G)) '' K0
  have hK'_L : K' = L.toLinearMap '' K0t := by
    rw [hK'_eq]
    ext y; simp only [mem_image, K0t, K0, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨e3EquivR3 p + (-e3EquivR3 G), ⟨e3EquivR3 p, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
      rw [hL_apply, hΦ_apply, map_sub]; simp [sub_eq_add_neg]
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [hL_apply, hΦ_apply, map_sub]; simp [sub_eq_add_neg]
  have hK0_meas : MeasurableSet K0 :=
    ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).image e3EquivR3.continuous).isClosed.measurableSet
  have hvol_K0 : (volume : Measure R3) K0 = volE3 K := by
    unfold volE3
    have hKcl : MeasurableSet K := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).isClosed.measurableSet
    rw [Measure.map_apply e3EquivR3.symm.continuous.measurable hKcl]
    have hpre : K0 = e3EquivR3.symm ⁻¹' K := by
      apply Set.ext; intro q
      simp only [mem_preimage, K0, mem_image]
      exact ⟨fun ⟨p, hp, hpe⟩ => by rwa [← hpe, e3EquivR3.symm_apply_apply],
        fun hq => ⟨e3EquivR3.symm q, hq, e3EquivR3.apply_symm_apply q⟩⟩
    rw [hpre]
  have hvol_K0t : (volume : Measure R3) K0t = (volume : Measure R3) K0 := by
    have himg : K0t = (fun q : R3 => q + e3EquivR3 G) ⁻¹' K0 := by
      ext q; simp only [K0t, mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxq⟩ => by rw [← hxq]; simpa using hx,
        fun hq => ⟨q + e3EquivR3 G, hq, by simp⟩⟩
    rw [himg]
    exact (measurePreserving_add_right_R3 (e3EquivR3 G)).measure_preimage hK0_meas.nullMeasurableSet
  have hvol_K' : volume.real K' = s ^ 3 * volE3.real K := by
    rw [Measure.real, Measure.real, hK'_L, volume_image_linear_R3, hLdet, abs_of_pos (pow_pos hs_pos 3),
      hvol_K0t, hvol_K0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le 3)]
  have hvol_pos : 0 < volume.real K' := by
    rw [hvol_K']; exact mul_pos (pow_pos hs_pos 3) h.vol_pos
  -- Change of variables for `∫ q in K', q.1 = 0`:
  have hKcl_E3 : IsClosed K := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).isClosed
  have hK'cl : IsClosed K' := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V'.finite_toSet).isClosed
  have hcent_K' : ∫ q in K', q.1 = 0 := by
    -- Push forward via `L` (det `s^3`), then translation `-e3EquivR3 G`, then `e3EquivR3`.
    have h1 : ∫ q in K', q.1 = s ^ 3 * ∫ y in K0t, (L y).1 := by
      rw [hK'_L]
      have hLmeas : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
      -- Use `Measure.map L volume = ENNReal.ofReal (s^3)⁻¹ • volume` via `L.symm`
      have hmp : Measure.map L (volume : Measure R3) = ENNReal.ofReal (s ^ 3)⁻¹ • (volume : Measure R3) := by
        ext S hS
        rw [Measure.map_apply hLmeas hS, Measure.smul_apply, smul_eq_mul]
        have hpre : L ⁻¹' S = L.symm.toLinearMap '' S := by
          ext x; simp only [mem_preimage, mem_image, LinearEquiv.coe_toLinearMap]
          exact ⟨fun hx => ⟨L x, hx, L.symm_apply_apply x⟩,
            fun ⟨z, hz, hxz⟩ => by rw [← hxz, L.apply_symm_apply]; exact hz⟩
        have hdsymm : LinearMap.det L.symm.toLinearMap = (s ^ 3)⁻¹ := by
          have hmul : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
            have : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id :=
              LinearMap.ext fun x => by simp
            rw [this, LinearMap.det_id]
          rw [LinearMap.det_comp, hLdet] at hmul
          field_simp [(pow_pos hs_pos 3).ne']
          linarith
        rw [hpre, volume_image_linear_R3, hdsymm, abs_of_pos (inv_pos.mpr (pow_pos hs_pos 3))]
      have hL_K0t_meas : MeasurableSet (L.toLinearMap '' K0t) := by
        rw [← hK'_L]; exact hK'cl.measurableSet
      have hpre_eq : L ⁻¹' (L.toLinearMap '' K0t) = K0t := L.injective.preimage_image K0t
      have hind := setIntegral_map (μ := (volume : Measure R3)) hL_K0t_meas (f := fun q : R3 => q.1)
        (continuous_fst.aestronglyMeasurable) hLmeas.aemeasurable
      rw [hpre_eq, hmp, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal
        (inv_nonneg.mpr (pow_nonneg hs_pos.le 3)), smul_eq_mul] at hind
      have hinv : s ^ 3 * ((s ^ 3)⁻¹ * ∫ q in L.toLinearMap '' K0t, q.1) =
          ∫ q in L.toLinearMap '' K0t, q.1 := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos 3).ne', one_mul]
      rw [← hinv, ← hind]
    have h2 : ∫ y in K0t, (L y).1 = ∫ z in K0, (L (z - e3EquivR3 G)).1 := by
      have htr : MeasurePreserving (fun z : R3 => z + (-e3EquivR3 G)) volume volume :=
        measurePreserving_add_right_R3 (-e3EquivR3 G)
      have hK0t_meas : MeasurableSet K0t :=
        (((Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).image e3EquivR3.continuous).image
          (continuous_id.add continuous_const)).isClosed.measurableSet
      have hind := setIntegral_map (μ := (volume : Measure R3))
        (g := fun z : R3 => z + (-e3EquivR3 G)) hK0t_meas (f := fun y : R3 => (L y).1)
        ((continuous_fst.comp L.toContinuousLinearEquiv.continuous).aestronglyMeasurable)
        (continuous_id.add continuous_const).measurable.aemeasurable
      rw [htr.map_eq] at hind
      have hpre : (fun z : R3 => z + (-e3EquivR3 G)) ⁻¹' K0t = K0 := by
        ext z; simp only [mem_preimage, K0t, mem_image]
        exact ⟨fun ⟨x, hx, hxz⟩ => by have : x = z := add_right_cancel hxz; rwa [← this],
          fun hz => ⟨z, hz, rfl⟩⟩
      rw [hpre] at hind
      rw [hind]
      refine setIntegral_congr_fun ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).image
        e3EquivR3.continuous).isClosed.measurableSet fun z _ => ?_
      simp [sub_eq_add_neg]
    have h3 : ∫ z in K0, (L (z - e3EquivR3 G)).1 =
        s ^ 2 * ∫ p in K, inner ℝ (R - G) (p - G) ∂volE3 := by
      unfold volE3
      have hmp := setIntegral_map (μ := (volume : Measure R3)) hKcl_E3.measurableSet
        (f := fun p : E3 => inner ℝ (R - G) (p - G))
        ((continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable)
        e3EquivR3.symm.continuous.measurable.aemeasurable
      have hpre : e3EquivR3.symm ⁻¹' K = K0 := by
        apply Set.ext; intro q
        simp only [mem_preimage, K0, mem_image]
        exact ⟨fun hq => ⟨e3EquivR3.symm q, hq, e3EquivR3.apply_symm_apply q⟩,
          fun ⟨p, hp, hpe⟩ => by rwa [← hpe, e3EquivR3.symm_apply_apply]⟩
      rw [hpre] at hmp
      rw [hmp, ← integral_const_mul]
      refine setIntegral_congr_fun ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).image
        e3EquivR3.continuous).isClosed.measurableSet fun z _ => ?_
      have hrew : z - e3EquivR3 G = e3EquivR3 (e3EquivR3.symm z - G) := by
        rw [map_sub, e3EquivR3.apply_symm_apply]
      rw [hrew, hL_apply]
      have h1' : (s • Q (e3EquivR3 (e3EquivR3.symm z - G))).1 =
          s * inner ℝ u (e3EquivR3.symm z - G) := by
        change s * (Q (e3EquivR3 (e3EquivR3.symm z - G))).1 = _
        rw [hQfst]
      rw [h1']
      dsimp [u]
      rw [real_inner_smul_left]; ring
    rw [h1, h2, h3, monoUnstable_R3_centroid_zero h, mul_zero, mul_zero]
  have hslice_zero : ∫ x in (-1 : ℝ)..1, x * sliceArea K' x = 0 :=
    slice_moment_zero_of_centroid_zero (by norm_num) (by norm_num) hK'cl.measurableSet hK'_sub hcent_K'
  refine ⟨Φ, hΦR, hΦfst, fun v hv => (hV_box v hv).1, hK'_sub, hvol_pos, hcent_K', hslice_zero⟩

/-! ### 4. Convex Slice-Area Homothety Bounds & Moment Balance -/

/-- For any bounded convex `K' ⊆ R3` containing `(1, (0, 0))` and any `x ∈ [0, 1]`,
`(1 - x)^2 * sliceArea K' 0 ≤ sliceArea K' x`. -/
theorem sliceArea_homothet_pos_ge {K' : Set R3} (hKconv : Convex ℝ K')
    (hR : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K') {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hfin : volume (sliceAt K' x) ≠ ⊤) :
    (1 - x) ^ 2 * sliceArea K' 0 ≤ sliceArea K' x := by
  have hsub : ((fun b : R2 => (1 - x) • b + (0 : R2)) '' sliceAt K' 0) ⊆ sliceAt K' x := by
    rintro _ ⟨b, hb, rfl⟩
    have hmem := hKconv hb hR (by linarith : 0 ≤ 1 - x) hx0 (by ring)
    change (x, (1 - x) • b + (0 : R2)) ∈ K'
    convert hmem using 1
    ext <;> simp
  have hmeas : volume.real ((fun b : R2 => (1 - x) • b + (0 : R2)) '' sliceAt K' 0) ≤
      volume.real (sliceAt K' x) := measureReal_mono hsub hfin
  rw [volume_real_affine_homothet (by linarith : 0 ≤ 1 - x) (0 : R2) (sliceAt K' 0)] at hmeas
  exact hmeas

/-- For any bounded convex `K' ⊆ R3` containing `(1, (0, 0))` and any `t ≥ 0`,
`sliceArea K' (-t) ≤ (1 + t)^2 * sliceArea K' 0`. -/
theorem sliceArea_homothet_neg_le {K' : Set R3} (hKconv : Convex ℝ K')
    (hR : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K') {t : ℝ} (ht0 : 0 ≤ t)
    (hfin0 : volume (sliceAt K' 0) ≠ ⊤) :
    sliceArea K' (-t) ≤ (1 + t) ^ 2 * sliceArea K' 0 := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hsub : ((fun b : R2 => (1 + t)⁻¹ • b + (0 : R2)) '' sliceAt K' (-t)) ⊆ sliceAt K' 0 := by
    rintro _ ⟨b, hb, rfl⟩
    have hmem := hKconv hb hR (inv_nonneg.mpr h1t.le) (div_nonneg ht0 h1t.le)
      (by field_simp [h1t.ne'])
    have hrew : (1 + t)⁻¹ • (-t, b) + (t / (1 + t)) • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) =
        (0, (1 + t)⁻¹ • b + (0 : R2)) := by
      ext
      · simp; field_simp [h1t.ne']; ring
      · simp
      · simp
    rw [hrew] at hmem
    exact hmem
  have hmeas : volume.real ((fun b : R2 => (1 + t)⁻¹ • b + (0 : R2)) '' sliceAt K' (-t)) ≤
      volume.real (sliceAt K' 0) := measureReal_mono hsub hfin0
  rw [volume_real_affine_homothet (inv_nonneg.mpr h1t.le) (0 : R2) (sliceAt K' (-t))] at hmeas
  have hmul := mul_le_mul_of_nonneg_left hmeas (sq_nonneg (1 + t))
  have hcancel : (1 + t) ^ 2 * ((1 + t)⁻¹ ^ 2 * sliceArea K' (-t)) = sliceArea K' (-t) := by
    unfold sliceArea; field_simp [h1t.ne']
  unfold sliceArea at hcancel ⊢
  linarith [hcancel]

private lemma sliceAt_measure_ne_top_of_sub {K' : Set R3} {a b M : ℝ}
    (hKsub : K' ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) (x : ℝ) :
    volume (sliceAt K' x) ≠ ⊤ := by
  have hsub : sliceAt K' x ⊆ Icc (-M) M ×ˢ Icc (-M) M := fun y hy => (hKsub hy).2
  exact ((measure_mono hsub).trans_lt
    (by rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)).ne

private lemma sliceArea_integrableOn {K' : Set R3} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hKmeas : MeasurableSet K')
    (hKsub : K' ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) :
    IntervalIntegrable (fun x => sliceArea K' x) volume a b ∧
    IntervalIntegrable (fun x => x * sliceArea K' x) volume a b := by
  have hle : ∀ x : ℝ, sliceArea K' x ≤ (2 * M) ^ 2 := by
    intro x
    have hsub : sliceAt K' x ⊆ Icc (-M) M ×ˢ Icc (-M) M := fun y hy => (hKsub hy).2
    have hfin : volume (Icc (-M) M ×ˢ Icc (-M) M) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hm := measureReal_mono hsub hfin
    have hbox : volume.real (Icc (-M) M ×ˢ Icc (-M) M) = (2 * M) ^ 2 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]; ring
    unfold sliceArea
    linarith
  have hmeas_a : Measurable (fun x => sliceArea K' x) := by
    have h1 : Measurable (fun x : ℝ => (volume : Measure R2) (sliceAt K' x)) := by
      have hfun : (fun x : ℝ => (volume : Measure R2) (sliceAt K' x)) =
          fun x => ∫⁻ y : R2, K'.indicator (fun _ => (1 : ENNReal)) (x, y) := by
        funext x
        have heq : (fun y : R2 => K'.indicator (fun _ => (1 : ENNReal)) (x, y)) =
            (sliceAt K' x).indicator (fun _ => (1 : ENNReal)) := by
          funext y
          by_cases hy : (x, y) ∈ K'
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ sliceAt K' x from hy)]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ sliceAt K' x from hy)]
        have hsm : MeasurableSet (sliceAt K' x) :=
          hKmeas.preimage (measurable_const.prodMk measurable_id)
        rw [heq, lintegral_indicator hsm, setLIntegral_one]
      rw [hfun]
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hKmeas)
    exact h1.ennreal_toReal
  have h1 : IntervalIntegrable (fun x => sliceArea K' x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas_a.aestronglyMeasurable ((2 * M) ^ 2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sliceArea K' x from ENNReal.toReal_nonneg)]
        exact hle x)
  have h2 : IntervalIntegrable (fun x => x * sliceArea K' x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    let B := max |a| |b|
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_id.mul hmeas_a).aestronglyMeasurable (B * (2 * M) ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ sliceArea K' x from ENNReal.toReal_nonneg)]
        have hxB : |x| ≤ B := by
          rw [abs_le]
          constructor
          · linarith [hx.1, neg_abs_le a, le_max_left |a| |b|]
          · linarith [hx.2, le_abs_self b, le_max_right |a| |b|]
        exact mul_le_mul hxB (hle x) ENNReal.toReal_nonneg (by positivity))
  exact ⟨h1, h2⟩

/-- **Strict Positivity of the Origin Slice Area & `A(0)/12` Axial Moment Lower Bound**:
In the standard frame `K'` of any `IsMonoUnstable V G R`, `0 < sliceArea K' 0` and
`sliceArea K' 0 / 12 ≤ ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t)`. -/
theorem monoUnstable_sliceArea_zero_pos_and_balance {K' : Set R3}
    (hKconv : Convex ℝ K') (hKmeas : MeasurableSet K')
    (hR : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K')
    (hKsub : K' ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hvol : 0 < volume.real K')
    (hslice0 : ∫ x in (-1 : ℝ)..1, x * sliceArea K' x = 0) :
    0 < sliceArea K' 0 ∧
    (∫ x in (0 : ℝ)..1, x * sliceArea K' x = ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t)) ∧
    sliceArea K' 0 / 12 ≤ ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) := by
  have hint := sliceArea_integrableOn (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num) hKmeas hKsub
  have hint_pos : IntervalIntegrable (fun x => x * sliceArea K' x) volume 0 1 :=
    hint.2.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint_neg : IntervalIntegrable (fun x => x * sliceArea K' x) volume (-1) 0 :=
    hint.2.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hsplit : ∫ x in (-1 : ℝ)..1, x * sliceArea K' x =
      (∫ x in (-1 : ℝ)..0, x * sliceArea K' x) + (∫ x in (0 : ℝ)..1, x * sliceArea K' x) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hbal : ∫ x in (0 : ℝ)..1, x * sliceArea K' x = ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) := by
    have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun x => (-x) * sliceArea K' x)
    simp only [neg_neg, neg_zero] at hsub
    have hneg_eq : (fun x => (-x) * sliceArea K' x) = fun x => -(x * sliceArea K' x) := by
      funext x; ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hsub
    linarith [hsplit, hslice0, hsub]
  -- Lower bound `∫_0^1 x * sliceArea K' x ≥ sliceArea K' 0 / 12`
  have hpos_ge : sliceArea K' 0 / 12 ≤ ∫ x in (0 : ℝ)..1, x * sliceArea K' x := by
    have h12 : ∫ x in (0 : ℝ)..1, x * ((1 - x) ^ 2 * sliceArea K' 0) = sliceArea K' 0 / 12 := by
      have hfn : (fun x : ℝ => x * ((1 - x) ^ 2 * sliceArea K' 0)) =
          fun x => (x * (1 - x) ^ 2) * sliceArea K' 0 := by funext x; ring
      rw [hfn, intervalIntegral.integral_mul_const]
      have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ 2 / 2 - 2 * t ^ 3 / 3 + t ^ 4 / 4) (x * (1 - x) ^ 2) x := by
        intro x _
        have hx := hasDerivAt_id x
        have h2 := (hx.fun_pow 2).div_const 2
        have h3 := ((hx.fun_pow 3).const_mul 2).div_const 3
        have h4 := (hx.fun_pow 4).div_const 4
        exact ((h2.sub h3).add h4).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous (fun t : ℝ => t * (1 - t) ^ 2)).intervalIntegrable 0 1)]
      norm_num; ring
    rw [← h12]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) hint_pos fun x hx => ?_
    exact mul_le_mul_of_nonneg_left
      (sliceArea_homothet_pos_ge hKconv hR hx.1 hx.2 (sliceAt_measure_ne_top_of_sub hKsub x)) hx.1
  -- Prove `0 < sliceArea K' 0`: if `sliceArea K' 0 = 0`, then `A(-t) = 0` for all `t ∈ [0,1]`,
  -- hence `∫_0^1 x A(x) = 0`, hence `A(x) = 0` a.e. on `(0, 1)`, contradicting `volume.real K' > 0`.
  have hA0_pos : 0 < sliceArea K' 0 := by
    by_contra hle
    have hA0 : sliceArea K' 0 = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    have hneg_zero : ∀ t ∈ Icc (0 : ℝ) 1, sliceArea K' (-t) = 0 := by
      intro t ht
      have hu := sliceArea_homothet_neg_le hKconv hR ht.1 (sliceAt_measure_ne_top_of_sub hKsub 0)
      rw [hA0, mul_zero] at hu
      exact le_antisymm hu ENNReal.toReal_nonneg
    have hint_neg0 : ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [hneg_zero t ht, mul_zero]]
      simp
    have hint_pos0 : ∫ x in (0 : ℝ)..1, x * sliceArea K' x = 0 := by linarith [hbal, hint_neg0]
    -- Since `x * sliceArea K' x ≥ 0` on `Ioc 0 1`, `x * sliceArea K' x = 0` a.e. on `Ioc 0 1`.
    have hae_pos : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x * sliceArea K' x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hint_pos0
      have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_pos
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          mul_nonneg hx.1.le ENNReal.toReal_nonneg) hint_Ioc).mp hint_pos0
    have hae_A_pos : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), sliceArea K' x = 0 := by
      filter_upwards [hae_pos, ae_restrict_mem measurableSet_Ioc] with x hx hxm
      exact (mul_eq_zero.mp hx).resolve_left hxm.1.ne'
    have hvol_pos0 : ∫ x in (0 : ℝ)..1, sliceArea K' x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_eq_zero_of_ae hae_A_pos
    have hvol_neg0 : ∫ x in (-1 : ℝ)..0, sliceArea K' x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        have := hneg_zero (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simpa using this]
      simp
    have hvol_eq := volume_real_eq_integral_sliceArea (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num)
      hKmeas hKsub
    have hvol_split : ∫ x in (-1 : ℝ)..1, sliceArea K' x =
        (∫ x in (-1 : ℝ)..0, sliceArea K' x) + (∫ x in (0 : ℝ)..1, sliceArea K' x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint.1.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))
        (hint.1.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
    linarith [hvol_eq, hvol_split, hvol_pos0, hvol_neg0, hvol]
  exact ⟨hA0_pos, hbal, by linarith⟩

/-! ### 5. End-to-End Depth, Blocking-Height & Vertex-Count Lower Bounds -/

private lemma integral_t_one_add_sq (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * (1 + t) ^ 2 = c ^ 2 / 2 + 2 * c ^ 3 / 3 + c ^ 4 / 4 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) c,
      HasDerivAt (fun s : ℝ => s ^ 2 / 2 + 2 * s ^ 3 / 3 + s ^ 4 / 4) (t * (1 + t) ^ 2) t := by
    intro t _
    have ht := hasDerivAt_id t
    have h2 := (ht.fun_pow 2).div_const 2
    have h3 := ((ht.fun_pow 3).const_mul 2).div_const 3
    have h4 := (ht.fun_pow 4).div_const 4
    exact ((h2.add h3).add h4).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous (fun s : ℝ => s * (1 + s) ^ 2)).intervalIntegrable 0 c)]
  ring

/-- **End-to-End `1/3`-Depth Lower Bound Directly from `IsMonoUnstable V G R`**:
Every 3D full-dimensional homogeneous solid convex polyhedron with a unique unstable
equilibrium `R` has a vertex `v ∈ V` whose normalized negative axial depth satisfies
`-inner ℝ u (s • (v - G)) ≥ 1 / 3`. -/
theorem monoUnstable_exists_depth_ge_one_third {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    let s := ‖R - G‖⁻¹
    let u := s • (R - G)
    ∃ v ∈ V, (1 / 3 : ℝ) ≤ -inner ℝ u (s • (v - G)) := by
  intro s u
  by_contra hnot
  push Not at hnot
  obtain ⟨Φ, hΦR, hΦfst, hVfst, hKsub, hvol, _, hslice0⟩ := monoUnstable_standard_frame h
  let V' : Finset R3 := V.image Φ
  let K' : Set R3 := convexHull ℝ (V' : Set R3)
  have hKconv : Convex ℝ K' := convex_convexHull ℝ _
  have hKmeas : MeasurableSet K' :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V'.finite_toSet).isClosed.measurableSet
  have hRmem : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K' :=
    subset_convexHull ℝ (V' : Set R3) (by rw [← hΦR]; exact Finset.mem_image_of_mem Φ h.root_mem_finset)
  obtain ⟨hA0, _, hbal_ge⟩ :=
    monoUnstable_sliceArea_zero_pos_and_balance hKconv hKmeas hRmem hKsub hvol hslice0
  have hVne : V.Nonempty := ⟨R, h.root_mem_finset⟩
  let c : ℝ := max 0 (V.sup' hVne (fun v => -inner ℝ u (s • (v - G))))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc_lt : c < 1 / 3 := by
    refine max_lt (by norm_num) ?_
    rw [Finset.sup'_lt_iff]
    exact fun v hv => hnot v hv
  have hc1 : c ≤ 1 := by linarith
  -- For `t > c`, `sliceAt K' (-t) = ∅`, so `sliceArea K' (-t) = 0`.
  have hzero_tail : ∀ t : ℝ, c < t → sliceArea K' (-t) = 0 := by
    intro t ht
    have hem : sliceAt K' (-t) = ∅ := by
      ext y; simp only [sliceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V' (-t, y)).mp hy
      have h1 := congrArg Prod.fst hsum
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h1
      have hge : ∑ q ∈ V', w q * (-c) ≤ ∑ q ∈ V', w q * q.1 := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (hw0 q hq)
        rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
        have hsup : -inner ℝ u (s • (v - G)) ≤ c :=
          (Finset.le_sup' (fun v => -inner ℝ u (s • (v - G))) hv).trans (le_max_right _ _)
        rw [hΦfst v]; linarith
      rw [← Finset.sum_mul, hw1, one_mul] at hge
      linarith
    rw [sliceArea, hem, measureReal_empty]
  have hint_all := (sliceArea_integrableOn (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num) hKmeas hKsub).2
  have hint_neg_t : IntervalIntegrable (fun t => t * sliceArea K' (-t)) volume 0 1 := by
    have hneg : IntervalIntegrable (fun x => x * sliceArea K' x) volume (-1) 0 :=
      hint_all.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) (by norm_num))
    have hcomp := hneg.comp_sub_left (0 : ℝ)
    simp only [zero_sub, neg_neg, neg_zero] at hcomp
    have heq : (fun t : ℝ => t * sliceArea K' (-t)) = fun t => -((-t) * sliceArea K' (-t)) := by
      funext t; ring
    rw [heq]; exact hcomp.neg.symm
  have hsplit_c : ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) =
      (∫ t in (0 : ℝ)..c, t * sliceArea K' (-t)) + (∫ t in c..1, t * sliceArea K' (-t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_neg_t.mono_set (by
        rw [uIcc_of_le hc0, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (le_refl _) hc1))
      (hint_neg_t.mono_set (by
        rw [uIcc_of_le hc1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hc0 (le_refl _)))).symm
  have htail0 : ∫ t in c..1, t * sliceArea K' (-t) = 0 := by
    rw [intervalIntegral.integral_of_le hc1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [hzero_tail t ht.1, mul_zero]
  have hhead_le : ∫ t in (0 : ℝ)..c, t * sliceArea K' (-t) ≤
      (c ^ 2 / 2 + 2 * c ^ 3 / 3 + c ^ 4 / 4) * sliceArea K' 0 := by
    have hmul : ∫ t in (0 : ℝ)..c, t * ((1 + t) ^ 2 * sliceArea K' 0) =
        (c ^ 2 / 2 + 2 * c ^ 3 / 3 + c ^ 4 / 4) * sliceArea K' 0 := by
      have hfn : (fun t : ℝ => t * ((1 + t) ^ 2 * sliceArea K' 0)) =
          fun t => (t * (1 + t) ^ 2) * sliceArea K' 0 := by funext t; ring
      rw [hfn, intervalIntegral.integral_mul_const, integral_t_one_add_sq]
    rw [← hmul]
    refine intervalIntegral.integral_mono_on hc0
      (hint_neg_t.mono_set (by
        rw [uIcc_of_le hc0, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (le_refl _) hc1))
      ((by fun_prop : Continuous _).intervalIntegrable 0 c) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left
      (sliceArea_homothet_neg_le hKconv hRmem ht.1 (sliceAt_measure_ne_top_of_sub hKsub 0)) ht.1
  have hpoly_lt : c ^ 2 / 2 + 2 * c ^ 3 / 3 + c ^ 4 / 4 < 1 / 12 := by
    have h1 : c ^ 2 < (1 / 3) ^ 2 := by nlinarith
    have h2 : c ^ 3 < (1 / 3) ^ 3 := by nlinarith
    have h3 : c ^ 4 < (1 / 3) ^ 4 := by nlinarith
    linarith
  nlinarith

/-- Any blocking walk of length `≤ 3` from a unit vector `u` satisfies `-inner ℝ u w ≤ 1 / 4`. -/
theorem walk_le_three_depth {k : ℕ} {u w : E3} (hu : ‖u‖ = 1) (hk : k ≤ 3) (hw : Walk k u w) :
    -inner ℝ u w ≤ 1 / 4 := by
  cases hw with
  | nil =>
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  | cons e1 hw1 =>
    cases hw1 with
    | nil =>
      linarith [canStep_inner_nonneg e1]
    | cons e2 hw2 =>
      cases hw2 with
      | nil =>
        linarith [path2_last1 hu e1 e2]
      | cons e3 hw3 =>
        cases hw3 with
        | nil =>
          exact path3_last1 hu e1 e2 e3
        | cons _ _ =>
          omega

/-- **End-to-End Blocking-Tree Height `≥ 4` Theorem Directly from `IsMonoUnstable V G R`**:
Every 3D full-dimensional homogeneous mono-unstable convex polyhedron has a vertex `v ∈ V`
that cannot be reached from `R` by any blocking walk of length `≤ 3`. -/
theorem monoUnstable_blocking_depth_ge_four {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    ∃ v ∈ V, ∀ k ≤ 3, ¬ Nonempty (Walk k (R - G) (v - G)) := by
  obtain ⟨v, hv, hdep⟩ := monoUnstable_exists_depth_ge_one_third h
  have hRpos : 0 < ‖R - G‖ := h.root_norm_pos
  have hs_pos : 0 < ‖R - G‖⁻¹ := inv_pos.mpr hRpos
  have hu : ‖‖R - G‖⁻¹ • (R - G)‖ = 1 := (monoUnstable_normalized_walks h).1
  refine ⟨v, hv, fun k hk ⟨hw⟩ => ?_⟩
  have hle := walk_le_three_depth hu hk (walk_smul hs_pos.le hw)
  linarith

/-- **End-to-End No-Tetrahedron Theorem (`5 ≤ V.card`) Directly from `IsMonoUnstable V G R`**:
Every 3D full-dimensional homogeneous mono-unstable convex polyhedron has at least 5 vertices. -/
theorem monoUnstable_card_ge_five {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    5 ≤ V.card := by
  obtain ⟨v, hv, hno3⟩ := monoUnstable_blocking_depth_ge_four h
  obtain ⟨_, _, _, hwalks⟩ := monoUnstable_blocking_tree h
  obtain ⟨k, hk, hw⟩ := hwalks v hv
  have hk4 : 4 ≤ k := by
    by_contra hlt
    exact hno3 k (by omega) ⟨hw⟩
  omega

/-- **End-to-End No-5-Vertex Polyhedron Theorem (`6 ≤ V.card`) Directly from `IsMonoUnstable V G R`**:
Combines `OriginalDefBridge`, `BackwardTransfer.path4_last1`, and
`FullPolyhedronQuadExt.convexHull_tail_volume_moment_one_vertex` to prove end-to-end that
every 3D full-dimensional homogeneous mono-unstable convex polyhedron has at least 6 vertices! -/
theorem monoUnstable_card_ge_six {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    6 ≤ V.card := by
  classical
  by_contra hlt
  have hcard5 : V.card = 5 := by have := monoUnstable_card_ge_five h; omega
  obtain ⟨parent, hparR, hpar, _⟩ := monoUnstable_blocking_tree h
  obtain ⟨v₄, hv₄, hno3⟩ := monoUnstable_blocking_depth_ge_four h
  have hv₄_ne_R : v₄ ≠ R := fun hEq => hno3 0 (by omega) ⟨by rw [hEq]; exact Walk.nil⟩
  obtain ⟨hv₃, he4, hlt4⟩ := hpar v₄ hv₄ hv₄_ne_R
  set v₃ := parent v₄
  have hv₃_ne_R : v₃ ≠ R := fun hEq => hno3 1 (by omega) ⟨by rw [← hEq]; exact Walk.cons he4 Walk.nil⟩
  obtain ⟨hv₂, he3, hlt3⟩ := hpar v₃ hv₃ hv₃_ne_R
  set v₂ := parent v₃
  have hv₂_ne_R : v₂ ≠ R := fun hEq =>
    hno3 2 (by omega) ⟨by rw [← hEq]; exact Walk.cons he3 (Walk.cons he4 Walk.nil)⟩
  obtain ⟨hv₁, he2, hlt2⟩ := hpar v₂ hv₂ hv₂_ne_R
  set v₁ := parent v₂
  have hv₁_ne_R : v₁ ≠ R := fun hEq =>
    hno3 3 (by omega) ⟨by rw [← hEq]; exact Walk.cons he2 (Walk.cons he3 (Walk.cons he4 Walk.nil))⟩
  obtain ⟨hv₀, he1, hlt1⟩ := hpar v₁ hv₁ hv₁_ne_R
  set v₀ := parent v₁
  -- By strict norm increase, `{v₄, v₃, v₂, v₁, v₀}` are 5 pairwise distinct elements of `V`.
  have hne43 : v₄ ≠ v₃ := fun hEq => by rw [hEq] at hlt4; exact lt_irrefl _ hlt4
  have hne42 : v₄ ≠ v₂ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne41 : v₄ ≠ v₁ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne40 : v₄ ≠ v₀ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne32 : v₃ ≠ v₂ := fun hEq => by rw [hEq] at hlt3; exact lt_irrefl _ hlt3
  have hne31 : v₃ ≠ v₁ := fun hEq => by rw [hEq] at hlt3; linarith
  have hne30 : v₃ ≠ v₀ := fun hEq => by rw [hEq] at hlt3; linarith
  have hne21 : v₂ ≠ v₁ := fun hEq => by rw [hEq] at hlt2; exact lt_irrefl _ hlt2
  have hne20 : v₂ ≠ v₀ := fun hEq => by rw [hEq] at hlt2; linarith
  have hne10 : v₁ ≠ v₀ := fun hEq => by rw [hEq] at hlt1; exact lt_irrefl _ hlt1
  let S5 : Finset E3 := {v₄, v₃, v₂, v₁, v₀}
  have hS5_sub : S5 ⊆ V := by
    intro x hx
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS5_card : S5.card = 5 := by
    simp only [S5, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, hne43, hne42, hne41, hne40, hne32, hne31, hne30, hne21,
      hne20, hne10, not_false_eq_true, and_self]
  have hV_eq : S5 = V := Finset.eq_of_subset_of_card_le hS5_sub (by omega)
  have hv₀_eq_R : v₀ = R := by
    have hRmem : R ∈ S5 := hV_eq ▸ h.root_mem_finset
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hRmem
    rcases hRmem with hEq | hEq | hEq | hEq | hEq
    · exact (hv₄_ne_R hEq.symm).elim
    · exact (hv₃_ne_R hEq.symm).elim
    · exact (hv₂_ne_R hEq.symm).elim
    · exact (hv₁_ne_R hEq.symm).elim
    · exact hEq.symm
  -- Normalize and apply `path4_last1` + `convexHull_tail_volume_moment_one_vertex` at `a = 1/4`.
  let s := ‖R - G‖⁻¹
  let u := s • (R - G)
  have hs_pos : 0 < s := inv_pos.mpr h.root_norm_pos
  have hu : ‖u‖ = 1 := (monoUnstable_normalized_walks h).1
  have he1' : canStep u (s • (v₁ - G)) := by
    dsimp only [u]; rw [← hv₀_eq_R]; exact canStep_smul hs_pos.le he1
  have he2' : canStep (s • (v₁ - G)) (s • (v₂ - G)) := canStep_smul hs_pos.le he2
  have he3' : canStep (s • (v₂ - G)) (s • (v₃ - G)) := canStep_smul hs_pos.le he3
  have he4' : canStep (s • (v₃ - G)) (s • (v₄ - G)) := canStep_smul hs_pos.le he4
  have hv4_lt : -inner ℝ u (s • (v₄ - G)) < 347 / 1000 :=
    path4_last1 hu he1' he2' he3' he4'
  have hother_le : ∀ v ∈ V, v ≠ v₄ → -inner ℝ u (s • (v - G)) ≤ 1 / 4 := by
    intro v hv hne
    have hvS : v ∈ S5 := hV_eq.symm ▸ hv
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact path3_last1 hu he1' he2' he3'
    · linarith [path2_last1 hu he1' he2']
    · linarith [canStep_inner_nonneg he1']
    · rw [hv₀_eq_R, show s • (R - G) = u from rfl, real_inner_self_eq_norm_sq, hu]; norm_num
  -- Pass to standard frame `K'` and reflect `x ↦ -x` to apply `convexHull_tail_volume_moment_one_vertex`.
  obtain ⟨Φ, hΦR, hΦfst, hVfst, hKsub, hvol, _, hslice0⟩ := monoUnstable_standard_frame h
  let V' : Finset R3 := V.image Φ
  let K' : Set R3 := convexHull ℝ (V' : Set R3)
  have hKconv : Convex ℝ K' := convex_convexHull ℝ _
  have hKmeas : MeasurableSet K' :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V'.finite_toSet).isClosed.measurableSet
  have hRmem : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K' :=
    subset_convexHull ℝ (V' : Set R3) (by rw [← hΦR]; exact Finset.mem_image_of_mem Φ h.root_mem_finset)
  obtain ⟨hA0, _, hbal_ge⟩ :=
    monoUnstable_sliceArea_zero_pos_and_balance hKconv hKmeas hRmem hKsub hvol hslice0
  -- Reflected polyhedron `K_neg = refl '' K' = convexHull ℝ V_neg`, where `refl (x, y) = (-x, y)`.
  let refl : R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun _ _ => by ext <;> (simp; try ring)
      map_smul' := fun _ _ => by ext <;> simp }
  let Vneg : Finset R3 := V'.image refl
  let Kneg : Set R3 := convexHull ℝ (Vneg : Set R3)
  have hKneg_eq : Kneg = refl '' K' := by
    dsimp [Kneg, Vneg, K']
    rw [Finset.coe_image, ← LinearMap.image_convexHull refl (V' : Set R3)]
  have hslice_neg : ∀ t : ℝ, sliceArea Kneg t = sliceArea K' (-t) := by
    intro t; unfold sliceArea; congr 1
    ext y; simp only [sliceAt, mem_ofPred_eq, hKneg_eq, mem_image, refl, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨x, z⟩, hxz, hEq⟩
      have h1 : -x = t := congrArg Prod.fst hEq
      have h2 : z = y := congrArg Prod.snd hEq
      have hx : x = -t := by linarith
      subst hx; subst h2; exact hxz
    · intro hy; exact ⟨(-t, y), hy, by simp⟩
  let P : R3 := refl (Φ v₄)
  have hP_mem : P ∈ Vneg := Finset.mem_image_of_mem refl (Finset.mem_image_of_mem Φ hv₄)
  have hP_fst : P.1 = -inner ℝ u (s • (v₄ - G)) := by
    change -(Φ v₄).1 = _; rw [hΦfst v₄]
  have hP_gt : (1 / 4 : ℝ) < P.1 := by
    -- By `monoUnstable_exists_depth_ge_one_third`, some vertex has depth ≥ 1/3; every `v ≠ v₄` has ≤ 1/4!
    obtain ⟨w, hw, hwdep⟩ := monoUnstable_exists_depth_ge_one_third h
    have hw_eq : w = v₄ := by
      by_contra hne
      linarith [hother_le w hw hne]
    subst hw_eq; rw [hP_fst]; linarith
  have hP_le : P.1 ≤ 347 / 1000 := by rw [hP_fst]; exact hv4_lt.le
  have hother_neg : ∀ q ∈ Vneg, q ≠ P → q.1 ≤ 1 / 4 := by
    intro q hq hne
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨v, hv, rfl⟩
    have hvne : v ≠ v₄ := fun hEq => hne (by subst hEq; rfl)
    change -(Φ v).1 ≤ 1 / 4
    rw [hΦfst v]
    exact hother_le v hv hvne
  -- Tail integral on `[1/4, 1]` equals `quadWeight (1/4) (1/4) P.1 * sliceArea Kneg (1/4)`!
  have htail := convexHull_tail_quadRule_one_vertex Vneg hP_mem hother_neg
    (a := 1 / 4) (d := 1) (by norm_num) hP_gt (by linarith)
  -- Split `∫_0^1 t * sliceArea K' (-t)` into `[0, 1/4]` + `[1/4, 1]`.
  have hint_all := (sliceArea_integrableOn (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num) hKmeas hKsub).2
  have hint_neg_t : IntervalIntegrable (fun t => t * sliceArea K' (-t)) volume 0 1 := by
    have hneg : IntervalIntegrable (fun x => x * sliceArea K' x) volume (-1) 0 :=
      hint_all.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) (by norm_num))
    have hcomp := hneg.comp_sub_left (0 : ℝ)
    simp only [zero_sub, neg_neg, neg_zero] at hcomp
    have heq : (fun t : ℝ => t * sliceArea K' (-t)) = fun t => -((-t) * sliceArea K' (-t)) := by
      funext t; ring
    rw [heq]; exact hcomp.neg.symm
  have hsplit : ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) =
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), t * sliceArea K' (-t)) +
      (∫ t in (1 / 4 : ℝ)..1, t * sliceArea K' (-t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_neg_t.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint_neg_t.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have hhead_le : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), t * sliceArea K' (-t) ≤
      (131 / 3072 : ℝ) * sliceArea K' 0 := by
    have hmul : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), t * ((1 + t) ^ 2 * sliceArea K' 0) =
        (131 / 3072 : ℝ) * sliceArea K' 0 := by
      have hfn : (fun t : ℝ => t * ((1 + t) ^ 2 * sliceArea K' 0)) =
          fun t => (t * (1 + t) ^ 2) * sliceArea K' 0 := by funext t; ring
      rw [hfn, intervalIntegral.integral_mul_const, integral_t_one_add_sq]
      ring
    rw [← hmul]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hint_neg_t.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num)))
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 4)) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left
      (sliceArea_homothet_neg_le hKconv hRmem ht.1 (sliceAt_measure_ne_top_of_sub hKsub 0)) ht.1
  have htail_eq : ∫ t in (1 / 4 : ℝ)..1, t * sliceArea K' (-t) =
      quadWeight (1 / 4) (1 / 4) P.1 * sliceArea K' (-(1 / 4)) := by
    rw [← hslice_neg (1 / 4)]
    have hcongr : ∫ t in (1 / 4 : ℝ)..1, t * sliceArea K' (-t) =
        ∫ t in (1 / 4 : ℝ)..1, t * sliceArea Kneg t :=
      intervalIntegral.integral_congr fun t _ => by rw [hslice_neg t]
    rw [hcongr]
    exact htail
  have hqw : quadWeight (1 / 4) (1 / 4) P.1 = (P.1 - 1 / 4) * (P.1 + 3 / 4) / 12 := by
    have hpos : 0 < P.1 - 1 / 4 := by linarith
    have hF0 : quadF (1 / 4) (1 / 4) = 0 := by unfold quadF; norm_num
    have hFpos : 0 < quadF (1 / 4) P.1 := by
      unfold quadF
      exact Real.sqrt_pos.mpr (by positivity)
    have hsec : secIntercept (1 / 4) (1 / 4) P.1 = 1 / 4 := by
      unfold secIntercept
      rw [if_pos hP_gt, hF0, mul_zero, sub_zero, sub_zero]
      field_simp [hFpos.ne']
    have h1 : 0 ≤ (P.1 - 1 / 4) ^ 3 * (P.1 + 3 * (1 / 4)) := by positivity
    unfold quadWeight
    rw [if_pos hP_gt, hsec]
    unfold quadF
    rw [Real.sq_sqrt h1]
    field_simp [hpos.ne']
  have hqw_le : quadWeight (1 / 4) (1 / 4) P.1 ≤ (347 / 1000 - 1 / 4) * (347 / 1000 + 3 / 4) / 12 := by
    rw [hqw]; nlinarith
  have hA14_le : sliceArea K' (-(1 / 4)) ≤ (25 / 16 : ℝ) * sliceArea K' 0 := by
    have := sliceArea_homothet_neg_le hKconv hRmem (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (sliceAt_measure_ne_top_of_sub hKsub 0)
    linarith [show (1 + (1 / 4 : ℝ)) ^ 2 = 25 / 16 by norm_num]
  have hqw_nn : 0 ≤ quadWeight (1 / 4) (1 / 4) P.1 := by rw [hqw]; nlinarith
  have htail_le : ∫ t in (1 / 4 : ℝ)..1, t * sliceArea K' (-t) ≤
      ((347 / 1000 - 1 / 4) * (347 / 1000 + 3 / 4) / 12) * ((25 / 16 : ℝ) * sliceArea K' 0) := by
    rw [htail_eq]
    exact mul_le_mul hqw_le hA14_le ENNReal.toReal_nonneg (by norm_num)
  nlinarith

end Lean13.Master

#print axioms Lean13.Master.exists_orthonormal_rotMap
#print axioms Lean13.Master.monoUnstable_standard_frame
#print axioms Lean13.Master.sliceArea_homothet_pos_ge
#print axioms Lean13.Master.sliceArea_homothet_neg_le
#print axioms Lean13.Master.monoUnstable_sliceArea_zero_pos_and_balance
#print axioms Lean13.Master.monoUnstable_exists_depth_ge_one_third
#print axioms Lean13.Master.walk_le_three_depth
#print axioms Lean13.Master.monoUnstable_blocking_depth_ge_four
#print axioms Lean13.Master.monoUnstable_card_ge_five
#print axioms Lean13.Master.monoUnstable_card_ge_six
