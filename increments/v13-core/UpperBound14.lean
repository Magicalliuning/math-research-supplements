import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import OriginalDefBridge
import MasterV13Theorem

/-!
# Formal 14-Vertex Upper Bound (`UpperBound14.lean`)

Establishes the **first end-to-end Lean 4.33.1 formal proof of the sharp upper bound `V_U ≤ 14`**
directly under the exact original 3D Lebesgue volume-centroid geometric definition
`Lean13.OriginalDef.IsMonoUnstable V G R`:

> **`exists_monoUnstable_card_14`**:
> `∃ (V : Finset E3) (G R : E3), V.card = 14 ∧ IsMonoUnstable V G R`.

## Construction & Proof Architecture
We formalize the width-one 14-vertex integer lattice polytope in `[0, 89] × [0, 86] × [0, 1]`
(12 base vertices at `z = 0`, 2 lifted vertices `v₇ = (86, 58, 1)` and `v₉ = (53, 85, 1)`):
1. **Exact 3D Standard Simplex & Arbitrary Tetrahedron Integrals**
   (`volume_stdSimplex3`, `integral_stdSimplex3_fst`, `tet_volume_and_moment`):
   Computes `volume.real Δ₃ = 1 / 6` and `∫ u in Δ₃, u_i = 1 / 24` via iterated Fubini +
   coordinate-swap measure preservation, then pushes forward by the affine map
   `u ↦ a + u₁(b - a) + u₂(c - a) + u₃(d - a)` to prove for every nondegenerate tetrahedron
   `T = convexHull ℝ {a, b, c, d}`:
   - `volume.real T = |det(b - a, c - a, d - a)| / 6`,
   - `∫ p in T, p_coord = (|det| / 6) * ((a_coord + b_coord + c_coord + d_coord) / 4)`.
2. **Exact 11-Tetrahedron Central-Fan Triangulation from `v₀ = (1, 11, 0)`**:
   Using all 15 facet half-spaces `f_m(p) ≤ d_m` (`m : Fin 15`), where `F₀..F₃` meet at `v₀`
   and `F₄..F₁₄` are the 11 far triangular facets:
   - `K_R3 = ⋃ k : Fin 11, T k` (each `p ∈ K_R3 \ {v₀}` projects radially from `v₀` onto the
     far facet maximizing `λ_k(p) = (f_{k+4}(p) - f_{k+4}(v₀)) / gap_k`, where the 3 adjacent
     facets yield exact nonnegative linear barycentric weights).
   - `∀ j ≠ k, volume (T j ∩ T k) = 0` (every overlap lies in the proper affine hyperplane
     `λ_j(p) = λ_k(p)`, which has 3D Lebesgue measure zero).
   - Summing over `Fin 11` gives `volume.real K = 7924 / 3 > 0` and exact uniform centroid
     `G = (1602495 / 31696, 1599441 / 31696, 9931 / 31696)` with `∫ p in K, (p - G) ∂volE3 = 0`.
3. **Exact Unique Unstable Equilibrium**:
   - `v₀ = (1, 11, 0)` satisfies `inner ℝ (v₀ - G) (v_i - v₀) < 0` for all `i ≠ 0`.
   - Every other vertex `v_i` (`i ≠ 0`) has an explicit blocking neighbor `v_{par i} ≠ v_i` with
     `0 ≤ inner ℝ (v_i - G) (v_{par i} - v_i)`, ruling out any second local maximum on `K`.
-/

noncomputable section
namespace Lean13.Upper14

open Real Set MeasureTheory intervalIntegral
open scoped BigOperators
open Lean13.OriginalDef
open Lean13.Master

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev R3 := ℝ × (ℝ × ℝ)
abbrev R2 := ℝ × ℝ

/-! ### 1. Exact Volume & Coordinate Moments of the Standard 3-Simplex `Δ₃` -/

def stdSimplex3 : Set R3 :=
  { u : R3 | 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ u.1 + u.2.1 + u.2.2 ≤ 1 }

lemma isClosed_stdSimplex3 : IsClosed stdSimplex3 := by
  have h1 : IsClosed { u : R3 | (0 : ℝ) ≤ u.1 } :=
    isClosed_le continuous_const continuous_fst
  have h2 : IsClosed { u : R3 | (0 : ℝ) ≤ u.2.1 } :=
    isClosed_le continuous_const (continuous_fst.comp continuous_snd)
  have h3 : IsClosed { u : R3 | (0 : ℝ) ≤ u.2.2 } :=
    isClosed_le continuous_const (continuous_snd.comp continuous_snd)
  have h4 : IsClosed { u : R3 | u.1 + u.2.1 + u.2.2 ≤ (1 : ℝ) } :=
    isClosed_le ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma measurableSet_stdSimplex3 : MeasurableSet stdSimplex3 :=
  isClosed_stdSimplex3.measurableSet

lemma stdSimplex3_subset_unitBox :
    stdSimplex3 ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro u hu
  rcases hu with ⟨h1, h2, h3, hsum⟩
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩⟩

private lemma volume_real_rightTri2 {r : ℝ} (hr : 0 ≤ r) :
    volume.real { y : R2 | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ r } = r ^ 2 / 2 := by
  let T : Set R2 := { y : R2 | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ r }
  have hTcl : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hTmeas : MeasurableSet T := hTcl.measurableSet
  have hTsub : T ⊆ Icc 0 r ×ˢ Icc 0 r := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩
  have hTfin : volume T ≠ ⊤ := by
    refine ((measure_mono hTsub).trans_lt ?_).ne
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hvol_int : volume.real T = ∫ y in T, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hvol_int, ← MeasureTheory.integral_indicator hTmeas]
  have hint : Integrable (T.indicator fun _ : R2 => (1 : ℝ)) (volume : Measure R2) :=
    (integrableOn_const (hs := hTfin) (C := (1 : ℝ))).integrable_indicator hTmeas
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ x : ℝ, ∫ z : ℝ, T.indicator (fun _ => (1 : ℝ)) (x, z) =
      (Icc 0 r).indicator (fun t => r - t) x := by
    intro x
    by_cases hx : x ∈ Icc 0 r
    · rw [Set.indicator_of_mem hx]
      have hsec : (fun z : ℝ => T.indicator (fun _ => (1 : ℝ)) (x, z)) =
          (Icc 0 (r - x)).indicator (fun _ => (1 : ℝ)) := by
        funext z
        by_cases hz : 0 ≤ z ∧ z ≤ r - x
        · rw [Set.indicator_of_mem (show (x, z) ∈ T from ⟨hx.1, hz.1, by linarith⟩),
            Set.indicator_of_mem (show z ∈ Icc 0 (r - x) from hz)]
        · rw [Set.indicator_of_notMem (fun (h : (x, z) ∈ T) => hz ⟨h.2.1, by linarith [h.2.2]⟩),
            Set.indicator_of_notMem (show z ∉ Icc 0 (r - x) from hz)]
      rw [hsec, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hx.2]), sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun z : ℝ => T.indicator (fun _ => (1 : ℝ)) (x, z)) = fun _ => (0 : ℝ) := by
        funext z
        rw [Set.indicator_of_notMem (fun (h : (x, z) ∈ T) => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩)]
      rw [hzero, MeasureTheory.integral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr]
  have hF : ∀ t ∈ uIcc 0 r, HasDerivAt (fun s : ℝ => r * s - s ^ 2 / 2) (r - t) t := by
    intro t _
    have ht := hasDerivAt_id t
    exact ((ht.const_mul r).sub ((ht.fun_pow 2).div_const 2)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.sub continuous_id).intervalIntegrable 0 r)]
  ring

private lemma integral_stdSimplex3_fn (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ u in stdSimplex3, f u.1 = ∫ x in (0 : ℝ)..1, f x * ((1 - x) ^ 2 / 2) := by
  have hfin : volume stdSimplex3 ≠ ⊤ := by
    refine ((measure_mono stdSimplex3_subset_unitBox).trans_lt ?_).ne
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top
      (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
  have hcomp : IsCompact stdSimplex3 :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      isClosed_stdSimplex3 stdSimplex3_subset_unitBox
  have hint_on : IntegrableOn (fun u : R3 => f u.1) stdSimplex3 volume :=
    (hf.comp continuous_fst).continuousOn.integrableOn_compact hcomp
  have hint : Integrable (stdSimplex3.indicator fun u : R3 => f u.1) (volume : Measure R3) :=
    hint_on.integrable_indicator measurableSet_stdSimplex3
  rw [← MeasureTheory.integral_indicator measurableSet_stdSimplex3, Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ x : ℝ, ∫ y : R2, stdSimplex3.indicator (fun u : R3 => f u.1) (x, y) =
      (Icc (0 : ℝ) 1).indicator (fun t => f t * ((1 - t) ^ 2 / 2)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      let Tx : Set R2 := { y : R2 | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 1 - x }
      have hTxm : MeasurableSet Tx :=
        ((isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet
      have hsec : (fun y : R2 => stdSimplex3.indicator (fun u : R3 => f u.1) (x, y)) =
          Tx.indicator (fun _ => f x) := by
        funext y
        by_cases hy : y ∈ Tx
        · rw [Set.indicator_of_mem (show (x, y) ∈ stdSimplex3 from ⟨hx.1, hy.1, hy.2.1, by linarith [hy.2.2]⟩),
            Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (fun h => hy ⟨h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩),
            Set.indicator_of_notMem hy]
      rw [hsec, MeasureTheory.integral_indicator hTxm, setIntegral_const, smul_eq_mul,
        volume_real_rightTri2 (by linarith [hx.2]), mul_comm]
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : R2 => stdSimplex3.indicator (fun u : R3 => f u.1) (x, y)) = fun _ => (0 : ℝ) := by
        funext y
        rw [Set.indicator_of_notMem
          (fun (h : (x, y) ∈ stdSimplex3) => hx ⟨h.1, by linarith [h.2.1, h.2.2.1, h.2.2.2]⟩)]
      rw [hzero, MeasureTheory.integral_zero]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

lemma volume_real_stdSimplex3 : volume.real stdSimplex3 = 1 / 6 := by
  have h1 : volume.real stdSimplex3 = ∫ u in stdSimplex3, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, integral_stdSimplex3_fn (fun _ => 1) continuous_const]
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t / 2 - t ^ 2 / 2 + t ^ 3 / 6) (1 * ((1 - x) ^ 2 / 2)) x := by
    intro x _
    have hx := hasDerivAt_id x
    exact (((hx.div_const 2).sub ((hx.fun_pow 2).div_const 2)).add
      ((hx.fun_pow 3).div_const 6)).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun t : ℝ => 1 * ((1 - t) ^ 2 / 2)).intervalIntegrable 0 1)]
  norm_num

lemma integral_stdSimplex3_fst : ∫ u in stdSimplex3, u.1 = 1 / 24 := by
  rw [integral_stdSimplex3_fn (fun x => x) continuous_id]
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 2 / 4 - t ^ 3 / 3 + t ^ 4 / 8) (x * ((1 - x) ^ 2 / 2)) x := by
    intro x _
    have hx := hasDerivAt_id x
    exact ((((hx.fun_pow 2).div_const 4).sub ((hx.fun_pow 3).div_const 3)).add
      ((hx.fun_pow 4).div_const 8)).congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun t : ℝ => t * ((1 - t) ^ 2 / 2)).intervalIntegrable 0 1)]
  norm_num

private lemma integral_stdSimplex3_swap (L : R3 ≃ₗ[ℝ] R3) (hdet : |LinearMap.det L.toLinearMap| = 1)
    (himg : L ⁻¹' stdSimplex3 = stdSimplex3) (g : R3 → ℝ) (hg : Continuous g) :
    ∫ u in stdSimplex3, g (L u) = ∫ u in stdSimplex3, g u := by
  have hLm : Measurable (L : R3 → R3) := L.toContinuousLinearEquiv.continuous.measurable
  have hmp : MeasurePreserving L (volume : Measure R3) (volume : Measure R3) := by
    refine ⟨hLm, ?_⟩
    ext S hS
    rw [Measure.map_apply hLm hS]
    have hpre : L ⁻¹' S = L.symm.toLinearMap '' S := by
      ext x; simp only [mem_preimage, mem_image, LinearEquiv.coe_toLinearMap]
      exact ⟨fun hx => ⟨L x, hx, L.symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ => by rw [← hxy, L.apply_symm_apply]; exact hy⟩
    have hds : |LinearMap.det L.symm.toLinearMap| = 1 := by
      have hmul : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
        have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => by simp
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at hmul
      have habs : |LinearMap.det L.toLinearMap| * |LinearMap.det L.symm.toLinearMap| = 1 := by
        rw [← abs_mul, hmul, abs_one]
      rw [hdet, one_mul] at habs
      exact habs
    rw [hpre, volume_image_linear_R3, hds, ENNReal.ofReal_one, one_mul]
  have hind := setIntegral_map (μ := (volume : Measure R3)) measurableSet_stdSimplex3
    (f := g) hg.aestronglyMeasurable hLm.aemeasurable
  rw [hmp.map_eq, himg] at hind
  exact hind.symm

private lemma det_linearMap_R3 (L : R3 →ₗ[ℝ] R3) :
    LinearMap.det L =
      (L (1, (0, 0))).1 * ((L (0, (1, 0))).2.1 * (L (0, (0, 1))).2.2 -
        (L (0, (0, 1))).2.1 * (L (0, (1, 0))).2.2) -
      (L (0, (1, 0))).1 * ((L (1, (0, 0))).2.1 * (L (0, (0, 1))).2.2 -
        (L (0, (0, 1))).2.1 * (L (1, (0, 0))).2.2) +
      (L (0, (0, 1))).1 * ((L (1, (0, 0))).2.1 * (L (0, (1, 0))).2.2 -
        (L (0, (1, 0))).2.1 * (L (1, (0, 0))).2.2) := by
  let e : R3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun f => (f 0, (f 1, f 2))
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext i; fin_cases i <;> simp }
  let Lpi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  rw [← LinearMap.det_conj L e]
  change LinearMap.det Lpi = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), Matrix.det_fin_three]
  have hM : ∀ i j : Fin 3,
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) Lpi i j =
        Lpi (Pi.single j 1) i := by
    intro i j; rw [LinearMap.toMatrix_apply]; simp [Pi.basisFun_apply]
  simp_rw [hM]
  have he0 : e.symm (Pi.single (0 : Fin 3) 1) = (1, (0, 0)) := by ext <;> simp [e]
  have he1 : e.symm (Pi.single (1 : Fin 3) 1) = (0, (1, 0)) := by ext <;> simp [e]
  have he2 : e.symm (Pi.single (2 : Fin 3) 1) = (0, (0, 1)) := by ext <;> simp [e]
  simp only [Lpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he0, he1, he2, e,
    LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma integral_stdSimplex3_snd_fst : ∫ u in stdSimplex3, u.2.1 = 1 / 24 := by
  let L : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun p => (p.2.1, (p.1, p.2.2))
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext <;> simp }
  have hdet : |LinearMap.det L.toLinearMap| = 1 := by
    rw [det_linearMap_R3]; simp [L]
  have himg : L ⁻¹' stdSimplex3 = stdSimplex3 := by
    ext u; simp only [mem_preimage, stdSimplex3, mem_ofPred_eq, L, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor <;> rintro ⟨h1, h2, h3, hs⟩ <;> exact ⟨h2, h1, h3, by linarith⟩
  have h := integral_stdSimplex3_swap L hdet himg Prod.fst continuous_fst
  simpa [L, integral_stdSimplex3_fst] using h

lemma integral_stdSimplex3_snd_snd : ∫ u in stdSimplex3, u.2.2 = 1 / 24 := by
  let L : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun p => (p.2.2, (p.2.1, p.1))
      invFun := fun p => (p.2.2, (p.2.1, p.1))
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext <;> simp }
  have hdet : |LinearMap.det L.toLinearMap| = 1 := by
    rw [det_linearMap_R3]; simp [L]
  have himg : L ⁻¹' stdSimplex3 = stdSimplex3 := by
    ext u; simp only [mem_preimage, stdSimplex3, mem_ofPred_eq, L, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor <;> rintro ⟨h1, h2, h3, hs⟩ <;> exact ⟨h3, h2, h1, by linarith⟩
  have h := integral_stdSimplex3_swap L hdet himg Prod.fst continuous_fst
  simpa [L, integral_stdSimplex3_fst] using h

/-! ### 2. Exact Volume & Coordinate Moments of Any Nondegenerate Tetrahedron in `R3` -/

def det3 (u v w : R3) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - w.2.1 * v.2.2) -
  v.1 * (u.2.1 * w.2.2 - w.2.1 * u.2.2) +
  w.1 * (u.2.1 * v.2.2 - v.2.1 * u.2.2)

private lemma measurePreserving_add_left_R3 (c : R3) :
    MeasurePreserving (fun z : R3 => c + z) (volume : Measure R3) (volume : Measure R3) := by
  have h1 := measurePreserving_add_left (volume : Measure ℝ) c.1
  have h2 := measurePreserving_add_left (volume : Measure ℝ) c.2.1
  have h3 := measurePreserving_add_left (volume : Measure ℝ) c.2.2
  exact h1.prod (h2.prod h3)

/-- Exact volume and coordinate-moment formulas for any nondegenerate 3D tetrahedron
`T = convexHull ℝ {a, b, c, d}` in `R3`. -/
theorem tet_volume_and_moments (a b c d : R3)
    (hD : det3 (b - a) (c - a) (d - a) ≠ 0) :
    let T : Set R3 := convexHull ℝ ({a, b, c, d} : Set R3)
    let D : ℝ := det3 (b - a) (c - a) (d - a)
    volume.real T = |D| / 6 ∧
    (∫ p in T, p.1 = (|D| / 6) * ((a.1 + b.1 + c.1 + d.1) / 4)) ∧
    (∫ p in T, p.2.1 = (|D| / 6) * ((a.2.1 + b.2.1 + c.2.1 + d.2.1) / 4)) ∧
    (∫ p in T, p.2.2 = (|D| / 6) * ((a.2.2 + b.2.2 + c.2.2 + d.2.2) / 4)) := by
  intro T D
  let L : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => u.1 • (b - a) + u.2.1 • (c - a) + u.2.2 • (d - a)
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun r u => by ext <;> simp <;> ring }
  have hLdet : LinearMap.det L = D := by
    rw [det_linearMap_R3]
    have h1 : L (1, (0, 0)) = b - a := by ext <;> simp [L]
    have h2 : L (0, (1, 0)) = c - a := by ext <;> simp [L]
    have h3 : L (0, (0, 1)) = d - a := by ext <;> simp [L]
    rw [h1, h2, h3]; rfl
  have hLbij : Function.Bijective L := by
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h1 : u.1 * (b.1 - a.1) + u.2.1 * (c.1 - a.1) + u.2.2 * (d.1 - a.1) = 0 := by
        simpa [L] using congrArg Prod.fst hu
      have h2 : u.1 * (b.2.1 - a.2.1) + u.2.1 * (c.2.1 - a.2.1) + u.2.2 * (d.2.1 - a.2.1) = 0 := by
        simpa [L] using congrArg (fun p : R3 => p.2.1) hu
      have h3 : u.1 * (b.2.2 - a.2.2) + u.2.1 * (c.2.2 - a.2.2) + u.2.2 * (d.2.2 - a.2.2) = 0 := by
        simpa [L] using congrArg (fun p : R3 => p.2.2) hu
      have hu1 : D * u.1 = 0 := by
        dsimp [D, det3]
        linear_combination ((c.2.1 - a.2.1) * (d.2.2 - a.2.2) - (d.2.1 - a.2.1) * (c.2.2 - a.2.2)) * h1 -
          ((c.1 - a.1) * (d.2.2 - a.2.2) - (d.1 - a.1) * (c.2.2 - a.2.2)) * h2 +
          ((c.1 - a.1) * (d.2.1 - a.2.1) - (d.1 - a.1) * (c.2.1 - a.2.1)) * h3
      have hu2 : D * u.2.1 = 0 := by
        dsimp [D, det3]
        linear_combination -((b.2.1 - a.2.1) * (d.2.2 - a.2.2) - (d.2.1 - a.2.1) * (b.2.2 - a.2.2)) * h1 +
          ((b.1 - a.1) * (d.2.2 - a.2.2) - (d.1 - a.1) * (b.2.2 - a.2.2)) * h2 -
          ((b.1 - a.1) * (d.2.1 - a.2.1) - (d.1 - a.1) * (b.2.1 - a.2.1)) * h3
      have hu3 : D * u.2.2 = 0 := by
        dsimp [D, det3]
        linear_combination ((b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (c.2.1 - a.2.1) * (b.2.2 - a.2.2)) * h1 -
          ((b.1 - a.1) * (c.2.2 - a.2.2) - (c.1 - a.1) * (b.2.2 - a.2.2)) * h2 +
          ((b.1 - a.1) * (c.2.1 - a.2.1) - (c.1 - a.1) * (b.2.1 - a.2.1)) * h3
      ext
      · exact (mul_eq_zero.mp hu1).resolve_left hD
      · exact (mul_eq_zero.mp hu2).resolve_left hD
      · exact (mul_eq_zero.mp hu3).resolve_left hD
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Le : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofBijective L hLbij
  have hLe_apply : ∀ u, Le u = L u := fun _ => rfl
  have hLedet : LinearMap.det Le.toLinearMap = D := hLdet
  have hT_eq : T = (fun z : R3 => a + z) '' (L '' stdSimplex3) := by
    ext p
    simp only [mem_image]
    constructor
    · intro hp
      dsimp only [T] at hp
      rw [convexHull_eq] at hp
      rcases hp with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
      classical
      let u1 : ℝ := ∑ i ∈ t, if z i = b then w i else 0
      let u2 : ℝ := ∑ i ∈ t, if z i = c ∧ z i ≠ b then w i else 0
      let u3 : ℝ := ∑ i ∈ t, if z i = d ∧ z i ≠ b ∧ z i ≠ c then w i else 0
      have hu1 : 0 ≤ u1 := Finset.sum_nonneg fun i hi => by split_ifs <;> linarith [hw0 i hi]
      have hu2 : 0 ≤ u2 := Finset.sum_nonneg fun i hi => by split_ifs <;> linarith [hw0 i hi]
      have hu3 : 0 ≤ u3 := Finset.sum_nonneg fun i hi => by split_ifs <;> linarith [hw0 i hi]
      have hsum : u1 + u2 + u3 ≤ 1 := by
        rw [← hw1]
        have hle : u1 + u2 + u3 = ∑ i ∈ t, ((if z i = b then w i else 0) +
            (if z i = c ∧ z i ≠ b then w i else 0) +
            (if z i = d ∧ z i ≠ b ∧ z i ≠ c then w i else 0)) := by
          simp only [u1, u2, u3, Finset.sum_add_distrib]
        rw [hle]
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hb : z i = b
        · rw [if_pos hb, if_neg (fun h => h.2 hb), if_neg (fun h => h.2.1 hb)]; linarith
        · by_cases hc : z i = c
          · rw [if_neg hb, if_pos ⟨hc, hb⟩, if_neg (fun h => h.2.2 hc)]; linarith
          · by_cases hd : z i = d
            · rw [if_neg hb, if_neg (fun h => hc h.1), if_pos ⟨hd, hb, hc⟩]; linarith
            · rw [if_neg hb, if_neg (fun h => hc h.1), if_neg (fun h => hd h.1)]; linarith [hw0 i hi]
      refine ⟨L (u1, (u2, u3)), ⟨(u1, (u2, u3)), ⟨hu1, hu2, hu3, hsum⟩, rfl⟩, ?_⟩
      have hpt : t.centerMass w z = ∑ i ∈ t, w i • z i := by
        rw [Finset.centerMass_eq_of_sum_1 t z hw1]
      rw [hpt]
      have hdecomp : ∑ i ∈ t, w i • z i - a = ∑ i ∈ t, w i • (z i - a) := by
        have ha : a = (∑ i ∈ t, w i) • a := by rw [hw1, one_smul]
        conv_lhs => rhs; rw [ha]
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub]
      suffices hdiff : L (u1, (u2, u3)) = ∑ i ∈ t, w i • (z i - a) by
        rw [hdiff, ← hdecomp]; abel
      dsimp [L]
      rw [Finset.sum_smul, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hzi := hz i hi
      simp only [mem_insert_iff, mem_singleton_iff] at hzi
      by_cases hb : z i = b
      · rw [if_pos hb, if_neg (fun h => h.2 hb), if_neg (fun h => h.2.1 hb), hb]; simp
      · by_cases hc : z i = c
        · rw [if_neg hb, if_pos ⟨hc, hb⟩, if_neg (fun h => h.2.2 hc), hc]; simp
        · by_cases hd : z i = d
          · rw [if_neg hb, if_neg (fun h => hc h.1), if_pos ⟨hd, hb, hc⟩, hd]; simp
          · have ha_eq : z i = a := by
              rcases hzi with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
            rw [if_neg hb, if_neg (fun h => hc h.1), if_neg (fun h => hd h.1), ha_eq]; simp
    · rintro ⟨_, ⟨u, ⟨hu1, hu2, hu3, hsum⟩, rfl⟩, rfl⟩
      have h0 : 0 ≤ 1 - u.1 - u.2.1 - u.2.2 := by linarith
      have hmem : (1 - u.1 - u.2.1 - u.2.2) • a + u.1 • b + u.2.1 • c + u.2.2 • d ∈ T := by
        have h1 : a ∈ T := subset_convexHull ℝ _ (by simp)
        have h2 : b ∈ T := subset_convexHull ℝ _ (by simp)
        have h3 : c ∈ T := subset_convexHull ℝ _ (by simp)
        have h4 : d ∈ T := subset_convexHull ℝ _ (by simp)
        have hconv : Convex ℝ T := convex_convexHull ℝ _
        let w : Fin 4 → ℝ := ![1 - u.1 - u.2.1 - u.2.2, u.1, u.2.1, u.2.2]
        let pts : Fin 4 → R3 := ![a, b, c, d]
        have hcm := hconv.sum_mem (t := Finset.univ) (w := w) (z := pts)
          (fun i _ => by fin_cases i <;> simp [w, h0, hu1, hu2, hu3])
          (by simp [Fin.sum_univ_four, w]; ring)
          (fun i _ => by fin_cases i <;> simp [pts, h1, h2, h3, h4])
        simpa [Fin.sum_univ_four, w, pts, add_assoc] using hcm
      convert hmem using 1
      dsimp [L]; ext <;> simp <;> ring
  have hDpos : 0 < |D| := abs_pos.mpr hD
  have hL_vol : volume.real (L '' stdSimplex3) = |D| / 6 := by
    rw [Measure.real, volume_image_linear_R3, hLdet, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg D)]
    change |D| * volume.real stdSimplex3 = |D| / 6
    rw [volume_real_stdSimplex3]; ring
  have hT_vol : volume.real T = |D| / 6 := by
    rw [hT_eq, Measure.real]
    have hLcl : MeasurableSet (L '' stdSimplex3) := by
      have hcomp := ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
        isClosed_stdSimplex3 stdSimplex3_subset_unitBox).image Le.toContinuousLinearEquiv.continuous
      exact hcomp.isClosed.measurableSet
    have himg : (fun z : R3 => a + z) '' (L '' stdSimplex3) =
        (fun z : R3 => (-a) + z) ⁻¹' (L '' stdSimplex3) := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ => by rw [← hy]; simpa using hz,
        fun hy => ⟨(-a) + y, hy, by simp⟩⟩
    rw [himg, (measurePreserving_add_left_R3 (-a)).measure_preimage hLcl.nullMeasurableSet]
    exact hL_vol
  -- General linear functional integral on `T`: `∫ p in T, f p = |D| * ∫ u in Δ₃, f (a + L u)`
  have hint_lin : ∀ (f : R3 → ℝ), Continuous f →
      ∫ p in T, f p = |D| * ∫ u in stdSimplex3, f (a + L u) := by
    intro f hf
    have hLcl : MeasurableSet (L '' stdSimplex3) :=
      (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
        isClosed_stdSimplex3 stdSimplex3_subset_unitBox).image
          Le.toContinuousLinearEquiv.continuous).isClosed.measurableSet
    have hTcl : MeasurableSet T := by
      rw [hT_eq]
      exact ((((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
        isClosed_stdSimplex3 stdSimplex3_subset_unitBox).image
          Le.toContinuousLinearEquiv.continuous).image
            (continuous_const.add continuous_id)).isClosed.measurableSet
    have htr := measurePreserving_add_left_R3 a
    have h1 := setIntegral_map (μ := (volume : Measure R3)) (g := fun z : R3 => a + z) hTcl
      hf.aestronglyMeasurable (continuous_const.add continuous_id).measurable.aemeasurable
    rw [htr.map_eq] at h1
    have hpre1 : (fun z : R3 => a + z) ⁻¹' T = L '' stdSimplex3 := by
      rw [hT_eq]
      ext z; simp only [mem_preimage, mem_image]
      exact ⟨fun ⟨y, hy, hyz⟩ => by have : y = z := add_left_cancel hyz; rwa [← this],
        fun hz => ⟨z, hz, rfl⟩⟩
    rw [hpre1] at h1
    -- Push forward by `Le`
    have hLmeas : Measurable (Le : R3 → R3) := Le.toContinuousLinearEquiv.continuous.measurable
    have hmp : Measure.map Le (volume : Measure R3) = ENNReal.ofReal |D|⁻¹ • (volume : Measure R3) := by
      ext S hS
      rw [Measure.map_apply hLmeas hS, Measure.smul_apply, smul_eq_mul]
      have hpre : Le ⁻¹' S = Le.symm.toLinearMap '' S := by
        ext x; simp only [mem_preimage, mem_image, LinearEquiv.coe_toLinearMap]
        exact ⟨fun hx => ⟨Le x, hx, Le.symm_apply_apply x⟩,
          fun ⟨y, hy, hxy⟩ => by rw [← hxy, Le.apply_symm_apply]; exact hy⟩
      have hdsymm : |LinearMap.det Le.symm.toLinearMap| = |D|⁻¹ := by
        have hmul : LinearMap.det (Le.toLinearMap.comp Le.symm.toLinearMap) = 1 := by
          have : Le.toLinearMap.comp Le.symm.toLinearMap = LinearMap.id :=
            LinearMap.ext fun x => by simp
          rw [this, LinearMap.det_id]
        rw [LinearMap.det_comp, hLedet] at hmul
        have habs : |D| * |LinearMap.det Le.symm.toLinearMap| = 1 := by
          rw [← abs_mul, hmul, abs_one]
        field_simp [hDpos.ne']
        linarith
      rw [hpre, volume_image_linear_R3, hdsymm]
    have h2 := setIntegral_map (μ := (volume : Measure R3)) (g := (Le : R3 → R3)) hLcl
      (f := fun z : R3 => f (a + z))
      (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable hLmeas.aemeasurable
    have hpre2 : Le ⁻¹' (L '' stdSimplex3) = stdSimplex3 := Le.injective.preimage_image stdSimplex3
    rw [hpre2, hmp, Measure.restrict_smul, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hDpos.le), smul_eq_mul] at h2
    have hcancel : |D| * (|D|⁻¹ * ∫ z in L '' stdSimplex3, f (a + z)) =
        ∫ z in L '' stdSimplex3, f (a + z) := by
      rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
    rw [h1, ← hcancel, h2]
    rfl
  have hcomp_std : IsCompact stdSimplex3 :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      isClosed_stdSimplex3 stdSimplex3_subset_unitBox
  have hint_c : ∀ c : ℝ, IntegrableOn (fun _ : R3 => c) stdSimplex3 volume := fun c =>
    continuous_const.continuousOn.integrableOn_compact hcomp_std
  have hint_1 : IntegrableOn (fun u : R3 => u.1) stdSimplex3 volume :=
    continuous_fst.continuousOn.integrableOn_compact hcomp_std
  have hint_2 : IntegrableOn (fun u : R3 => u.2.1) stdSimplex3 volume :=
    (continuous_fst.comp continuous_snd).continuousOn.integrableOn_compact hcomp_std
  have hint_3 : IntegrableOn (fun u : R3 => u.2.2) stdSimplex3 volume :=
    (continuous_snd.comp continuous_snd).continuousOn.integrableOn_compact hcomp_std
  have heval : ∀ (k0 k1 k2 k3 : ℝ),
      ∫ u in stdSimplex3, (k0 + u.1 * (k1 - k0) + u.2.1 * (k2 - k0) + u.2.2 * (k3 - k0)) =
        (k0 + k1 + k2 + k3) / 24 := by
    intro k0 k1 k2 k3
    have i0 : IntegrableOn (fun _ : R3 => k0) stdSimplex3 volume := hint_c k0
    have i1 : IntegrableOn (fun u : R3 => u.1 * (k1 - k0)) stdSimplex3 volume := hint_1.mul_const _
    have i2 : IntegrableOn (fun u : R3 => u.2.1 * (k2 - k0)) stdSimplex3 volume := hint_2.mul_const _
    have i3 : IntegrableOn (fun u : R3 => u.2.2 * (k3 - k0)) stdSimplex3 volume := hint_3.mul_const _
    have i01 : IntegrableOn (fun u : R3 => k0 + u.1 * (k1 - k0)) stdSimplex3 volume := i0.add i1
    have i012 : IntegrableOn (fun u : R3 => k0 + u.1 * (k1 - k0) + u.2.1 * (k2 - k0)) stdSimplex3 volume :=
      i01.add i2
    rw [MeasureTheory.integral_add i012 i3,
      MeasureTheory.integral_add i01 i2,
      MeasureTheory.integral_add i0 i1,
      setIntegral_const, smul_eq_mul, volume_real_stdSimplex3,
      MeasureTheory.integral_mul_const, integral_stdSimplex3_fst,
      MeasureTheory.integral_mul_const, integral_stdSimplex3_snd_fst,
      MeasureTheory.integral_mul_const, integral_stdSimplex3_snd_snd]
    ring
  refine ⟨hT_vol, ?_, ?_, ?_⟩
  · rw [hint_lin Prod.fst continuous_fst]
    have hf1 : (fun u : R3 => (a + L u).1) =
        fun u => a.1 + u.1 * (b.1 - a.1) + u.2.1 * (c.1 - a.1) + u.2.2 * (d.1 - a.1) := by
      funext u; dsimp [L]; ring
    rw [hf1, heval]; ring
  · rw [hint_lin (fun p => p.2.1) (continuous_fst.comp continuous_snd)]
    have hf2 : (fun u : R3 => (a + L u).2.1) =
        fun u => a.2.1 + u.1 * (b.2.1 - a.2.1) + u.2.1 * (c.2.1 - a.2.1) + u.2.2 * (d.2.1 - a.2.1) := by
      funext u; dsimp [L]; ring
    rw [hf2, heval]; ring
  · rw [hint_lin (fun p => p.2.2) (continuous_snd.comp continuous_snd)]
    have hf3 : (fun u : R3 => (a + L u).2.2) =
        fun u => a.2.2 + u.1 * (b.2.2 - a.2.2) + u.2.1 * (c.2.2 - a.2.2) + u.2.2 * (d.2.2 - a.2.2) := by
      funext u; dsimp [L]; ring
    rw [hf3, heval]; ring

/-! ### 3. Measure Zero of Proper Affine Hyperplanes in `R3` -/

lemma volume_affine_hyperplane_eq_zero (c1 c2 c3 c0 : ℝ) (hne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) :
    (volume : Measure R3) { p : R3 | c1 * p.1 + c2 * p.2.1 + c3 * p.2.2 = c0 } = 0 := by
  let H : Set R3 := { p : R3 | c1 * p.1 + c2 * p.2.1 + c3 * p.2.2 = c0 }
  have hHmeas : MeasurableSet H :=
    (isClosed_eq (((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))) continuous_const).measurableSet
  rcases hne with h1 | h2 | h3
  · rw [Measure.volume_eq_prod, Measure.prod_apply_symm hHmeas]
    have hzero : ∀ y : R2, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' H) = 0 := by
      intro y
      have hsec : (fun x : ℝ => (x, y)) ⁻¹' H = {(c0 - c2 * y.1 - c3 * y.2) / c1} := by
        ext x; simp only [mem_preimage, H, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro hx; field_simp [h1]; linarith
        · intro hx; rw [hx]; field_simp [h1]; ring
      rw [hsec, Real.volume_singleton]
    simp_rw [hzero]; simp
  · rw [Measure.volume_eq_prod, Measure.prod_apply hHmeas]
    have hzero : ∀ x : ℝ, (volume : Measure R2) (Prod.mk x ⁻¹' H) = 0 := by
      intro x
      have hSm : MeasurableSet (Prod.mk x ⁻¹' H) :=
        hHmeas.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSm]
      have hz2 : ∀ z : ℝ, (volume : Measure ℝ) ((fun y => (y, z)) ⁻¹' (Prod.mk x ⁻¹' H)) = 0 := by
        intro z
        have hsec : (fun y : ℝ => (y, z)) ⁻¹' (Prod.mk x ⁻¹' H) = {(c0 - c1 * x - c3 * z) / c2} := by
          ext y; simp only [mem_preimage, H, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · intro hx; field_simp [h2]; linarith
          · intro hx; rw [hx]; field_simp [h2]; ring
        rw [hsec, Real.volume_singleton]
      simp_rw [hz2]; simp
    simp_rw [hzero]; simp
  · rw [Measure.volume_eq_prod, Measure.prod_apply hHmeas]
    have hzero : ∀ x : ℝ, (volume : Measure R2) (Prod.mk x ⁻¹' H) = 0 := by
      intro x
      have hSm : MeasurableSet (Prod.mk x ⁻¹' H) :=
        hHmeas.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
      have hz3 : ∀ y : ℝ, (volume : Measure ℝ) (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' H)) = 0 := by
        intro y
        have hsec : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' H) = {(c0 - c1 * x - c2 * y) / c3} := by
          ext z; simp only [mem_preimage, H, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · intro hx; field_simp [h3]; linarith
          · intro hx; rw [hx]; field_simp [h3]; ring
        rw [hsec, Real.volume_singleton]
      simp_rw [hz3]; simp
    simp_rw [hzero]; simp

/-! ### 4. The Concrete 14-Vertex Width-One Lattice Polyhedron -/

def vR3 : Fin 14 → R3
  | 0  => (1, (11, 0))
  | 1  => (33, (0, 0))
  | 2  => (53, (1, 0))
  | 3  => (70, (9, 0))
  | 4  => (81, (20, 0))
  | 5  => (87, (32, 0))
  | 6  => (89, (44, 0))
  | 7  => (86, (58, 1))
  | 8  => (80, (68, 0))
  | 9  => (53, (85, 1))
  | 10 => (41, (86, 0))
  | 11 => (22, (81, 0))
  | 12 => (7, (67, 0))
  | 13 => (0, (49, 0))

def vE3 (i : Fin 14) : E3 := e3EquivR3.symm (vR3 i)

def V14_R3 : Finset R3 := Finset.univ.image vR3
def V14 : Finset E3 := Finset.univ.image vE3
def K14_R3 : Set R3 := convexHull ℝ (V14_R3 : Set R3)
def K14 : Set E3 := convexHull ℝ (V14 : Set E3)

def G14_R3 : R3 := (1602495 / 31696, (1599441 / 31696, 9931 / 31696))
def G14 : E3 := e3EquivR3.symm G14_R3

lemma vR3_injective : Function.Injective vR3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [vR3] at hij ⊢

lemma V14_card : V14.card = 14 := by
  have hinj : Function.Injective vE3 := e3EquivR3.symm.injective.comp vR3_injective
  rw [V14, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The 15 facet normals `n_m` and RHS bounds `d_m` of `K14_R3`. -/
def fNorm : Fin 15 → R3
  | 0  => (0, (0, -1))
  | 1  => (-11, (-32, 2439))
  | 2  => (-9, (-11, 1282))
  | 3  => (-38, (-1, 2050))
  | 4  => (1, (-20, 1107))
  | 5  => (8, (-17, 705))
  | 6  => (1, (-1, 33))
  | 7  => (2, (-1, 28))
  | 8  => (6, (-1, 32))
  | 9  => (8, (3, -18))
  | 10 => (9, (11, 56))
  | 11 => (6, (13, -59))
  | 12 => (-5, (19, 79))
  | 13 => (-14, (15, 374))
  | 14 => (-18, (7, 702))

def fRhs : Fin 15 → ℝ
  | 0  => 0
  | 1  => -363
  | 2  => -130
  | 3  => -49
  | 4  => 33
  | 5  => 407
  | 6  => 61
  | 7  => 142
  | 8  => 490
  | 9  => 844
  | 10 => 1468
  | 11 => 1364
  | 12 => 1429
  | 13 => 907
  | 14 => 343

def dot3 (u v : R3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

lemma facet_le_of_mem_K14 {p : R3} (hp : p ∈ K14_R3) (m : Fin 15) :
    dot3 (fNorm m) p ≤ fRhs m := by
  have hconv : Convex ℝ { q : R3 | dot3 (fNorm m) q ≤ fRhs m } := by
    intro x hx y hy a b ha hb hab
    change dot3 (fNorm m) (a • x + b • y) ≤ fRhs m
    have hlin : dot3 (fNorm m) (a • x + b • y) = a * dot3 (fNorm m) x + b * dot3 (fNorm m) y := by
      unfold dot3; simp; ring
    rw [hlin]
    have hx' : dot3 (fNorm m) x ≤ fRhs m := hx
    have hy' : dot3 (fNorm m) y ≤ fRhs m := hy
    have h1 := mul_le_mul_of_nonneg_left hx' ha
    have h2 := mul_le_mul_of_nonneg_left hy' hb
    have h3 : a * fRhs m + b * fRhs m = fRhs m := by linear_combination fRhs m * hab
    linarith
  have hsub : (V14_R3 : Set R3) ⊆ { q : R3 | dot3 (fNorm m) q ≤ fRhs m } := by
    intro q hq
    rw [Finset.mem_coe, V14_R3, Finset.mem_image] at hq
    rcases hq with ⟨i, _, rfl⟩
    change dot3 (fNorm m) (vR3 i) ≤ fRhs m
    fin_cases m <;> fin_cases i <;> norm_num [dot3, fNorm, fRhs, vR3]
  exact convexHull_min hsub hconv hp

/-! ### 5. The 11 Central-Fan Tetrahedra from `v₀` -/

def farIdx : Fin 11 → Fin 15 := fun k => ⟨k.1 + 4, by omega⟩

def farTri : Fin 11 → Fin 14 × Fin 14 × Fin 14
  | 0  => (1, 2, 7)
  | 1  => (2, 3, 7)
  | 2  => (3, 4, 7)
  | 3  => (4, 5, 7)
  | 4  => (5, 6, 7)
  | 5  => (6, 7, 8)
  | 6  => (7, 8, 9)
  | 7  => (8, 9, 10)
  | 8  => (9, 10, 11)
  | 9  => (9, 11, 12)
  | 10 => (9, 12, 13)

def farGap (k : Fin 11) : ℝ := fRhs (farIdx k) - dot3 (fNorm (farIdx k)) (vR3 0)

def farLam (k : Fin 11) (p : R3) : ℝ :=
  (dot3 (fNorm (farIdx k)) p - dot3 (fNorm (farIdx k)) (vR3 0)) / farGap k

def tetK (k : Fin 11) : Set R3 :=
  convexHull ℝ ({vR3 0, vR3 (farTri k).1, vR3 (farTri k).2.1, vR3 (farTri k).2.2} : Set R3)

lemma farGap_pos (k : Fin 11) : 0 < farGap k := by
  fin_cases k <;> norm_num [farGap, farIdx, fRhs, dot3, fNorm, vR3]

lemma tetK_subset_K14 (k : Fin 11) : tetK k ⊆ K14_R3 := by
  refine convexHull_mono ?_
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem vR3 (Finset.mem_univ _))

lemma mem_farFace_convexHull {k : Fin 11} {q : R3}
    (hfac : ∀ m : Fin 15, dot3 (fNorm m) q ≤ fRhs m)
    (heq : dot3 (fNorm (farIdx k)) q = fRhs (farIdx k)) :
    q ∈ convexHull ℝ ({vR3 (farTri k).1, vR3 (farTri k).2.1, vR3 (farTri k).2.2} : Set R3) := by
  have hmem3 : ∀ (a b c : R3) (wa wb wc : ℝ), 0 ≤ wa → 0 ≤ wb → 0 ≤ wc →
      wa + wb + wc = 1 → wa • a + wb • b + wc • c = q →
      q ∈ convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c wa wb wc hwa hwb hwc hsum hq
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set R3)) := convex_convexHull ℝ _
    let w : Fin 3 → ℝ := ![wa, wb, wc]
    let pts : Fin 3 → R3 := ![a, b, c]
    have hcm := hconv.sum_mem (t := Finset.univ) (w := w) (z := pts)
      (fun i _ => by fin_cases i <;> simp [w, hwa, hwb, hwc])
      (by simp [Fin.sum_univ_three, w]; linarith)
      (fun i _ => by fin_cases i <;> exact subset_convexHull ℝ _ (by simp [pts]))
    rw [← hq]
    simpa [Fin.sum_univ_three, w, pts, add_assoc] using hcm
  have hf0 := hfac 0; have hf1 := hfac 1; have hf2 := hfac 2; have hf3 := hfac 3
  have hf4 := hfac 4; have hf5 := hfac 5; have hf6 := hfac 6; have hf7 := hfac 7
  have hf8 := hfac 8; have hf9 := hfac 9; have hf10 := hfac 10; have hf11 := hfac 11
  have hf12 := hfac 12; have hf13 := hfac 13; have hf14 := hfac 14
  simp only [dot3, fNorm, fRhs] at hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14
  fin_cases k
  · -- F4: [1, 2, 7], adjs (1, F5, 143), (2, F1, 252), (7, F0, 1)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((407 - (8 * q.1 + (-17) * q.2.1 + 705 * q.2.2)) / 143)
      ((-363 - ((-11) * q.1 + (-32) * q.2.1 + 2439 * q.2.2)) / 252) q.2.2
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F5: [2, 3, 7], adjs (2, F6, 9), (3, F4, 143), (7, F0, 1)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((61 - (1 * q.1 + (-1) * q.2.1 + 33 * q.2.2)) / 9)
      ((33 - (1 * q.1 + (-20) * q.2.1 + 1107 * q.2.2)) / 143) q.2.2
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F6: [3, 4, 7], adjs (3, F7, 11), (4, F5, 99), (7, F0, 1)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((142 - (2 * q.1 + (-1) * q.2.1 + 28 * q.2.2)) / 11)
      ((407 - (8 * q.1 + (-17) * q.2.1 + 705 * q.2.2)) / 99) q.2.2
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F7: [4, 5, 7], adjs (4, F8, 24), (5, F6, 6), (7, F0, 1)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((490 - (6 * q.1 + (-1) * q.2.1 + 32 * q.2.2)) / 24)
      ((61 - (1 * q.1 + (-1) * q.2.1 + 33 * q.2.2)) / 6) q.2.2
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F8: [5, 6, 7], adjs (5, F9, 52), (6, F7, 8), (7, F0, 1)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((844 - (8 * q.1 + 3 * q.2.1 + (-18) * q.2.2)) / 52)
      ((142 - (2 * q.1 + (-1) * q.2.1 + 28 * q.2.2)) / 8) q.2.2
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F9: [6, 7, 8], adjs (6, F10, 183), (7, F0, 1), (8, F8, 78)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((1468 - (9 * q.1 + 11 * q.2.1 + 56 * q.2.2)) / 183)
      q.2.2 ((490 - (6 * q.1 + (-1) * q.2.1 + 32 * q.2.2)) / 78)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F10: [7, 8, 9], adjs (7, F11, 153), (8, F2, 1338), (9, F9, 183)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((1364 - (6 * q.1 + 13 * q.2.1 + (-59) * q.2.2)) / 153)
      ((-130 - ((-9) * q.1 + (-11) * q.2.1 + 1282 * q.2.2)) / 1338)
      ((844 - (8 * q.1 + 3 * q.2.1 + (-18) * q.2.2)) / 183)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F11: [8, 9, 10], adjs (8, F12, 537), (9, F0, 1), (10, F10, 153)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ ((1429 - ((-5) * q.1 + 19 * q.2.1 + 79 * q.2.2)) / 537)
      q.2.2 ((1468 - (9 * q.1 + 11 * q.2.1 + 56 * q.2.2)) / 153)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F12: [9, 10, 11], adjs (9, F0, 1), (10, F13, 191), (11, F11, 179)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ q.2.2
      ((907 - ((-14) * q.1 + 15 * q.2.1 + 374 * q.2.2)) / 191)
      ((1364 - (6 * q.1 + 13 * q.2.1 + (-59) * q.2.2)) / 179)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F13: [9, 11, 12], adjs (9, F0, 1), (11, F14, 172), (12, F12, 191)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ q.2.2
      ((343 - ((-18) * q.1 + 7 * q.2.1 + 702 * q.2.2)) / 172)
      ((1429 - ((-5) * q.1 + 19 * q.2.1 + 79 * q.2.2)) / 191)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith
  · -- F14: [9, 12, 13], adjs (9, F0, 1), (12, F3, 284), (13, F13, 172)
    simp only [farIdx, farTri, dot3, fNorm, fRhs] at heq ⊢
    refine hmem3 _ _ _ q.2.2
      ((-49 - ((-38) * q.1 + (-1) * q.2.1 + 2050 * q.2.2)) / 284)
      ((907 - ((-14) * q.1 + 15 * q.2.1 + 374 * q.2.2)) / 172)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext <;> simp [vR3] <;> linarith

lemma K14_eq_iUnion_tetK : K14_R3 = ⋃ k : Fin 11, tetK k := by
  apply Set.Subset.antisymm
  · intro p hp
    have hfac : ∀ m : Fin 15, dot3 (fNorm m) p ≤ fRhs m := facet_le_of_mem_K14 hp
    obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 11))
      (fun k => farLam k p) Finset.univ_nonempty
    set M := farLam k0 p
    by_cases hM : M ≤ 0
    · -- All 15 facets satisfy `n_m · (p - v0) ≤ 0` -> `p = v0 ∈ tetK 0`.
      have h0 : dot3 (fNorm 0) p ≤ fRhs 0 := hfac 0
      have h1 : dot3 (fNorm 1) p ≤ fRhs 1 := hfac 1
      have h3 : dot3 (fNorm 3) p ≤ fRhs 3 := hfac 3
      have h10_lam : farLam 6 p ≤ 0 := (hk0 6 (Finset.mem_univ _)).trans hM
      have h10 : dot3 (fNorm 10) p ≤ dot3 (fNorm 10) (vR3 0) := by
        have hgp : 0 < farGap 6 := farGap_pos 6
        unfold farLam at h10_lam
        have hle0 := (div_le_iff₀ hgp).mp h10_lam
        have hidx : farIdx 6 = (10 : Fin 15) := by decide
        rw [hidx] at hle0
        linarith
      simp only [dot3, fNorm, fRhs, vR3] at h0 h1 h3 h10
      have hp_eq : p = vR3 0 := by
        ext <;> simp only [vR3] <;> linarith
      rw [hp_eq]
      exact Set.mem_iUnion.mpr ⟨0, subset_convexHull ℝ _ (by simp)⟩
    · push Not at hM
      have hMle : M ≤ 1 := by
        have hgp : 0 < farGap k0 := farGap_pos k0
        have hfk := hfac (farIdx k0)
        dsimp only [M]; unfold farLam
        rw [div_le_one hgp]
        unfold farGap
        linarith
      let q : R3 := vR3 0 + M⁻¹ • (p - vR3 0)
      have hq_fac : ∀ m : Fin 15, dot3 (fNorm m) q ≤ fRhs m := by
        intro m
        have hlin : dot3 (fNorm m) q =
            dot3 (fNorm m) (vR3 0) + M⁻¹ * (dot3 (fNorm m) p - dot3 (fNorm m) (vR3 0)) := by
          dsimp [q]; unfold dot3; simp; ring
        rw [hlin]
        by_cases hm4 : m.1 < 4
        · have hv0eq : dot3 (fNorm m) (vR3 0) = fRhs m := by
            fin_cases m <;> (try norm_num at hm4) <;> norm_num [dot3, fNorm, fRhs, vR3]
          have hpm := hfac m
          have hinv : 0 < M⁻¹ := inv_pos.mpr hM
          nlinarith
        · let k : Fin 11 := ⟨m.1 - 4, by omega⟩
          have hmk : farIdx k = m := by ext; simp [farIdx, k]; omega
          rw [← hmk]
          have hlamk : farLam k p ≤ M := hk0 k (Finset.mem_univ _)
          have hgp : 0 < farGap k := farGap_pos k
          have hdiff : dot3 (fNorm (farIdx k)) p - dot3 (fNorm (farIdx k)) (vR3 0) ≤ M * farGap k := by
            unfold farLam at hlamk
            exact (div_le_iff₀ hgp).mp hlamk
          have hmul : M⁻¹ * (dot3 (fNorm (farIdx k)) p - dot3 (fNorm (farIdx k)) (vR3 0)) ≤ farGap k := by
            have := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hM.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at this
          unfold farGap at hmul
          linarith
      have hq_eq : dot3 (fNorm (farIdx k0)) q = fRhs (farIdx k0) := by
        have hlin : dot3 (fNorm (farIdx k0)) q =
            dot3 (fNorm (farIdx k0)) (vR3 0) +
              M⁻¹ * (dot3 (fNorm (farIdx k0)) p - dot3 (fNorm (farIdx k0)) (vR3 0)) := by
          dsimp [q]; unfold dot3; simp; ring
        have hgp : 0 < farGap k0 := farGap_pos k0
        have hdef : dot3 (fNorm (farIdx k0)) p - dot3 (fNorm (farIdx k0)) (vR3 0) = M * farGap k0 := by
          unfold M farLam; field_simp [hgp.ne']
        rw [hlin, hdef, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
        unfold farGap; ring
      have hq_face := mem_farFace_convexHull hq_fac hq_eq
      have hq_tet : q ∈ tetK k0 := convexHull_mono (by intro x hx; simp at hx ⊢; tauto) hq_face
      have hv0_tet : vR3 0 ∈ tetK k0 := subset_convexHull ℝ _ (by simp)
      have hp_comb : (1 - M) • vR3 0 + M • q = p := by
        dsimp [q]; ext <;> simp <;> field_simp [hM.ne'] <;> ring
      rw [← hp_comb]
      exact Set.mem_iUnion.mpr ⟨k0, (convex_convexHull ℝ _) hv0_tet hq_tet (by linarith) hM.le (by ring)⟩
  · exact Set.iUnion_subset tetK_subset_K14

lemma farLam_le_on_tetK {j k : Fin 11} {p : R3} (hp : p ∈ tetK j) :
    farLam k p ≤ farLam j p := by
  have hconv : Convex ℝ { q : R3 | farLam k q ≤ farLam j q } := by
    intro x hx y hy a b ha hb hab
    change farLam k (a • x + b • y) ≤ farLam j (a • x + b • y)
    have haff : ∀ r : Fin 11, farLam r (a • x + b • y) = a * farLam r x + b * farLam r y := by
      intro r; unfold farLam dot3; simp
      have h1 : (a * x.1 + b * y.1) = a * x.1 + b * y.1 := rfl
      have hlin : (fNorm (farIdx r)).1 * (a * x.1 + b * y.1) +
          (fNorm (farIdx r)).2.1 * (a * x.2.1 + b * y.2.1) +
          (fNorm (farIdx r)).2.2 * (a * x.2.2 + b * y.2.2) -
          ((fNorm (farIdx r)).1 * (vR3 0).1 + (fNorm (farIdx r)).2.1 * (vR3 0).2.1 +
            (fNorm (farIdx r)).2.2 * (vR3 0).2.2) =
          a * ((fNorm (farIdx r)).1 * x.1 + (fNorm (farIdx r)).2.1 * x.2.1 +
            (fNorm (farIdx r)).2.2 * x.2.2 -
            ((fNorm (farIdx r)).1 * (vR3 0).1 + (fNorm (farIdx r)).2.1 * (vR3 0).2.1 +
              (fNorm (farIdx r)).2.2 * (vR3 0).2.2)) +
          b * ((fNorm (farIdx r)).1 * y.1 + (fNorm (farIdx r)).2.1 * y.2.1 +
            (fNorm (farIdx r)).2.2 * y.2.2 -
            ((fNorm (farIdx r)).1 * (vR3 0).1 + (fNorm (farIdx r)).2.1 * (vR3 0).2.1 +
              (fNorm (farIdx r)).2.2 * (vR3 0).2.2)) := by
        linear_combination ((fNorm (farIdx r)).1 * (vR3 0).1 + (fNorm (farIdx r)).2.1 * (vR3 0).2.1 +
          (fNorm (farIdx r)).2.2 * (vR3 0).2.2) * hab
      rw [hlin, add_div, mul_div_assoc, mul_div_assoc]
    rw [haff k, haff j]
    nlinarith [show farLam k x ≤ farLam j x from hx, show farLam k y ≤ farLam j y from hy]
  have hsub : ({vR3 0, vR3 (farTri j).1, vR3 (farTri j).2.1, vR3 (farTri j).2.2} : Set R3) ⊆
      { q : R3 | farLam k q ≤ farLam j q } := by
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    change farLam k q ≤ farLam j q
    rcases hq with rfl | rfl | rfl | rfl
    · simp [farLam]
    · have hj1 : farLam j (vR3 (farTri j).1) = 1 := by
        fin_cases j <;> norm_num [farLam, farGap, farIdx, farTri, dot3, fNorm, fRhs, vR3]
      have hk1 : farLam k (vR3 (farTri j).1) ≤ 1 := by
        rw [farLam, div_le_one (farGap_pos k)]
        have hmem : vR3 (farTri j).1 ∈ K14_R3 :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vR3 (Finset.mem_univ _)))
        have := facet_le_of_mem_K14 hmem (farIdx k)
        unfold farGap; linarith
      linarith
    · have hj1 : farLam j (vR3 (farTri j).2.1) = 1 := by
        fin_cases j <;> norm_num [farLam, farGap, farIdx, farTri, dot3, fNorm, fRhs, vR3]
      have hk1 : farLam k (vR3 (farTri j).2.1) ≤ 1 := by
        rw [farLam, div_le_one (farGap_pos k)]
        have hmem : vR3 (farTri j).2.1 ∈ K14_R3 :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vR3 (Finset.mem_univ _)))
        have := facet_le_of_mem_K14 hmem (farIdx k)
        unfold farGap; linarith
      linarith
    · have hj1 : farLam j (vR3 (farTri j).2.2) = 1 := by
        fin_cases j <;> norm_num [farLam, farGap, farIdx, farTri, dot3, fNorm, fRhs, vR3]
      have hk1 : farLam k (vR3 (farTri j).2.2) ≤ 1 := by
        rw [farLam, div_le_one (farGap_pos k)]
        have hmem : vR3 (farTri j).2.2 ∈ K14_R3 :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vR3 (Finset.mem_univ _)))
        have := facet_le_of_mem_K14 hmem (farIdx k)
        unfold farGap; linarith
      linarith
  exact convexHull_min hsub hconv hp

lemma volume_tetK_inter_eq_zero {j k : Fin 11} (hne : j ≠ k) :
    (volume : Measure R3) (tetK j ∩ tetK k) = 0 := by
  let nj := fNorm (farIdx j); let nk := fNorm (farIdx k)
  let gj := farGap j; let gk := farGap k
  let c1 := gk * nj.1 - gj * nk.1
  let c2 := gk * nj.2.1 - gj * nk.2.1
  let c3 := gk * nj.2.2 - gj * nk.2.2
  let c0 := gk * dot3 nj (vR3 0) - gj * dot3 nk (vR3 0)
  have hsub : tetK j ∩ tetK k ⊆ { p : R3 | c1 * p.1 + c2 * p.2.1 + c3 * p.2.2 = c0 } := by
    intro p ⟨hpj, hpk⟩
    have heq : farLam j p = farLam k p :=
      le_antisymm (farLam_le_on_tetK hpk) (farLam_le_on_tetK hpj)
    have hgj : gj ≠ 0 := (farGap_pos j).ne'
    have hgk : gk ≠ 0 := (farGap_pos k).ne'
    unfold farLam at heq
    have hmul : gk * (dot3 nj p - dot3 nj (vR3 0)) = gj * (dot3 nk p - dot3 nk (vR3 0)) := by
      have := (div_eq_div_iff hgj hgk).mp heq
      linarith
    change c1 * p.1 + c2 * p.2.1 + c3 * p.2.2 = c0
    dsimp [c1, c2, c3, c0]
    unfold dot3 at hmul ⊢
    linarith
  have hcne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 := by
    dsimp [c1, c2, c3, nj, nk, gj, gk]
    fin_cases j <;> fin_cases k
    all_goals first
      | exact (hne rfl).elim
      | (left; norm_num [farGap, farIdx, dot3, fNorm, fRhs, vR3])
  exact measure_mono_null hsub (volume_affine_hyperplane_eq_zero c1 c2 c3 c0 hcne)

/-! ### 6. Exact 3D Lebesgue Volume & Centroid of `K14` -/

lemma measurableSet_tetK (k : Fin 11) : MeasurableSet (tetK k) := by
  have hfin : ({vR3 0, vR3 (farTri k).1, vR3 (farTri k).2.1, vR3 (farTri k).2.2} : Set R3).Finite :=
    ((Set.finite_singleton _).insert _).insert _ |>.insert _
  exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet

lemma tetK_vol_and_moments (k : Fin 11) :
    let a := vR3 0; let b := vR3 (farTri k).1
    let c := vR3 (farTri k).2.1; let d := vR3 (farTri k).2.2
    let D := det3 (b - a) (c - a) (d - a)
    volume.real (tetK k) = |D| / 6 ∧
    (∫ p in tetK k, p.1 = (|D| / 6) * ((a.1 + b.1 + c.1 + d.1) / 4)) ∧
    (∫ p in tetK k, p.2.1 = (|D| / 6) * ((a.2.1 + b.2.1 + c.2.1 + d.2.1) / 4)) ∧
    (∫ p in tetK k, p.2.2 = (|D| / 6) * ((a.2.2 + b.2.2 + c.2.2 + d.2.2) / 4)) := by
  refine tet_volume_and_moments (vR3 0) (vR3 (farTri k).1) (vR3 (farTri k).2.1) (vR3 (farTri k).2.2) ?_
  fin_cases k <;> norm_num [det3, farTri, vR3]

private lemma aeDisjoint_tetK :
    ((Finset.univ : Finset (Fin 11)) : Set (Fin 11)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure R3)) tetK) := by
  intro j _ k _ hne
  exact volume_tetK_inter_eq_zero hne

private lemma setIntegral_biUnion_tetK (f : R3 → ℝ) (hf : Continuous f) (s : Finset (Fin 11)) :
    ∫ p in (⋃ k ∈ s, tetK k), f p = ∑ k ∈ s, ∫ p in tetK k, f p := by
  classical
  have hK_comp : IsCompact K14_R3 := Set.Finite.isCompact_convexHull (𝕜 := ℝ) V14_R3.finite_toSet
  have htet_cl : ∀ k : Fin 11, IsClosed (tetK k) := fun k =>
    (((((Set.finite_singleton _).insert _).insert _).insert _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hint_k : ∀ k : Fin 11, IntegrableOn f (tetK k) volume := fun k =>
    hf.continuousOn.integrableOn_compact
      (hK_comp.of_isClosed_subset (htet_cl k) (tetK_subset_K14 k))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hks, ← ih]
    let B : Set R3 := ⋃ j ∈ s, tetK j
    have hdisj : (volume : Measure R3) (tetK k ∩ B) = 0 := by
      dsimp only [B]
      rw [Set.inter_iUnion₂]
      have h0 : ∑ j ∈ s, (volume : Measure R3) (tetK k ∩ tetK j) = 0 :=
        Finset.sum_eq_zero fun j hj => volume_tetK_inter_eq_zero (fun hEq => hks (hEq ▸ hj))
      exact le_antisymm ((measure_biUnion_finset_le s _).trans (by rw [h0])) bot_le
    have hBm : MeasurableSet B :=
      MeasurableSet.biUnion s.countable_toSet fun j _ => measurableSet_tetK j
    have hBcl : IsClosed B := isClosed_biUnion_finset fun j _ => htet_cl j
    have hintB : IntegrableOn f B volume :=
      hf.continuousOn.integrableOn_compact
        (hK_comp.of_isClosed_subset hBcl (Set.iUnion₂_subset fun j _ => tetK_subset_K14 j))
    have hKm : MeasurableSet (tetK k) := measurableSet_tetK k
    rw [← MeasureTheory.integral_indicator (hKm.union hBm),
      ← MeasureTheory.integral_indicator hKm, ← MeasureTheory.integral_indicator hBm,
      ← MeasureTheory.integral_add ((hint_k k).integrable_indicator hKm) (hintB.integrable_indicator hBm)]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ p ∂(volume : Measure R3), p ∉ tetK k ∩ B := by
      rw [ae_iff]; simpa using hdisj
    filter_upwards [hae] with p hp
    change (tetK k ∪ B).indicator f p = (tetK k).indicator f p + B.indicator f p
    by_cases h1 : p ∈ tetK k
    · have h2 : p ∉ B := fun hb => hp ⟨h1, hb⟩
      have h1u : p ∈ tetK k ∪ B := Set.mem_union_left B h1
      rw [Set.indicator_of_mem h1u, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · by_cases h2 : p ∈ B
      · have h2u : p ∈ tetK k ∪ B := Set.mem_union_right (tetK k) h2
        rw [Set.indicator_of_mem h2u, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
      · have hnu : p ∉ tetK k ∪ B := fun hu => hu.elim h1 h2
        rw [Set.indicator_of_notMem hnu, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]

lemma K14_volume_and_centroid_R3 :
    volume.real K14_R3 = 7924 / 3 ∧
    (∫ p in K14_R3, p.1 = (7924 / 3 : ℝ) * G14_R3.1) ∧
    (∫ p in K14_R3, p.2.1 = (7924 / 3 : ℝ) * G14_R3.2.1) ∧
    (∫ p in K14_R3, p.2.2 = (7924 / 3 : ℝ) * G14_R3.2.2) := by
  have hK_biU : K14_R3 = ⋃ k ∈ (Finset.univ : Finset (Fin 11)), tetK k := by
    rw [K14_eq_iUnion_tetK]; simp
  have hK_comp : IsCompact K14_R3 := Set.Finite.isCompact_convexHull (𝕜 := ℝ) V14_R3.finite_toSet
  have htet_fin : ∀ k : Fin 11, volume (tetK k) ≠ ⊤ := fun k =>
    ((measure_mono (tetK_subset_K14 k)).trans_lt hK_comp.measure_lt_top).ne
  have hvol : volume.real K14_R3 = ∑ k : Fin 11, volume.real (tetK k) := by
    rw [hK_biU, Measure.real,
      measure_biUnion_finset₀ aeDisjoint_tetK (fun k _ => (measurableSet_tetK k).nullMeasurableSet),
      ENNReal.toReal_sum (fun k _ => htet_fin k)]
    rfl
  have hsum11 : ∀ g : Fin 11 → ℝ, ∑ k : Fin 11, g k =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
    intro g
    rw [show (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvol]
    simp_rw [fun k => (tetK_vol_and_moments k).1]
    rw [hsum11]
    norm_num [det3, farTri, vR3]
  · rw [hK_biU, setIntegral_biUnion_tetK Prod.fst continuous_fst Finset.univ]
    simp_rw [fun k => (tetK_vol_and_moments k).2.1]
    rw [hsum11]
    norm_num [det3, farTri, vR3, G14_R3]
  · rw [hK_biU, setIntegral_biUnion_tetK (fun p => p.2.1) (continuous_fst.comp continuous_snd) Finset.univ]
    simp_rw [fun k => (tetK_vol_and_moments k).2.2.1]
    rw [hsum11]
    norm_num [det3, farTri, vR3, G14_R3]
  · rw [hK_biU, setIntegral_biUnion_tetK (fun p => p.2.2) (continuous_snd.comp continuous_snd) Finset.univ]
    simp_rw [fun k => (tetK_vol_and_moments k).2.2.2]
    rw [hsum11]
    norm_num [det3, farTri, vR3, G14_R3]

/-! ### 7. End-to-End 14-Vertex `IsMonoUnstable` Theorem -/

/-- Exact blocking parent for each vertex `i : Fin 14` (`0` is the unique local maximizer). -/
def par14 : Fin 14 → Fin 14
  | 0  => 0
  | 1  => 0
  | 2  => 1
  | 3  => 2
  | 4  => 3
  | 5  => 4
  | 6  => 5
  | 7  => 6
  | 8  => 7
  | 9  => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 0

private lemma inner_vE3_eq (a b c : R3) :
    inner ℝ (e3EquivR3.symm a - e3EquivR3.symm b) (e3EquivR3.symm c - e3EquivR3.symm a) =
      (a.1 - b.1) * (c.1 - a.1) + (a.2.1 - b.2.1) * (c.2.1 - a.2.1) +
        (a.2.2 - b.2.2) * (c.2.2 - a.2.2) := by
  have hc0 : ∀ q : R3, (e3EquivR3.symm q) 0 = q.1 := fun _ => rfl
  have hc1 : ∀ q : R3, (e3EquivR3.symm q) 1 = q.2.1 := fun _ => rfl
  have hc2 : ∀ q : R3, (e3EquivR3.symm q) 2 = q.2.2 := fun _ => rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, PiLp.sub_apply, hc0, hc1, hc2]
  ring

/-- **Main Theorem (`V_U ≤ 14` Directly Under Original 3D Lebesgue Definition)**:
The 14-vertex width-one lattice solid `V14` with centroid `G14` and unique unstable equilibrium
`vE3 0 = (1, 11, 0)` satisfies `V14.card = 14 ∧ IsMonoUnstable V14 G14 (vE3 0)`. -/
theorem isMonoUnstable_V14 : IsMonoUnstable V14 G14 (vE3 0) := by
  have hK_eq : K14 = e3EquivR3.symm '' K14_R3 := by
    dsimp [K14, K14_R3, V14, V14_R3]
    rw [Finset.coe_image, Finset.coe_image]
    let fL : R3 →ₗ[ℝ] E3 := e3EquivR3.symm.toLinearEquiv.toLinearMap
    have himg : vE3 '' ((Finset.univ : Finset (Fin 14)) : Set (Fin 14)) =
        fL '' (vR3 '' ((Finset.univ : Finset (Fin 14)) : Set (Fin 14))) := by
      ext x
      simp only [mem_image, Finset.mem_coe, Finset.mem_univ, true_and, fL,
        LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, vE3]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨vR3 i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [himg, ← LinearMap.image_convexHull fL]
    rfl
  have hK_meas : MeasurableSet K14 :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V14.finite_toSet).isClosed.measurableSet
  have hpre : e3EquivR3.symm ⁻¹' K14 = K14_R3 := by
    rw [hK_eq]; exact e3EquivR3.symm.injective.preimage_image K14_R3
  have hvol_eq : volE3.real K14 = volume.real K14_R3 := by
    unfold volE3
    rw [Measure.real, Measure.real, Measure.map_apply e3EquivR3.symm.continuous.measurable hK_meas, hpre]
  obtain ⟨hvolR3, hm1, hm2, hm3⟩ := K14_volume_and_centroid_R3
  have hvol_pos : 0 < volE3.real K14 := by rw [hvol_eq, hvolR3]; norm_num
  have hcent : ∫ p in K14, (p - G14) ∂volE3 = 0 := by
    have hind := setIntegral_map (μ := (volume : Measure R3)) (g := e3EquivR3.symm) hK_meas
      (f := fun p : E3 => p - G14) (continuous_id.sub continuous_const).aestronglyMeasurable
      e3EquivR3.symm.continuous.measurable.aemeasurable
    change ∫ p in K14, (p - G14) ∂(Measure.map e3EquivR3.symm volume) = 0
    rw [hind, hpre]
    have hK_comp : IsCompact K14_R3 := Set.Finite.isCompact_convexHull (𝕜 := ℝ) V14_R3.finite_toSet
    have hintE : IntegrableOn (fun q : R3 => e3EquivR3.symm q - G14) K14_R3 volume :=
      (e3EquivR3.symm.continuous.sub continuous_const).continuousOn.integrableOn_compact hK_comp
    -- Check each of the 3 coordinates via `ContinuousLinearMap.integral_comp_comm`.
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hintE
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ q in K14_R3, (e3EquivR3.symm q - G14)) = 0
    rw [← hproj]
    have hsub_int : ∀ (g : R3 → ℝ) (c : ℝ), Continuous g →
        (∫ q in K14_R3, g q) = (7924 / 3 : ℝ) * c →
        ∫ q in K14_R3, (g q - c) = 0 := by
      intro g c hg hgc
      rw [integral_sub (hg.continuousOn.integrableOn_compact hK_comp)
        (continuous_const.continuousOn.integrableOn_compact hK_comp),
        hgc, setIntegral_const, smul_eq_mul, hvolR3]
      ring
    fin_cases i
    · refine hsub_int Prod.fst G14_R3.1 continuous_fst hm1
    · refine hsub_int (fun q => q.2.1) G14_R3.2.1 (continuous_fst.comp continuous_snd) hm2
    · refine hsub_int (fun q => q.2.2) G14_R3.2.2 (continuous_snd.comp continuous_snd) hm3
  have hv0_mem_V : vE3 0 ∈ V14 := Finset.mem_image_of_mem vE3 (Finset.mem_univ 0)
  have hroot_mem : vE3 0 ∈ K14 := subset_convexHull ℝ _ hv0_mem_V
  have hroot_max : IsLocalMaxOn (distSq G14) K14 (vE3 0) := by
    dsimp only [K14]
    rw [isLocalMaxOn_distSq_iff_strict_inner V14 G14 hv0_mem_V]
    intro w hw hne
    rw [V14, Finset.mem_image] at hw
    rcases hw with ⟨i, _, rfl⟩
    have hi0 : i ≠ 0 := fun h0 => hne (by subst h0; rfl)
    dsimp [vE3, G14]
    rw [inner_vE3_eq]
    fin_cases i
    · exact (hi0 rfl).elim
    all_goals norm_num [vR3, G14_R3]
  have huniq : ∀ x ∈ K14, IsLocalMaxOn (distSq G14) K14 x → x = vE3 0 := by
    intro x hx hmax
    have hxV : x ∈ V14 := isLocalMaxOn_distSq_mem_finset V14 G14 x hx hmax
    rw [V14, Finset.mem_image] at hxV
    rcases hxV with ⟨i, _, rfl⟩
    by_contra hne
    have hi0 : i ≠ 0 := fun h0 => hne (by subst h0; rfl)
    have hstrict := (isLocalMaxOn_distSq_iff_strict_inner V14 G14
      (Finset.mem_image_of_mem vE3 (Finset.mem_univ i))).mp hmax
    have hpar_mem : vE3 (par14 i) ∈ V14 := Finset.mem_image_of_mem vE3 (Finset.mem_univ _)
    have hpar_ne : vE3 (par14 i) ≠ vE3 i := by
      intro heq
      have hp : par14 i = i := (e3EquivR3.symm.injective.comp vR3_injective) heq
      fin_cases i
      · exact hi0 rfl
      all_goals simp [par14] at hp
    have hlt := hstrict (vE3 (par14 i)) hpar_mem hpar_ne
    have hge : 0 ≤ inner ℝ (vE3 i - G14) (vE3 (par14 i) - vE3 i) := by
      dsimp [vE3, G14]
      rw [inner_vE3_eq]
      fin_cases i
      · exact (hi0 rfl).elim
      all_goals norm_num [par14, vR3, G14_R3]
    linarith
  exact ⟨hvol_pos, hcent, hroot_mem, hroot_max, huniq⟩

/-- **Sharp 14-Vertex Existence Theorem (`V_U ≤ 14`) Directly Under Original Definition**. -/
theorem exists_monoUnstable_card_14 :
    ∃ (V : Finset E3) (G R : E3), V.card = 14 ∧ IsMonoUnstable V G R :=
  ⟨V14, G14, vE3 0, V14_card, isMonoUnstable_V14⟩

end Lean13.Upper14

#print axioms Lean13.Upper14.volume_real_stdSimplex3
#print axioms Lean13.Upper14.tet_volume_and_moments
#print axioms Lean13.Upper14.K14_volume_and_centroid_R3
#print axioms Lean13.Upper14.isMonoUnstable_V14
#print axioms Lean13.Upper14.exists_monoUnstable_card_14
