/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moments of a coordinate under three plane rotations

For the unit quaternion model, rotations pairing the scalar coordinate with
each of the three imaginary coordinates follow from left multiplication.
Differentiating one invariant mixed moment and adding the three identities
gives the semicircle recurrence, without spherical volume coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.Rotation

open MeasureTheory Filter Topology Real

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [T2Space K] (μ : Measure K) [IsFiniteMeasure μ]

theorem mixed (X Y : K → ℝ) (hX : Continuous X) (hY : Continuous Y) (n : ℕ)
    (hinv : ∀ t : ℝ, (∫ z, (cos t * X z + sin t * Y z) ^ n *
      (cos t * Y z - sin t * X z) ∂μ) = ∫ z, X z ^ n * Y z ∂μ) :
    (∫ z, (n : ℝ) * X z ^ (n - 1) * Y z ^ 2 - X z ^ (n + 1) ∂μ) = 0 := by
  let A (t : ℝ) (z : K) := cos t * X z + sin t * Y z
  let B (t : ℝ) (z : K) := cos t * Y z - sin t * X z
  let F (t : ℝ) (z : K) := A t z ^ n * B t z
  let D (t : ℝ) (z : K) :=
    (n : ℝ) * A t z ^ (n - 1) * B t z * B t z + A t z ^ n * (-A t z)
  have hF (t) : Continuous (F t) := by unfold F A B; fun_prop
  have hD : Continuous (fun w : ℝ × K => D w.1 w.2) := by unfold D A B; fun_prop
  have hD0 : Continuous (D 0) := by unfold D A B; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := K))).exists_bound_of_continuousOn hD.continuousOn
  have hd (z : K) (t : ℝ) : HasDerivAt (fun s => F s z) (D t z) t := by
    have ha : HasDerivAt (fun s => A s z) (B t z) t := by
      simpa [A, B, sub_eq_add_neg, add_comm] using!
        ((hasDerivAt_cos t).mul_const (X z)).add ((hasDerivAt_sin t).mul_const (Y z))
    have hb : HasDerivAt (fun s => B s z) (-A t z) t := by
      simpa [A, B, sub_eq_add_neg, add_comm] using!
        ((hasDerivAt_cos t).mul_const (Y z)).sub ((hasDerivAt_sin t).mul_const (X z))
    exact (ha.pow n).mul hb
  have h0 : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := fun _ => C) h0
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hD0.aestronglyMeasurable
    (Eventually.of_forall fun z t ht => hC (t, z) ⟨ht, Set.mem_univ z⟩)
    (integrable_const C) (Eventually.of_forall fun z t _ => hd z t)).2
  have hc : (fun t => ∫ z, F t z ∂μ) = fun _ : ℝ => ∫ z, X z ^ n * Y z ∂μ :=
    funext hinv
  rw [hc] at hdint
  have he := hdint.unique (hasDerivAt_const (0 : ℝ) _)
  rw [← he]
  apply integral_congr_ae
  filter_upwards with z
  simp [D, A, B, pow_succ]
  ring


/-- Each rotation angle is realized by a measure-preserving map.
No assumptions on how the maps compose are needed. -/
def Plane (X Y : K → ℝ) : Prop :=
  ∀ t : ℝ, ∃ T : K → K, MeasurePreserving T μ μ ∧
    (∀ z, X (T z) = cos t * X z + sin t * Y z) ∧
    (∀ z, Y (T z) = cos t * Y z - sin t * X z)

theorem plane_mixed (X Y : K → ℝ) (hX : Continuous X) (hY : Continuous Y)
    (h : Plane μ X Y) (n : ℕ) :
    (∫ z, (n : ℝ) * X z ^ (n - 1) * Y z ^ 2 - X z ^ (n + 1) ∂μ) = 0 := by
  apply mixed μ X Y hX hY n
  intro t
  obtain ⟨T, hT, h1, h2⟩ := h t
  have hc : Continuous (fun z => X z ^ n * Y z) := by fun_prop
  have he := integral_map (μ := μ) hT.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hT.map_eq] at he
  simpa only [h1, h2] using he.symm

private theorem cint {f : K → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The moment recurrence of the half trace on the three-sphere. -/
theorem moments {X Y Z W : K → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) (hW : Continuous W)
    (hs : ∀ z, X z ^ 2 + Y z ^ 2 + Z z ^ 2 + W z ^ 2 = 1)
    (h1 : Plane μ X Y) (h2 : Plane μ X Z) (h3 : Plane μ X W) :
    (∫ z, X z ∂μ) = 0 ∧
    ∀ n : ℕ, ((n : ℝ) + 4) * (∫ z, X z ^ (n + 2) ∂μ) =
      ((n : ℝ) + 1) * (∫ z, X z ^ n ∂μ) := by
  constructor
  · simpa [integral_neg] using plane_mixed μ X Y hX hY h1 0
  intro n
  let f (A : K → ℝ) (z : K) :=
    ((n : ℝ) + 1) * X z ^ n * A z ^ 2 - X z ^ (n + 2)
  have hi (A : K → ℝ) (hA : Continuous A) : Integrable (f A) μ :=
    cint μ (by unfold f; fun_prop)
  have hz (A : K → ℝ) (hA : Continuous A) (h : Plane μ X A) :
      (∫ z, f A z ∂μ) = 0 := by
    simpa only [f, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.add_assoc,
      Nat.reduceAdd] using plane_mixed μ X A hX hA h (n + 1)
  have he : (∫ z, f Y z + f Z z + f W z ∂μ) = 0 := by
    have hyz : Integrable (fun z => f Y z + f Z z) μ := (hi Y hY).add (hi Z hZ)
    rw [integral_add hyz (hi W hW),
      integral_add (hi Y hY) (hi Z hZ), hz Y hY h1, hz Z hZ h2, hz W hW h3, add_zero, add_zero]
  have heq : (fun z => f Y z + f Z z + f W z) =
      (fun z => ((n : ℝ) + 1) * X z ^ n - ((n : ℝ) + 4) * X z ^ (n + 2)) := by
    funext z
    dsimp [f]
    rw [pow_add]
    linear_combination ((n : ℝ) + 1) * X z ^ n * hs z
  rw [heq, integral_sub (cint μ (by fun_prop)) (cint μ (by fun_prop)),
    integral_const_mul, integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

/-- The recurrence and mass determine the whole sequence of moments. -/
theorem moments_unique (u v : ℕ → ℝ) (hm : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ n : ℕ, ((n : ℝ) + 4) * u (n + 2) = ((n : ℝ) + 1) * u n)
    (hv : ∀ n : ℕ, ((n : ℝ) + 4) * v (n + 2) = ((n : ℝ) + 1) * v n) :
    u = v := by
  have hp (n : ℕ) : u n = v n ∧ u (n + 1) = v (n + 1) := by
    induction n with
    | zero => exact ⟨hm, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      apply mul_left_cancel₀ (by positivity : (n : ℝ) + 4 ≠ 0)
      exact (hu n).trans (by rw [ih.1, hv n])
  exact funext (fun n => (hp n).1)

end SatoTateElliptic.Rotation
