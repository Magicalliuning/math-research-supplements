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

public import SatoTateElliptic.Defs
public import SatoTateElliptic.Portmanteau
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic

/-!
# From a Frobenius class law to prime frequencies

The continuous-test input has the shape of the last clause of the
Sato–Tate comparator in openai/math (family 387). The trace identity
is only required off a finite set. In particular, values assigned to
bad primes need not lie in the support of the limiting measure.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.PlaceTransfer

open Filter MeasureTheory Topology
open scoped Classical

variable {V X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Over the rationals, the norm map is one-to-one with image the primes.
The cutoff is shifted by one to include precisely the primes strictly below N. -/
theorem cutoff_average (q : V → ℕ) (hq : Function.Injective q)
    (hr : Set.range q = {p : ℕ | p.Prime}) (s : Set ℕ)
    (f : V → ℂ) (g : ℕ → ℝ) (hg : ∀ v, q v ∈ s → f v = (g (q v) : ℂ)) (N : ℕ) :
    let I := {v ∈ q ⁻¹' s | (q v : ℝ) ≤ (N : ℝ) - 1}
    let S := (Nat.primesBelow N).filter (· ∈ s)
    (∑ᶠ v ∈ I, f v) / (I.ncard : ℂ) = (((∑ p ∈ S, g p) / (S.card : ℝ) : ℝ) : ℂ) := by
  intro I S
  have hb : Set.BijOn q I (S : Set ℕ) := by
    refine ⟨?_, hq.injOn, ?_⟩
    · intro v hv
      have hprime : (q v).Prime := by
        change q v ∈ {p : ℕ | p.Prime}
        rw [← hr]
        exact Set.mem_range_self v
      have hlt : q v + 1 ≤ N := by exact_mod_cast (le_sub_iff_add_le.mp hv.2)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, hprime⟩, hv.1⟩
    · intro p hp
      obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp hp
      obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hmem
      have hrp : p ∈ Set.range q := by rw [hr]; exact hprime
      obtain ⟨v, rfl⟩ := hrp
      exact ⟨v, ⟨hs, le_sub_iff_add_le.mpr (by exact_mod_cast Nat.succ_le_of_lt hlt)⟩, rfl⟩
  have hfin : I.Finite :=
    Set.Finite.of_finite_image (by rw [hb.image_eq]; exact S.finite_toSet) hb.injOn
  have hc : I.ncard = S.card := hb.ncard_eq.trans (Set.ncard_coe_finset S)
  rw [hc, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  refine congrArg (fun z : ℂ => z / (S.card : ℂ)) ?_
  refine Finset.sum_nbij q (fun v hv => hb.mapsTo (hfin.mem_toFinset.mp hv)) hq.injOn ?_
    (fun v hv => hg v (hfin.mem_toFinset.mp hv).1)
  rw [hfin.coe_toFinset]
  exact hb.surjOn

/-- Push forward continuous complex tests through a real statistic, discard
exceptional places, then restore every prime, including at singleton intervals. -/
theorem interval_of_class_law (q : V → ℕ) (hq : Function.Injective q)
    (hr : Set.range q = {p : ℕ | p.Prime})
    (y : V → X) (ν : Measure X) [IsProbabilityMeasure ν]
    (law : ∀ T ∈ (cofinite : Filter V), ∀ f : C(X, ℂ),
      Tendsto (fun t : ℝ =>
        let I := {v ∈ T | (q v : ℝ) ≤ t}
        (∑ᶠ v ∈ I, f (y v)) / (I.ncard : ℂ)) atTop (𝓝 (∫ z, f z ∂ν)))
    (τ : C(X, ℝ)) (x : ℕ → ℝ) (he : ∀ᶠ v in cofinite, τ (y v) = x (q v))
    (F : ℝ → ℝ) (hF : Continuous F)
    (hm : ∀ a b : ℝ, a ≤ b → (ν.map τ).real (Set.Icc a b) = F b - F a)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) /
        ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (F b - F a)) := by
  let B := {v | τ (y v) ≠ x (q v)}
  have hB : B.Finite := he
  let s := (q '' B)ᶜ
  have hs : sᶜ.Finite := by simpa [s] using hB.image q
  have hpre : q ⁻¹' s ∈ (cofinite : Filter V) := hs.preimage hq.injOn
  have : IsProbabilityMeasure (ν.map τ) := by
    constructor
    rw [Measure.map_apply τ.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  refine Portmanteau.tendsto_interval_freq_of_continuous_equidist hF hm hs ?_ hab
  intro g _ _
  let f : C(X, ℂ) :=
    ⟨fun z => (g (τ z) : ℂ), Complex.continuous_ofReal.comp (g.continuous.comp τ.continuous)⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop := by
    rw [tendsto_atTop]
    intro r
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + 1)] with n hn
    exact le_sub_iff_add_le.mpr hn
  have hi : (∫ z, f z ∂ν) = ((∫ t, g t ∂(ν.map τ) : ℝ) : ℂ) := by
    rw [integral_map τ.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact integral_ofReal
  have hl := (law _ hpre f).comp ht
  rw [hi] at hl
  have hl' := (Complex.continuous_re.tendsto _).comp hl
  rw [Complex.ofReal_re] at hl'
  refine hl'.congr (fun N => ?_)
  have hfg (v : V) (hv : q v ∈ s) : f (y v) = (g (x (q v)) : ℂ) := by
    have hx : τ (y v) = x (q v) := by
      by_contra hn
      exact hv ⟨v, hn, rfl⟩
    change (g (τ (y v)) : ℂ) = _
    rw [hx]
  exact congrArg Complex.re (cutoff_average q hq hr s (fun v => f (y v))
    (fun p => g (x p)) hfg N)

/-- The exact interval statistic of Formal Conjectures. Identifying the
Frobenius classes, their distribution and the pushforward mass remain inputs. -/
theorem elliptic_of_class_law (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (q : V → ℕ) (hq : Function.Injective q) (hr : Set.range q = {p : ℕ | p.Prime})
    (y : V → X) (ν : Measure X) [IsProbabilityMeasure ν]
    (law : ∀ T ∈ (cofinite : Filter V), ∀ f : C(X, ℂ),
      Tendsto (fun t : ℝ =>
        let I := {v ∈ T | (q v : ℝ) ≤ t}
        (∑ᶠ v ∈ I, f (y v)) / (I.ncard : ℂ)) atTop (𝓝 (∫ z, f z ∂ν)))
    (τ : C(X, ℝ)) (he : ∀ᶠ v in cofinite, τ (y v) = SatoTateConjecture.normalisedAp E (q v))
    (hm : ∀ a b : ℝ, a ≤ b →
      (ν.map τ).real (Set.Icc a b) = SatoTateConjecture.satoTateMeasure a b)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) :=
  interval_of_class_law q hq hr y ν law τ _ he SatoTateConjecture.satoTateCDF
    (by unfold SatoTateConjecture.satoTateCDF; fun_prop) hm hab

end SatoTateElliptic.PlaceTransfer
