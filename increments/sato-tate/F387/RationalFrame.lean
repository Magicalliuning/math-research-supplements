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

public import SatoTateElliptic.PlaceTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame

/-!
# Every rational Frobenius frame enumerates the primes by norm

The indexing equivalence in a frame is arbitrary. Transport it to the standard
rational frame before using its residue cardinalities. This avoids any choice
of a preferred Frobenius lift in the counting argument.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open MeasureTheory Filter Topology

theorem rational_norm (F : Frame ℚ) :
    Function.Injective F.q ∧ Set.range F.q = {p : ℕ | p.Prime} := by
  let e : F.V ≃ Nat.Primes := F.index.trans (standard ℚ).index.symm
  have h (v : F.V) : F.q v = (e v).val := by
    change F.q v = (standard ℚ).q ((standard ℚ).index.symm (F.index v))
    rw [F.q_eq, (standard ℚ).q_eq, Equiv.apply_symm_apply]
  constructor
  · intro v w hvw
    rw [h, h] at hvw
    exact e.injective (Subtype.ext hvw)
  · ext p
    constructor
    · rintro ⟨v, rfl⟩
      rw [h]
      exact (e v).property
    · intro hp
      let r : Nat.Primes := ⟨p, hp⟩
      exact ⟨e.symm r, (h _).trans (congrArg (fun t : Nat.Primes => t.val)
        (e.apply_symm_apply r))⟩

theorem elliptic_of_distributed (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {F : Frame ℚ} {y : F.V → X} {ν : Measure X}
    (hd : Distributed F y ν)
    (τ : C(X, ℝ)) (he : ∀ᶠ v in cofinite, τ (y v) = SatoTateConjecture.normalisedAp E (F.q v))
    (hm : ∀ a b : ℝ, a ≤ b →
      (ν.map τ).real (Set.Icc a b) = SatoTateConjecture.satoTateMeasure a b)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  have : BorelSpace X := hd.borel
  have : IsProbabilityMeasure ν := hd.prob
  obtain ⟨hq, hr⟩ := rational_norm F
  exact PlaceTransfer.elliptic_of_class_law E F.q hq hr y ν hd.initial τ he hm hab

end SatoTateElliptic.F387
