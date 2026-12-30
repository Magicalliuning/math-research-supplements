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

public import SatoTateElliptic.GoodModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Factors

/-!
# Good-reduction input for the F387 local count polynomial

A unit discriminant already implies minimality of the base-changed equation.
The local count polynomial can therefore be fixed in the same coordinates
as the supplied rational equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum
open Polynomial Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

theorem unit_minimal {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (V : WeierstrassCurve R) (hu : IsUnit V.Δ) :
    (V.baseChange K).IsMinimal R := by
  have hI : (V.baseChange K).IsIntegral R := ⟨V, rfl⟩
  refine ⟨⟨by simpa only [one_smul] using hI, ?_⟩⟩
  intro j _ _
  simp only [one_smul]
  change (valuation_Δ_aux R (j • V.baseChange K)).val ≤ (valuation_Δ_aux R (V.baseChange K)).val
  rw [valuation_Δ_aux_eq_of_isIntegral R (V.baseChange K), WeierstrassCurve.baseChange, map_Δ,
    (valuation_eq_one_iff_notMem (v := IsDiscreteValuationRing.maximalIdeal R)
      (K := K)).mpr (by
        simpa only [IsDiscreteValuationRing.maximalIdeal, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, not_not] using hu)]
  exact (valuation_Δ_aux R (j • V.baseChange K)).property

theorem count_from_model (E : WeierstrassCurve ℚ) (p : Nat.Primes)
    (V : WeierstrassCurve ℤ_[p]) (he : V.baseChange ℚ_[p] = E.baseChange ℚ_[p])
    (hu : IsUnit V.Δ) :
    FromReduction ℤ_[p] (E.baseChange ℚ_[p]) (count (V.map PadicInt.toZMod)) := by
  refine ⟨V, 1, by rw [one_smul, he], unit_minimal V hu, ?_⟩
  rw [PadicInt.toZMod_eq_residueField_comp_residue, ← WeierstrassCurve.map_map]
  exact (count_map _ PadicInt.residueField).symm

theorem count_good (p : Nat.Primes) (V : WeierstrassCurve ℤ_[p]) (hu : IsUnit V.Δ) :
    count (V.map PadicInt.toZMod) =
      1 - C ((p.val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point) * X +
        C (p.val : ℤ) * X ^ 2 := by
  have hd : (V.map PadicInt.toZMod).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hu.map _).ne_zero
  simp only [count, Nat.card_zmod]
  split
  · rfl
  · rename_i h
    exact (h hd).elim

theorem eventual_factor (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, FromReduction ℤ_[p] (E.baseChange ℚ_[p])
      (1 - C (ModularityConjecture.WeierstrassCurve.ap E p.val) * X +
        C (p.val : ℤ) * X ^ 2) := by
  filter_upwards [GoodModel.eventually_count E] with p hp
  obtain ⟨V, he, hu, ht⟩ := hp
  rw [ht, ← count_good p V hu]
  exact count_from_model E p V he hu

end SatoTateElliptic.F387
