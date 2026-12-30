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

public import F387.Intrinsic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate

/-! # Transport to the coefficient representation used by the F387 image theorem -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Filter Topology Matrix

variable (A : GS ℚ) [A.IsSemiAV] (p : Nat.Primes)

theorem coefficient_trace (σ : Galois ℚ) :
    LinearMap.trace ℤ_[p] (A.Tp p) (A.ρT p σ) = (A.cof.act p σ).trace := by
  let e := A.tateCofEquiv p
  have he : e.conj (Matrix.toLin' (A.cof.act p σ)) = A.ρT p σ := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e ((Matrix.toLin' (A.cof.act p σ)) (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    exact A.tateCofEquiv_act p σ x
  rw [← he, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem coefficient_full
    (h : ∀ B : Matrix A.cof.ι A.cof.ι ℤ_[p], IsUnit B.det → ∃ σ, A.cof.act p σ = B)
    (u : A.Tp p ≃ₗ[ℤ_[p]] A.Tp p) :
    ∃ σ : Galois ℚ, A.ρT p σ = u.toLinearMap := by
  let e := A.tateCofEquiv p
  let f := (e.trans u).trans e.symm
  let B := LinearMap.toMatrix' f.toLinearMap
  have hf : IsUnit f.toLinearMap := (Module.End.isUnit_iff _).mpr f.bijective
  have hB : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hf.map LinearMap.toMatrixAlgEquiv')
  obtain ⟨σ, hσ⟩ := h B hB
  refine ⟨σ, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  change A.ρT p σ (A.tateCofEquiv p x) = u (e x)
  rw [← A.tateCofEquiv_act, hσ]
  change e (Matrix.toLin' (LinearMap.toMatrix' f.toLinearMap) x) = _
  rw [Matrix.toLin'_toMatrix']
  exact e.apply_symm_apply _

theorem of_coefficient_data (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (image : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
      ∃ p : Nat.Primes, ∀ B : Matrix (Cubic.ec E).cof.ι (Cubic.ec E).cof.ι ℤ_[p],
        IsUnit B.det → ∃ σ, (Cubic.ec E).cof.act p σ = B)
    (trace : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
      (p : Nat.Primes) (v : (canonical ℚ).V), p ≠ (canonical ℚ).p v →
      ∀ V : WeierstrassCurve ℤ_[(canonical ℚ).p v],
        V.baseChange ℚ_[(canonical ℚ).p v] = E.baseChange ℚ_[(canonical ℚ).p v] → IsUnit V.Δ →
        ((Cubic.ec E).cof.act p ((canonical ℚ).frob v)).trace =
          ((((canonical ℚ).p v).val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point : ℤ))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  refine of_tate_image_and_trace st dist ?_ ?_ E hCM a b ha hab hb
  · intro W _ hW
    obtain ⟨p, h⟩ := image W hW
    exact ⟨p, coefficient_full (Cubic.ec W).toAV.toGS p h⟩
  · intro W _ p v hp V hV hu
    rw [coefficient_trace (Cubic.ec W).toAV.toGS p]
    exact trace W p v hp V hV hu

end SatoTateElliptic.F387
