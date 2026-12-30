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

public import F387.LocalTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Removing the marking from the two arithmetic inputs

The comparison is defined directly on compatible sequences of torsion
points. It is linear because the F387 marking specifies the action of a
p-adic integer at each finite level.
-/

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

variable (A : GS ℚ) {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}

def tateCompare (p : Nat.Primes) : tate A.spec p ≃+ A.Tp p where
  toFun x := ⟨x.val, x.property.1, x.property.2⟩
  invFun x := ⟨x.seq, x.zero', x.step'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (m : Mark A.spec η) (p : Nat.Primes)

def coordinates : (Fin m.n → ℤ_[p]) ≃ₗ[ℤ_[p]] A.Tp p :=
  { (m.t p).trans (tateCompare A p) with
    map_smul' := fun a x => by
      apply Tate.ext
      intro k
      exact m.linear p a x k }

theorem intertwine (σ : Galois ℚ) (x : Fin m.n → ℤ_[p]) :
    coordinates A m p ((m.rhoZ p σ).val *ᵥ x) =
      A.ρT p σ (coordinates A m p x) := by
  change tateCompare A p (m.t p (_ *ᵥ x)) = _
  rw [m.action]
  apply Tate.ext
  intro k
  rfl

theorem trace_compare (σ : Galois ℚ) :
    (m.rhoZ p σ).val.trace = LinearMap.trace ℤ_[p] (A.Tp p) (A.ρT p σ) := by
  let e := coordinates A m p
  have he : e.conj (Matrix.toLin' (m.rhoZ p σ).val) = A.ρT p σ := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e ((Matrix.toLin' (m.rhoZ p σ).val) (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    exact intertwine A m p σ x
  rw [← he, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem image_compare
    (h : ∀ e : A.Tp p ≃ₗ[ℤ_[p]] A.Tp p, ∃ σ : Galois ℚ, A.ρT p σ = e.toLinearMap)
    (B : Matrix (Fin m.n) (Fin m.n) ℤ_[p]) (hB : IsUnit B.det) :
    ∃ σ, (m.rhoZ p σ).val = B := by
  let e := coordinates A m p
  let u := Matrix.toLinearEquiv (Pi.basisFun ℤ_[p] (Fin m.n)) B hB
  obtain ⟨σ, hσ⟩ := h ((e.symm.trans u).trans e)
  refine ⟨σ, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [Matrix.toLin'_apply]
  change coordinates A m p (_ *ᵥ x) = _
  rw [intertwine, hσ]
  change e (u (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Basis-free arithmetic criteria on the Tate modules of the original curve. -/
theorem of_tate_image_and_trace (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (image : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
      ∃ p : Nat.Primes, ∀ e : (Cubic.ec E).toAV.toGS.Tp p ≃ₗ[ℤ_[p]] (Cubic.ec E).toAV.toGS.Tp p,
        ∃ σ : Galois ℚ, (Cubic.ec E).toAV.toGS.ρT p σ = e.toLinearMap)
    (trace : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
      (p : Nat.Primes) (v : (canonical ℚ).V), p ≠ (canonical ℚ).p v →
      ∀ V : WeierstrassCurve ℤ_[(canonical ℚ).p v],
        V.baseChange ℚ_[(canonical ℚ).p v] = E.baseChange ℚ_[(canonical ℚ).p v] → IsUnit V.Δ →
        LinearMap.trace ℤ_[p] _ ((Cubic.ec E).toAV.toGS.ρT p ((canonical ℚ).frob v)) =
          ((((canonical ℚ).p v).val : ℤ) + 1 - Nat.card (V.map PadicInt.toZMod).toAffine.Point : ℤ))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  refine of_image_and_local_trace st dist ?_ ?_ E hCM a b ha hab hb
  · intro W _ hW η m
    obtain ⟨p, h⟩ := image W hW
    exact ⟨p, image_compare _ m p h⟩
  · intro W _ η m p v hp V hV hu
    rw [trace_compare (Cubic.ec W).toAV.toGS m p]
    exact trace W p v hp V hV hu

end SatoTateElliptic.F387
