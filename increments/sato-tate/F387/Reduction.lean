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

public import F387.Marked
public import SatoTateElliptic.HaarTrace

/-! # Sato–Tate from a rank-two realization of the arithmetic trace -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open MeasureTheory Filter Topology Matrix

local notation "G" => GL (Fin 2) ℂ

def specialUnitary : Subgroup G where
  carrier := {u | u.val.det = 1 ∧ u.val.conjTranspose * u.val = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    constructor
    · rw [Units.val_mul, Matrix.det_mul, ha.1, hb.1, mul_one]
    · rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc a.val.conjTranspose, ha.2, Matrix.one_mul, hb.2]
  inv_mem' {a} ha := by
    have hi : (a⁻¹).val = a.val.conjTranspose := by
      calc
        _ = (a.val.conjTranspose * a.val) * (a⁻¹).val := by rw [ha.2, one_mul]
        _ = a.val.conjTranspose := by rw [mul_assoc, a.mul_inv, mul_one]
    constructor
    · have h := congrArg Matrix.det a.mul_inv
      rw [Matrix.det_mul, ha.1, one_mul, Matrix.det_one] at h
      exact h
    · rw [hi, Matrix.conjTranspose_conjTranspose, ← hi, a.mul_inv]

theorem of_arithmetic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    {A : Points ℚ} (ha : A.IsAV) {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
    (m : Mark A η) (hn : m.n = 2) (p : Nat.Primes)
    (hi : ∀ B : Matrix (Fin m.n) (Fin m.n) ℤ_[p], IsUnit B.det → ∃ σ, (m.rhoZ p σ).val = B)
    (ht : ∀ᶠ v in cofinite, (m.rhoZ p ((canonical ℚ).frob v)).val.trace =
      (ModularityConjecture.WeierstrassCurve.ap E ((canonical ℚ).q v) : ℤ_[p]))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  let S : Subgroup G :=
    { carrier := {g | g.val.det = 1}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change g.val.det = 1 at hg
        change h.val.det = 1 at hh
        exact (Matrix.det_mul g.val h.val).trans (by rw [hg, hh, one_mul])
      inv_mem' := by
        intro g hg
        have h := congrArg Matrix.det g.mul_inv
        change g.val.det = 1 at hg
        rw [Matrix.det_mul, hg, one_mul, Matrix.det_one] at h
        exact h }
  have hcomp := (LinearAlgebraBridge.isMaxCompact_SU2_of_pred (M := S) (U := specialUnitary)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)).2.1
  have : CompactSpace specialUnitary := isCompact_iff_compactSpace.mp hcomp
  letI : MeasurableSpace specialUnitary := borel specialUnitary
  have : BorelSpace specialUnitary := ⟨rfl⟩
  have : IsProbabilityMeasure (haarProb specialUnitary) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have : (haarProb specialUnitary).IsHaarMeasure := by unfold haarProb; infer_instance
  refine of_mark E st dist ha m hn p hi ht specialUnitary (fun _ => Iff.rfl) ?_ hab
  rw [HaarTrace.distribution specialUnitary (fun _ => Iff.rfl) (haarProb specialUnitary)]
  exact Semicircle.mass

end SatoTateElliptic.F387
