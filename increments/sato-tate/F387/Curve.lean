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

public import F387.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie

/-!
# The original rational equation as a rank-two marked abelian variety

The period basis of a marking determines the rank directly from the Lie
dimension. No choice of Tate basis enters this dimension calculation.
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
open Filter Topology

/-- The marking rank of any rational abelian variety is twice its dimension. -/
theorem period_rank (A : AV ℚ) {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
    (m : Mark A.toGS.spec η) : m.n = A.dim * 2 := by
  have hd : A.dim = m.d := (lieBasis_iff A m.d).mp ⟨m.b⟩
  have hr : Module.finrank ℝ (Fin m.d → ℂ) = m.n := by
    rw [Module.finrank_eq_card_basis m.periods.P, Fintype.card_fin]
  rw [← hr, Module.finrank_pi_fintype, hd]
  simp [Complex.finrank_real_complex]

/-- The two law specifications and two concrete arithmetic inputs imply
the target with the affine point counts and the thirteen excluded values. -/
theorem of_image_and_trace
    (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (image : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
      ∀ (η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (m : Mark (Cubic.ec E).toAV.toGS.spec η),
        ∃ p : Nat.Primes, ∀ B : Matrix (Fin m.n) (Fin m.n) ℤ_[p], IsUnit B.det →
          ∃ σ, (m.rhoZ p σ).val = B)
    (trace : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
      (η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (m : Mark (Cubic.ec E).toAV.toGS.spec η)
      (p : Nat.Primes), ∀ᶠ v in cofinite, (m.rhoZ p ((canonical ℚ).frob v)).val.trace =
        (ModularityConjecture.WeierstrassCurve.ap E ((canonical ℚ).q v) : ℤ_[p]))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (_ha : -1 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  let A := (Cubic.ec E).toAV
  let η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hA : A.toGS.spec.IsAV := A.spec_isAV
  obtain ⟨m⟩ := (st.2 ℚ A.toGS.spec η hA).1
  have hdim : A.dim = 1 := (Cubic.ec E).dim_eq_one
  have hn : m.n = 2 := by rw [period_rank A m, hdim, one_mul]
  obtain ⟨p, hi⟩ := image E hCM η m
  exact of_arithmetic E st dist hA m hn p hi (trace E η m p) hab

end SatoTateElliptic.F387
