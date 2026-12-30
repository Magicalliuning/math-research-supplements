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

public import F387.Inflation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.NonCM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.CM

/-!
# From the intrinsic non-CM condition to the original interval statistic

The integral image input is discharged by F387's open image result.
The two law goals are explicit parameters, so the geometric statement
is separate from the question about the rational CM list.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.Common BSDSpec BSDSpec.Trace
open Filter Topology Matrix

/-- An elliptic curve whose geometric endomorphisms are all integers
has a full integral image in the coefficient coordinates at some prime. -/
theorem full_of_geometric_noncm (E : EC ℚ) (h : ¬ P6.Prim.CM E) :
    ∃ p : Nat.Primes, ∀ B : Matrix E.cof.ι E.cof.ι ℤ_[p], IsUnit B.det →
      ∃ σ, E.cof.act p σ = B := by
  unfold P6.Prim.CM at h
  have he := EC.broad E (not_not.mp h)
  obtain ⟨p, hp⟩ := he.exists
  exact ⟨p, fun B hB => hp.2.full B hB⟩

theorem geometric (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hn : ¬ P6.Prim.CM (Cubic.ec E))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  let A := (Cubic.ec E).toAV
  let η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hA : A.toGS.spec.IsAV := A.spec_isAV
  obtain ⟨m⟩ := (st.2 ℚ A.toGS.spec η hA).1
  have hdim : A.dim = 1 := (Cubic.ec E).dim_eq_one
  have hrank : m.n = 2 := by rw [period_rank A m, hdim, one_mul]
  obtain ⟨p, hp⟩ := full_of_geometric_noncm (Cubic.ec E) hn
  have hfull := image_compare A.toGS m p (coefficient_full A.toGS p hp)
  refine of_arithmetic E st dist hA m hrank p hfull ?_ hab
  rw [canonical_rat]
  exact trace_eq_ap E η m p

/-- Exactly the interval limit in Formal Conjectures, conditional on the
two upstream goals and the one direction of the CM classification used here. -/
theorem of_cm_classification (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (classify : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      P6.Prim.CM (Cubic.ec W) → SatoTateConjecture.HasCM W)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (_ha : -1 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) :=
  geometric st dist E (fun h => hCM (classify E h)) hab

end SatoTateElliptic.F387
