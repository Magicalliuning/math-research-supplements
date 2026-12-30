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

public import SatoTateElliptic.CofinitePrincipal
public import F387.PlateDiscriminant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Acquire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# The maximal quadratic field attached to a rational CM curve

F387 supplies generators at the good places of the reference curve.
The finite exceptional set is removed by the Dedekind-domain argument.
This concerns the maximal order. A rational curve isogenous to the reference
curve may have a nonmaximal multiplier order.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open NumberField Filter IsDedekindDomain

theorem disc_negative [Plate] : gB ^ 2 + 4 * gA < 0 := by
  have h := congrArg Complex.re sq_gRoot
  simp only [sq, Complex.mul_re, gRoot_re, Complex.add_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero] at h
  have hr : (gB : ℝ) ^ 2 + 4 * (gA : ℝ) < 0 := by
    nlinarith [sq_pos_of_pos gRoot_im_pos]
  exact_mod_cast hr

theorem palette_pid [Palette] : IsPrincipalIdealRing (𝓞 gField) := by
  let e : FPlace gField ≃ HeightOneSpectrum (𝓞 gField) := FPlace.equivPrime
  have hs : ∀ᶠ p : Nat.Primes in cofinite, Sound p := refE.eventually_goodAt
  have hv : ∀ᶠ w : FPlace gField in cofinite, Sound w.p :=
    FPlace.tendsto_p.eventually hs
  have ht : Tendsto e.symm cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton
      (fun v => (Set.finite_singleton v).preimage e.symm.injective.injOn)
  apply CofinitePrincipal.of_cofinite_principal
  filter_upwards [ht.eventually hv] with w hw
  obtain ⟨a, ha⟩ := exists_sailing (e.symm w) hw
  refine ⟨gOrder a, ha.span.trans ?_⟩
  change (e (e.symm w)).asIdeal = w.asIdeal
  rw [e.apply_symm_apply]

theorem palette_class_number [Palette] : classNumber gField = 1 :=
  classNumber_eq_one_iff.mpr palette_pid

theorem cm_yields_principal_field (E : EC ℚ) (h : CM E) :
    ∃ c : Palette, E.Isogenous (@refE c).toGS ∧
      classNumber (@gField c.toPlate) = 1 := by
  obtain ⟨c, hc⟩ := Acquire.fromCM E h
  letI := c
  exact ⟨c, hc, palette_class_number⟩

theorem palette_disc_listed [Palette]
    (hc : ∀ m : ℕ, Squarefree m → (∃ z : gField, z ^ 2 = -(m : gField)) →
      classNumber gField = 1 → m ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) :
    (gB ^ 2 + 4 * gA).natAbs ∈ QuadFormReduction.heegnerAbs := by
  have hn := disc_negative
  apply plate_heegner _ _ _ palette_pid hc <;> omega

end SatoTateElliptic.F387
