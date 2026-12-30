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

public import F387.Geometric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
public import SatoTateElliptic.PeriodInput
public import SatoTateElliptic.PeriodIdentity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arch

/-!
# From noninteger endomorphisms to a multiplier of the normalized period lattice

The final predicate is spelled out to expose every constant in the D01
period-lattice definition. The two invariants are fixed by the differential
equation in the coordinate of the given rational Weierstrass equation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.Common BSD.Common.Cubic BSD.P6 BSD.P6.Prim BSD.P6.Star
open BSDSpec BSDSpec.Trace
open Filter Topology
open scoped Analytic

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private theorem lifted_basis (A : EC ℚ) (e : ℂ ≃L[ℝ] A.LieOver ℂ) :
    ∃ L : PeriodPair, ∀ z : ℂ, A.expOver ℂ (e z) = 0 ↔ z ∈ L.lattice := by
  obtain ⟨L, hL⟩ := PeriodIdentity.period_pair_of_lattice
    (ZLattice.comap ℝ A.betti e.toLinearMap)
  refine ⟨L, fun z => ?_⟩
  rw [hL]
  rfl

theorem lattice_exists :
    ∃ L : PeriodPair, ∀ z : ℂ, flatExp E ℂ z = 0 ↔ z ∈ L.lattice :=
  lifted_basis (Cubic.ec E) ((dtOver E ℂ).symm.restrictScalars ℝ).toContinuousLinearEquiv

theorem period_multiplier (h : Prim.CM (Cubic.ec E)) :
    ∃ c : ℂ, (∀ n : ℤ, c ≠ n) ∧
      ∀ z : ℂ, flatExp E ℂ z = 0 → flatExp E ℂ (c * z) = 0 := by
  obtain ⟨r⟩ := Acquire.spark (Cubic.ec E)
  obtain ⟨c, hc, hs⟩ := (r.sounding h).scale
  refine ⟨c, hc, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := r.scale ((dtOver E ℂ).symm z)
  rw [flatExp_def, ← ha] at hz
  have hm := hs a (r.mem_grid.mpr hz)
  rw [flatExp_def, ← smul_eq_mul, map_smul, ← ha, smul_smul]
  exact r.mem_grid.mp hm

private def direction : (Cubic.grp E).LieOver ℂ := (dtOver E ℂ).symm 1
private lemma dt_direction : dtOver E ℂ (direction E) = 1 := (dtOver E ℂ).apply_symm_apply 1

private lemma exp_ray (z : ℂ) :
    (Cubic.grp E).expOver ℂ (z • direction E) = flatExp E ℂ z := by
  rw [flatExp_def, direction, ← map_smul, smul_eq_mul, mul_one]
  rfl

def shifted (z : ℂ) : ℂ := x (flatExp E ℂ z) + (E.b₂ : ℂ) / 12

theorem shifted_leading :
    Tendsto (fun z : ℂ => z ^ 2 * shifted E z) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Star.principal_exp E (direction E) (by rw [dt_direction]; exact one_ne_zero)).1
  simp only [dt_direction, one_pow, div_one, exp_ray] at h
  have hzero : Tendsto (fun z : ℂ => z ^ 2 * ((E.b₂ : ℂ) / 12)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ => z ^ 2 * ((E.b₂ : ℂ) / 12)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  simpa only [shifted, mul_add, add_zero] using h.add hzero

theorem shifted_deriv (z : ℂ) (hz : flatExp E ℂ z ≠ 0) :
    HasDerivAt (shifted E)
      (2 * y (flatExp E ℂ z) + (E.a₁ : ℂ) * x (flatExp E ℂ z) + (E.a₃ : ℂ)) z := by
  have h := Star.hasDerivAt_x E (direction E) (flatExp E ℂ z) hz
  have h' := h.comp_of_eq z ((hasDerivAt_id' z).sub_const z) (sub_self z).symm
  have he (t : ℂ) : flatExp E ℂ z + (Cubic.grp E).expOver ℂ ((t - z) • direction E) =
      flatExp E ℂ t := by
    rw [exp_ray, ← map_add, add_sub_cancel]
  simp only [dt_direction, mul_one, Function.comp_def, he] at h'
  exact h'.add_const _

theorem shifted_equation (z : ℂ) (hz : flatExp E ℂ z ≠ 0) :
    deriv (shifted E) z ^ 2 = 4 * shifted E z ^ 3 -
      ((E.c₄ : ℂ) / 12) * shifted E z - (E.c₆ : ℂ) / 216 := by
  have heq := (WeierstrassCurve.Affine.equation_iff ..).mp (Star.equation hz)
  rw [(shifted_deriv E z hz).deriv]
  have hrat (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := by simp
  simp only [WeierstrassCurve.toAffine, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    hrat] at heq
  simp only [shifted, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  push_cast
  linear_combination 4 * heq

theorem period_invariants (L : PeriodPair) (hl : ∀ z : ℂ, flatExp E ℂ z = 0 ↔ z ∈ L.lattice) :
    L.g₂ = (E.c₄ : ℂ) / 12 ∧ L.g₃ = (E.c₆ : ℂ) / 216 := by
  apply PeriodIdentity.recognize L (shifted E)
  · intro z
    unfold shifted
    rw [map_neg, Star.x_neg_ec]
  · intro z w hw
    unfold shifted
    rw [map_add, (hl w).mpr hw, add_zero]
  · exact fun z hz => (shifted_deriv E z (mt (hl z).mp hz)).differentiableAt
  · exact shifted_leading E
  · exact fun z hz => shifted_equation E z (mt (hl z).mp hz)

theorem period_cm_of_geometric (h : Prim.CM (Cubic.ec E)) :
    PeriodCM E := by
  obtain ⟨L, hL⟩ := lattice_exists E
  obtain ⟨h₂, h₃⟩ := period_invariants E L hL
  obtain ⟨c, hc, hs⟩ := period_multiplier E h
  exact ⟨algebraMap ℚ ℂ, L, h₂, h₃, c, hc, fun z hz => (hL _).mp (hs z ((hL z).mpr hz))⟩

theorem of_period_classification (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (hc : PeriodClassification)
    (hCM : ¬ SatoTateConjecture.HasCM E) (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) :=
  of_cm_classification st dist (fun W _ h => hc W (period_cm_of_geometric W h)) E hCM a b ha hab hb

end SatoTateElliptic.F387
