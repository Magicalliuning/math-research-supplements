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

public import F387.RankTwo
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Rank two in a variable marking, with one surjective integral realization -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open MeasureTheory Filter Topology Matrix
open scoped Classical

local notation "G" => GL (Fin 2) ℂ

theorem lattice_image (c : View) (R : Galois ℚ →* GL (Fin 2) ℤ_[c.ℓ])
    (hR : ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[c.ℓ], IsUnit A.det → ∃ σ, (R σ).val = A)
    (a b d e : ℤ) (g : G)
    (hg : g.val = !![(1 + (c.ℓ.val : ℤ) * a : ℂ), ((c.ℓ.val : ℤ) * b : ℂ);
                     ((c.ℓ.val : ℤ) * d : ℂ), (1 + (c.ℓ.val : ℤ) * e : ℂ)]) :
    g ∈ Set.range ((GeneralLinearGroup.map c.z).comp R) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[c.ℓ] :=
    !![1 + (c.ℓ.val : ℤ_[c.ℓ]) * a, (c.ℓ.val : ℤ_[c.ℓ]) * b;
       (c.ℓ.val : ℤ_[c.ℓ]) * d, 1 + (c.ℓ.val : ℤ_[c.ℓ]) * e]
  have hd : IsUnit A.det := by
    by_contra hn
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    have := congrArg PadicInt.toZMod hw
    simp [A, Matrix.det_fin_two] at this
  obtain ⟨σ, hσ⟩ := hR A hd
  refine ⟨σ, Units.ext ?_⟩
  change (R σ).val.map c.z = g.val
  rw [hσ, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A]

/-- Rank elimination before forming any subgroup avoids transporting a
compact group, its topology and its Haar probability along an index cast. -/
theorem of_variable_rank (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (dist : Law.Goal canonical)
    {n : ℕ} (hn : n = 2) (R : (p : Nat.Primes) → Galois ℚ →* GL (Fin n) ℤ_[p])
    {ok : (canonical ℚ).V → Prop} (P : Matrix (Fin n) (Fin n) ℤ)
    (hskew : Pᵀ = -P) (hnd : P.det ≠ 0)
    (law : HasLaw (canonical ℚ) (fun c => (GeneralLinearGroup.map c.z).comp (R c.ℓ))
      ok (P.map (Int.castRingHom ℂ)))
    (c : View)
    (hi : ∀ A : Matrix (Fin n) (Fin n) ℤ_[c.ℓ], IsUnit A.det → ∃ σ, (R c.ℓ σ).val = A)
    (ht : ∀ᶠ v in cofinite, (R c.ℓ ((canonical ℚ).frob v)).val.trace =
      (ModularityConjecture.WeierstrassCurve.ap E ((canonical ℚ).q v) : ℤ_[c.ℓ]))
    (U : Subgroup G) [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1)
    (hm : ∀ a b : ℝ, a ≤ b →
      ((haarProb U).map (fun u : U => u.val.val.trace.re / 2)).real (Set.Icc a b) =
        SatoTateConjecture.satoTateMeasure a b)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  subst n
  refine elliptic_of_rank_two E dist law ?_ ?_ c c.ℓ.property.two_le
    (lattice_image c _ hi) ?_ U hU hm hab
  · ext i j
    have h := congrFun (congrFun hskew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp [h]
  · change ((Int.castRingHom ℂ).mapMatrix P).det ≠ 0
    rw [← RingHom.map_det]
    change (P.det : ℂ) ≠ 0
    exact_mod_cast hnd
  · filter_upwards [ht] with v hv
    change ((R c.ℓ ((canonical ℚ).frob v)).val.map c.z).trace.re = _
    rw [Matrix.trace_fin_two] at hv
    rw [Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add, hv, map_intCast]
    simp


/-- Reduction using the two named upstream goals. It is enough to find a
single marking of a single abelian variety with rank two, full image at one
prime, and the expected trace at almost all finite places. -/
theorem of_mark (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    {A : Points ℚ} (ha : A.IsAV) {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
    (m : Mark A η) (hn : m.n = 2) (p : Nat.Primes)
    (hi : ∀ B : Matrix (Fin m.n) (Fin m.n) ℤ_[p], IsUnit B.det → ∃ σ, (m.rhoZ p σ).val = B)
    (ht : ∀ᶠ v in cofinite, (m.rhoZ p ((canonical ℚ).frob v)).val.trace =
      (ModularityConjecture.WeierstrassCurve.ap E ((canonical ℚ).q v) : ℤ_[p]))
    (U : Subgroup G) [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1)
    (hm : ∀ a b : ℝ, a ≤ b →
      ((haarProb U).map (fun u : U => u.val.val.trace.re / 2)).real (Set.Icc a b) =
        SatoTateConjecture.satoTateMeasure a b)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  have hpos : 0 < m.n := by omega
  have hl := ((st.2 ℚ A η ha).2 m hpos).1
  exact of_variable_rank E dist hn m.rhoZ m.form m.skew m.nondeg hl
    ⟨p, Classical.choice (st.1 p)⟩ hi ht U hU hm hab

end SatoTateElliptic.F387
