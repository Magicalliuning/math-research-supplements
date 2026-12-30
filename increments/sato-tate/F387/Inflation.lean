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

public import F387.Coefficient
public import F387.PointFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Recovering the arithmetic trace from the Euler polynomial

F387 uses geometric Frobenius in the Euler factor. The linear coefficient
of its reverse after the classical change of variable is minus the norm
times the geometric trace. The marking supplies a nondegenerate form
with cyclotomic multiplier. This gives the arithmetic trace without a
choice of diagonalization or any division by a possibly nonunit entry.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.Common BSD.Comparator.Elliptic
open BSDSpec BSDSpec.Abelian BSDSpec.Trace BSDSpec.Trace.Sato
open Matrix Polynomial Filter Topology

/-- Trace duality for a similitude of a generically nondegenerate form.
Using the adjugate keeps the statement over the original integral domain. -/
theorem trace_similitude {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    (A B P : Matrix ι ι R) (c : R) (hi : A * B = 1) (hd : P.det ≠ 0)
    (hs : Aᵀ * P * A = c • P) : A.trace = c * B.trace := by
  have h := congrArg (fun M : Matrix ι ι R => M * B) hs
  change Aᵀ * P * A * B = (c • P) * B at h
  rw [Matrix.mul_assoc, hi, Matrix.mul_one, smul_mul_assoc] at h
  have k := congrArg (fun M : Matrix ι ι R => (M * P.adjugate).trace) h
  change (Aᵀ * P * P.adjugate).trace = ((c • (P * B)) * P.adjugate).trace at k
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, mul_smul_comm, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_transpose, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_mul_cycle, Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at k
  apply mul_left_cancel₀ hd
  rw [k]
  ring

theorem marked_trace_inverse {A : Points ℚ} {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
    (m : Mark A η) (p : Nat.Primes) (v : FPlace ℚ) (hp : p ≠ v.p) :
    (m.rhoZ p v.arithFrob).val.trace =
      (v.q : ℤ_[p]) * (m.rhoZ p v.arithFrob⁻¹).val.trace := by
  let P := m.form.map (Int.castRingHom ℤ_[p])
  have hd : P.det ≠ 0 := by
    change ((Int.castRingHom ℤ_[p]).mapMatrix m.form).det ≠ 0
    rw [← RingHom.map_det]
    change (m.form.det : ℤ_[p]) ≠ 0
    exact_mod_cast m.nondeg
  have hs := m.simil p v.arithFrob
  change (m.rhoZ p v.arithFrob).valᵀ * P * (m.rhoZ p v.arithFrob).val =
    (cyc ℚ p v.arithFrob).val • P at hs
  rw [cyc_arithFrob v hp.symm] at hs
  apply trace_similitude _ _ P _ _ hd hs
  rw [map_inv]
  exact (m.rhoZ p v.arithFrob).mul_inv

theorem inflate_coeff_one (q : Nat.Primes) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    (inflate q T.charpoly).coeff 1 = -LinearMap.trace ℂ V T * (q.val : ℂ) := by
  let b := Module.finBasis ℂ V
  rw [inflate, comp_C_mul_X_coeff, pow_one, LinearMap.trace_eq_matrix_trace _ b,
    ← LinearMap.charpoly_toMatrix T b, Matrix.reverse_charpoly,
    Matrix.coeff_charpolyRev_eq_neg_trace]

private theorem unram_complex (A : AV ℚ) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    (v : FPlace ℚ) (hgood : A.GoodAt v) (hp : p ≠ v.p) :
    v.inertia ≤ (A.ρVC p).ker := by
  intro g hg
  have hu := (AV.AVEulerImpl.unram A v hgood p hp) hg
  rw [MonoidHom.mem_ker] at hu ⊢
  unfold GS.ρVC GS.ρV
  rw [Representation.baseChange_apply, Representation.baseChange_apply, hu,
    LinearMap.baseChange_one, LinearMap.baseChange_one]

private theorem charTrace (A : AV ℚ) {η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
    (m : Mark A.toGS.spec η) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (g : Galois ℚ) :
    LinearMap.trace ℂ _ (A.ρVC p g) =
      algebraMap ℚ_[p] ℂ (algebraMap ℤ_[p] ℚ_[p] (m.rhoZ p g).val.trace) := by
  let b := (Pi.basisFun ℤ_[p] (Fin m.n)).map (coordinates A.toGS m p)
  have : Module.Finite ℤ_[p] (A.Tp p) := Module.Finite.of_basis b
  have : Module.Free ℤ_[p] (A.Tp p) := Module.Free.of_basis b
  unfold GS.ρVC GS.ρV
  rw [Representation.baseChange_apply, Representation.baseChange_apply,
    LinearMap.trace_baseChange, LinearMap.trace_baseChange, trace_compare A.toGS m p g]

theorem trace_eq_ap (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (η : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (m : Mark (Cubic.ec E).toAV.toGS.spec η) (p : Nat.Primes) :
    ∀ᶠ q : Nat.Primes in cofinite, (m.rhoZ p (ratPlace q).arithFrob).val.trace =
      (ModularityConjecture.WeierstrassCurve.ap E q.val : ℤ_[p]) := by
  let A := (Cubic.ec E).toAV
  let := padicComplex p
  have hgood : ∀ᶠ q : Nat.Primes in cofinite, A.GoodAt (ratPlace q) := A.eventually_goodAt
  have hne : ∀ᶠ q : Nat.Primes in cofinite, p ≠ q := by
    change {q | ¬p ≠ q}.Finite
    simpa [eq_comm] using Set.finite_singleton p
  filter_upwards [eventual_factor E, hgood, hne] with q hpoly hg hp
  have h := count_inflate E A (CategoryTheory.Iso.refl _) q hpoly
  have hk := unram_complex A p (ratPlace q) hg hp
  have hq : p ≠ (ratPlace q).p := hp
  have hc := congrArg (fun P : ℂ[X] => P.coeff 1) h
  change ((1 - C (ModularityConjecture.WeierstrassCurve.ap E q.val) * X +
      C (q.val : ℤ) * X ^ 2 : ℤ[X]).map (algebraMap ℤ ℂ)).coeff 1 =
    (inflate q (A.euler (ratPlace q))).coeff 1 at hc
  rw [(AV.AVEulerImpl.compatible A).eq_frobPoly (ratPlace q) p hq,
    frobPoly_unramified true _ _ hk, FPlace.frob_true, inflate_coeff_one,
    charTrace A m p] at hc
  have hleft (a : ℤ) :
      (((1 - C a * X + C (q.val : ℤ) * X ^ 2 : ℤ[X]).map (algebraMap ℤ ℂ)).coeff 1) =
      -(a : ℂ) := by
    rw [coeff_map]
    simp [Polynomial.coeff_one, coeff_add, coeff_sub, coeff_X_pow]
  rw [hleft] at hc
  rw [marked_trace_inverse m p (ratPlace q) hq]
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  apply (algebraMap ℚ_[p] ℂ).injective
  change algebraMap ℚ_[p] ℂ (algebraMap ℤ_[p] ℚ_[p]
    ((q.val : ℤ_[p]) * (m.rhoZ p (ratPlace q).arithFrob⁻¹).val.trace)) = _
  rw [map_mul, map_mul, map_natCast, map_natCast, map_intCast, map_intCast]
  linear_combination hc

/-- The trace comparison is a conclusion. Only the two upstream law goals and
the arithmetic full-image input remain. -/
theorem of_full_image (st : Sato.Goal canonical) (dist : Law.Goal canonical)
    (image : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
      ∃ p : Nat.Primes, ∀ B : Matrix (Cubic.ec E).cof.ι (Cubic.ec E).cof.ι ℤ_[p],
        IsUnit B.det → ∃ σ, (Cubic.ec E).cof.act p σ = B)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hCM : ¬ SatoTateConjecture.HasCM E)
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (SatoTateConjecture.primeCountInInterval E a b N : ℝ) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 (SatoTateConjecture.satoTateMeasure a b)) := by
  refine of_image_and_trace st dist ?_ ?_ E hCM a b ha hab hb
  · intro W _ hW η m
    obtain ⟨p, h⟩ := image W hW
    exact ⟨p, image_compare _ m p (coefficient_full (Cubic.ec W).toAV.toGS p h)⟩
  · intro W _ η m p
    rw [canonical_rat]
    exact trace_eq_ap W η m p

end SatoTateElliptic.F387
