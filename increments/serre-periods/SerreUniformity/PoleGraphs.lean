import SerreUniformity.SpecializeGraphs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Detecting a prime graph identity in a formal expansion

A series with a simple pole remains transcendental over the coefficient
field after reduction as long as its leading coefficient survives.
The two graph identities can therefore be tested by substitution in
a single field of formal expansions.
-/

open Polynomial
open scoped Polynomial.Bivariate
namespace SerreUniformity

theorem transcendental_pole (F : Type) [Field F] {R K : Type}
    [CommRing R] [IsDomain R] [Field K] [Algebra F R] [Algebra R K] [Algebra F K]
    [IsScalarTower F R K] (inj : Function.Injective (algebraMap R K))
    {q U : R} (hq : q ≠ 0) (hn : ¬ IsUnit q) (hu : IsUnit U) :
    Transcendental F (algebraMap R K U / algebraMap R K q) := by
  obtain ⟨u, rfl⟩ := hu
  let z := q * (↑u⁻¹ : R)
  have hz : z ≠ 0 := mul_ne_zero hq (u⁻¹).ne_zero
  have hnu : ¬ IsUnit z := fun h => hn (isUnit_of_mul_isUnit_left h)
  have ht : Transcendental F z := Transcendental.of_not_isUnit hz hnu
  have hK : Transcendental F (algebraMap R K z) := (transcendental_algebraMap_iff inj).mpr ht
  intro ha
  apply hK
  have he : algebraMap R K z =
      (algebraMap R K (u : R) / algebraMap R K q)⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
    simp [z]
  rw [he]
  exact ha.inv

theorem graphs_of_test_point {F K : Type} [Field F] [Field K] [Algebra F K]
    (x : K) (hx : Transcendental F x) (n : ℕ) (Q : F[X][Y])
    (hl : aevalAeval x (x ^ n) Q = 0) (hr : aevalAeval (x ^ n) x Q = 0) :
    aevalAeval (X : F[X]) (X ^ n) Q = 0 ∧ aevalAeval ((X : F[X]) ^ n) X Q = 0 := by
  have aux (a b : F[X]) (h : aevalAeval (aeval x a) (aeval x b) Q = 0) :
      aevalAeval a b Q = 0 := by
    have hf : (aeval x : F[X] →ₐ[F] K).comp (aevalAeval a b : F[X][Y] →ₐ[F] F[X]) =
        aevalAeval (aeval x a) (aeval x b) := by ext <;> simp
    apply (transcendental_iff_injective.mp hx)
    rw [map_zero]
    exact (DFunLike.congr_fun hf Q).trans h
  exact ⟨aux _ _ (by simpa using hl), aux _ _ (by simpa using hr)⟩

theorem expansion_frobenius {p : ℕ} (hp : p.Prime) (J : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.expand p hp.ne_zero J) =
      (PowerSeries.map (Int.castRingHom (ZMod p)) J) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [PowerSeries.map_expand]
  have hφ : frobenius (ZMod p) p = RingHom.id _ := by
    apply RingHom.ext
    exact fun x => ZMod.pow_card x
  simpa only [hφ, PowerSeries.map_id, id_eq] using
    (PowerSeries.map_frobenius_expand p hp.ne_zero
      (f := PowerSeries.map (Int.castRingHom (ZMod p)) J))

#print axioms graphs_of_test_point
#print axioms expansion_frobenius
#print axioms transcendental_pole
end SerreUniformity
