import SerreUniformity.PoleGraphs
import SerreUniformity.ExpansionTransfer
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial UpperHalfPlane
open scoped Polynomial.Bivariate
namespace SerreUniformity

theorem map_graph_eval {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]
    (P : ℤ[X][Y]) (x y : K) :
    aevalAeval x y (P.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))) =
      aevalAeval x y P := by
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have e : (aevalAeval x y : (ZMod p)[X][Y] →ₐ[ZMod p] K).toRingHom.comp
      (Polynomial.mapRingHom f) = (aevalAeval x y : ℤ[X][Y] →ₐ[ℤ] K).toRingHom := by
    ext <;> simp [f]
  exact DFunLike.congr_fun e P

/-- Only one coefficientwise specialization is needed for both graph equations. -/
theorem graph_identities_of_series {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [Algebra (ZMod p) K]
    (φ : PowerSeries ℤ →+* K) (hne : φ PowerSeries.X ≠ 0)
    (x : K) (hx : Transcendental (ZMod p) x)
    (f g : ℍ → ℂ) (hf : Represents φ f x) (hg : Represents φ g (x ^ p))
    (P : ℤ[X][Y]) (hd : P.natDegree ≤ p + 1)
    (hl : ∀ z, aevalAeval (f z) (g z) P = 0)
    (hr : ∀ z, aevalAeval (g z) (f z) P = 0) :
    PrimeGraphIdentities p P := by
  refine ⟨hd, graphs_of_test_point x hx p _ ?_ ?_⟩
  · rw [map_graph_eval]
    exact (hf.bivariate hg P).zero_of_vanish hne hl
  · rw [map_graph_eval]
    exact (hg.bivariate hf P).zero_of_vanish hne hr

/-- A normalized integral numerator and its expanded series provide a
test point in the fraction field of power series in prime characteristic. -/
theorem graph_identities_of_numerator {p : ℕ} (hp : p.Prime)
    (J : PowerSeries ℤ) (hJ : J.constantCoeff = 1) (f g : ℍ → ℂ)
    (hf : ∀ z : ℍ, HasSum (fun i ↦ (J.coeff i : ℂ) * Function.Periodic.qParam 1 z ^ i)
      (Function.Periodic.qParam 1 z * f z))
    (hg : ∀ z : ℍ, HasSum (fun i ↦
      ((PowerSeries.expand p hp.ne_zero J).coeff i : ℂ) * Function.Periodic.qParam 1 z ^ i)
      (Function.Periodic.qParam 1 z ^ p * g z))
    (P : ℤ[X][Y]) (hd : P.natDegree ≤ p + 1)
    (hl : ∀ z, aevalAeval (f z) (g z) P = 0)
    (hr : ∀ z, aevalAeval (g z) (f z) P = 0) :
    PrimeGraphIdentities p P := by
  have : Fact p.Prime := ⟨hp⟩
  let R := PowerSeries (ZMod p)
  let K := FractionRing R
  let ι := algebraMap R K
  let ψ := PowerSeries.map (Int.castRingHom (ZMod p))
  let φ := ι.comp ψ
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have hq : (PowerSeries.X : R) ≠ 0 := PowerSeries.X_ne_zero
  have hnu : ¬ IsUnit (PowerSeries.X : R) := by
    intro hu
    have h := PowerSeries.isUnit_constantCoeff _ hu
    simp at h
  have hu : IsUnit (ψ J) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    unfold ψ
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hJ, map_one]
    exact isUnit_one
  let x : K := φ J / φ PowerSeries.X
  have hxq : ψ PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have hx : Transcendental (ZMod p) x := by
    change Transcendental (ZMod p) (ι (ψ J) / ι (ψ PowerSeries.X))
    rw [hxq]
    exact transcendental_pole (ZMod p) inj hq hnu hu
  have hne : φ PowerSeries.X ≠ 0 := by
    change ι (ψ PowerSeries.X) ≠ 0
    rw [hxq]
    exact (map_ne_zero_iff ι inj).mpr hq
  have he : φ J = φ PowerSeries.X * x := (mul_div_cancel₀ _ hne).symm
  refine graph_identities_of_series φ hne x hx f g ?_ ?_ P hd hl hr
  · exact ⟨1, J, by simpa only [pow_one] using hf, by rw [pow_one]; exact he⟩
  · refine ⟨p, PowerSeries.expand p hp.ne_zero J, hg, ?_⟩
    change ι (PowerSeries.map _ _) = _
    rw [expansion_frobenius hp, map_pow]
    change φ J ^ p = _
    rw [he, mul_pow]

#print axioms graph_identities_of_numerator
end SerreUniformity
