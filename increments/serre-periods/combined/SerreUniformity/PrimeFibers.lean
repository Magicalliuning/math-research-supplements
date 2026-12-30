import SerreUniformity.LocalBridge
import SerreUniformity.FiberSeparation
import SerreUniformity.FiniteClasses
import SerreUniformity.Orbit

/-!
# From prime modular fibres to the integer CM orbit condition

Only a congruence after specializing at an integer is used. Integrality
of the neighbouring invariant follows from the same monic polynomial.
-/
open UpperHalfPlane Modular Polynomial
open scoped MatrixGroups AddSubgroup Classical
namespace SerreUniformity

def PrimeFibers : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (τ : ℍ) (m : ℤ), jInvariant τ = (m : ℂ) →
    ∃ P : ℤ[X], P.Monic ∧
      P.map (Int.castRingHom (ZMod p)) = (X - C (m : ZMod p)) ^ (p + 1) ∧
      ∀ (k : ℤ) (w : ℍ), (p : ℂ) * w = (τ : ℂ) + k → aeval (jInvariant w) P = 0

theorem neighbor_eqn {τ : ℍ} {p : ℕ} (hp : 0 < p)
    {a b c : ℤ} (ha : 0 < a)
    (h : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    {k : ℤ} (hk : (p : ℤ) ∣ a * k ^ 2 - b * k + c) :
    ∃ (w : ℍ) (A B C : ℤ), (p : ℂ) * w = (τ : ℂ) + k ∧ 0 < A ∧
      B ^ 2 - 4 * A * C = b ^ 2 - 4 * a * c ∧
      (A : ℂ) * (w : ℂ) ^ 2 + (B : ℂ) * w + C = 0 := by
  obtain ⟨C, hc⟩ := hk
  have hpos : 0 < (((τ : ℂ) + k) / p).im := by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.intCast_im, add_zero]
    exact div_pos τ.im_pos (by exact_mod_cast hp)
  let w : ℍ := ⟨_, hpos⟩
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hw : (p : ℂ) * w = (τ : ℂ) + k := mul_div_cancel₀ _ hpn
  refine ⟨w, a * p, b - 2 * a * k, C, hw, by positivity, ?_, ?_⟩
  · linear_combination 4 * a * hc
  · have hh : (a : ℂ) * k ^ 2 - b * (k : ℂ) + c = (p : ℂ) * C := by exact_mod_cast hc
    apply mul_left_cancel₀ hpn
    rw [mul_zero]
    push_cast at hh ⊢
    linear_combination h - hh +
      ((a : ℂ) * ((p : ℂ) * w + (τ : ℂ) + k) + (b : ℂ) - 2 * a * (k : ℂ)) * hw

theorem neighbors_of_prime_fibers (fibers : PrimeFibers)
    (separate : ∀ z w : ℍ, jInvariant z = jInvariant w → ∃ g : SL(2, ℤ), g • z = w) :
    IntegralNeighborCondition := by
  intro τ a b c m ha _ _ _ h hd hj
  obtain ⟨S, hS⟩ := finite_values_of_discriminant _ hd
  obtain ⟨L, hL⟩ := separate_finite_fiber S m
  refine ⟨L, fun p hp hlarge k hk => ?_⟩
  obtain ⟨w, A, B, C, hw, hA, hdisc, hq⟩ := neighbor_eqn hp.pos ha h hk
  obtain ⟨P, hm, hr, hv⟩ := fibers p hp τ m hj
  have he := hv k w hw
  have hi : IsIntegral ℤ (jInvariant w) := ⟨P, hm, by rw [← aeval_def]; exact he⟩
  have eq := hL p hp hlarge (jInvariant w) (hS w A B C hA hdisc hq) hi P he (p + 1) hr
  obtain ⟨g, hg⟩ := separate τ w (hj.trans eq.symm)
  exact ⟨g, by rw [hg]; exact hw⟩

theorem uniformity_of_prime_fibers (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (eqns : DivisionEquations) (fibers : PrimeFibers)
    (bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    SerreUniformityStatement :=
  uniformity_of_neighbors B geom eqns
    (neighbors_of_prime_fibers fibers equal_invariants_same_orbit) bound

#print axioms neighbors_of_prime_fibers
#print axioms uniformity_of_prime_fibers
end SerreUniformity
