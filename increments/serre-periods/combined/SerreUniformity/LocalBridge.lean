import SerreUniformity.ArithmeticBridge
import SerreUniformity.SplitRoot

/-!
# From same-discriminant neighbours to the small-form test
-/
open Modular UpperHalfPlane
open scoped AddSubgroup Classical
namespace SerreUniformity

/-- In every integral CM order, degree-prime neighbours of the same
discriminant are equivalent for all sufficiently large primes.
The threshold can depend on the particular primitive equation. -/
def IntegralNeighborCondition : Prop :=
  ∀ (τ : ℍ) (a b c m : ℤ), 0 < a → |b| ≤ a → a ≤ c →
    Int.gcd a (Int.gcd b c) = 1 →
    (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0 →
    b ^ 2 - 4 * a * c < 0 → jInvariant τ = (m : ℂ) →
    EventualCollisions τ a b c

theorem obstruction_of_neighbors (h : IntegralNeighborCondition)
    (d : ℕ) (ho : IntegralCMOrder d) : SmallFormObstruction d := by
  obtain ⟨τ, a, b, c, m, ha, hb, hc, hp, he, hd, hj⟩ := ho
  by_cases dz : d = 0
  · intro p k r s _ _ _ hlt _
    omega
  have hd0 : 0 < d := by omega
  have hneg : b ^ 2 - 4 * a * c < 0 := by omega
  have hm : d % 4 = 0 ∨ d % 4 = 3 := by
    obtain ⟨_, hmod, hdis⟩ := discr_residues hneg
    have eq : (4 * a * c - b ^ 2).toNat = d := by omega
    rwa [eq] at hmod
  exact small_forms_of_split_norms hd0 hm (large_norms_of_collisions ha hp he hd hm
    (h τ a b c m ha hb hc hp he hneg hj))

theorem uniformity_of_neighbors (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (eqns : DivisionEquations)
    (neighbors : IntegralNeighborCondition)
    (prime_bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    SerreUniformityStatement :=
  uniformity_of_arithmetic B geom eqns (obstruction_of_neighbors neighbors) prime_bound

#print axioms uniformity_of_neighbors
end SerreUniformity
