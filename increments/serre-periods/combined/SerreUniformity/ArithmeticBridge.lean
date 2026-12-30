import SerreUniformity.Principal
import SerreUniformity.NormClassification
import SerreUniformity.IntegralReduction

/-!
# Arithmetic inputs for the list version of uniformity

The size estimate is required only at prime absolute discriminants congruent
to three modulo eight. The local test only concerns the first three powers
of primes. The modular equation uses only the division branch.
-/

open UpperHalfPlane Modular
open scoped AddSubgroup Classical

namespace SerreUniformity

theorem discr_residues {a b c : ℤ} (hd : b ^ 2 - 4 * a * c < 0) :
    let d : ℕ := (4 * a * c - b ^ 2).toNat
    0 < d ∧ (d % 4 = 0 ∨ d % 4 = 3) ∧ b ^ 2 - 4 * a * c = -(d : ℤ) := by
  intro d
  have he : (d : ℤ) = 4 * a * c - b ^ 2 := Int.toNat_of_nonneg (by omega)
  have hm : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    have h : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rw [sq, Int.mul_emod]
    rcases h with e|e|e|e <;> rw [e] <;> decide
  rw [mul_assoc] at he
  omega

/-- The order of discriminant -d has a reduced primitive point of integral j. -/
def IntegralCMOrder (d : ℕ) : Prop :=
  ∃ (τ : ℍ) (a b c m : ℤ), 0 < a ∧ |b| ≤ a ∧ a ≤ c ∧
    Int.gcd a (Int.gcd b c) = 1 ∧
    (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0 ∧
    b ^ 2 - 4 * a * c = -(d : ℤ) ∧ jInvariant τ = (m : ℂ)

theorem list_of_three_inputs (eqns : DivisionEquations)
    (local_forms : ∀ d, IntegralCMOrder d → SmallFormObstruction d)
    (prime_bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    RationalSingularModuli := by
  intro τ a b c ha hb hc hp hq hd q hj
  obtain ⟨m, rfl⟩ := integer_of_rational_quadratic eqns τ a b c ha hq hd q hj
  rw [Rat.cast_intCast] at hj
  let d : ℕ := (4 * a * c - b ^ 2).toNat
  obtain ⟨hd0, hm, he⟩ := discr_residues hd
  have horder : IntegralCMOrder d := ⟨τ, a, b, c, m, ha, hb, hc, hp, hq, he, hj⟩
  have hlist := class_discriminant_of_bound hd0 hm (local_forms d horder) (prime_bound d horder)
  apply reduced_integral_value ha hb hc hp hq _ hj
  rw [he]
  exact hlist

theorem uniformity_of_arithmetic (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (eqns : DivisionEquations)
    (local_forms : ∀ d, IntegralCMOrder d → SmallFormObstruction d)
    (prime_bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  uniformity_of_classification B geom (list_of_three_inputs eqns local_forms prime_bound)

#print axioms uniformity_of_arithmetic
end SerreUniformity
