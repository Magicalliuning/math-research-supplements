import SerreUniformity.PrimeFibers
import SerreUniformity.SpecializeGraphs

/-!
# From integral modular polynomials to the arithmetic uniformity reduction
-/
open UpperHalfPlane Modular Polynomial
open scoped Polynomial.Bivariate AddSubgroup Classical
namespace SerreUniformity

def GraphEquations : Prop :=
  ∀ n : ℕ, 0 < n → ∃ P : ℤ[X][Y], P.Monic ∧
    (¬ IsSquare n → IsUnit (P.eval (X : ℤ[X])).leadingCoeff) ∧
    (∀ z : ℍ, P.eval₂ (aeval (jInvariant z)).toRingHom
      (jInvariant (ofComplex ((z : ℂ) / n))) = 0) ∧
    (n.Prime → PrimeGraphIdentities n P)

theorem division_of_graphs (h : GraphEquations) : DivisionEquations := by
  intro n hn
  obtain ⟨P, hm, hu, hr, _⟩ := h n hn
  exact ⟨P, hm, hu, hr⟩

theorem fibers_of_graphs (h : GraphEquations) : PrimeFibers := by
  intro p hp τ m hτ
  obtain ⟨P, hm, _, hr, hg⟩ := h p hp.pos
  refine ⟨P.map (evalRingHom m), hm.map _, specialize_graphs hp hm (hg hp) m, ?_⟩
  intro k w hw
  let g := ModularGroup.T ^ k
  have hshift : (↑(g • τ) : ℂ) / p = w := by
    rw [show (↑(g • τ) : ℂ) = τ + k from ModularGroup.coe_T_zpow_smul_eq τ,
      ← hw, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero : (p : ℂ) ≠ 0)]
  have hv := hr (g • τ)
  rw [hshift, ofComplex_apply, jInvariant_smul, hτ] at hv
  rw [aeval_def, eval₂_map]
  have he : (algebraMap ℤ ℂ).comp (evalRingHom m) = (aeval (m : ℂ)).toRingHom := by
    ext <;> simp
  rw [he]
  exact hv

theorem uniformity_of_graph_equations (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (eqns : GraphEquations)
    (bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    SerreUniformityStatement :=
  uniformity_of_prime_fibers B geom (division_of_graphs eqns) (fibers_of_graphs eqns) bound

#print axioms uniformity_of_graph_equations
end SerreUniformity
