import SerreUniformity.TransferGraphs
import SerreUniformity.GraphBridge

/-!
# The two Frobenius graphs follow from the division branch alone

At prime level p, the same division equation at pτ and at Sτ supplies
the two analytic relations. The integral expansion of qj and coefficient
uniqueness suffice to reduce both identities modulo p.
-/

open UpperHalfPlane Polynomial Modular
open Function.Periodic (qParam)
open scoped Polynomial.Bivariate MatrixGroups AddSubgroup Classical

namespace SerreUniformity

def IntegralNumerator : Prop :=
  ∃ J : PowerSeries ℤ, J.constantCoeff = 1 ∧ ∀ z : ℍ,
    HasSum (fun i ↦ (J.coeff i : ℂ) * qParam 1 z ^ i) (qParam 1 z * jInvariant z)

def BoundedEquations : Prop :=
  ∀ n : ℕ, 0 < n → ∃ P : ℤ[X][Y], P.Monic ∧
    (¬ IsSquare n → IsUnit (P.eval (X : ℤ[X])).leadingCoeff) ∧
    (∀ z : ℍ, P.eval₂ (aeval (jInvariant z)).toRingHom
      (jInvariant (ofComplex ((z : ℂ) / n))) = 0) ∧
    (n.Prime → P.natDegree ≤ n + 1)

private theorem dilated_series {p : ℕ} (hp : p ≠ 0) (J : PowerSeries ℤ) (q v : ℂ)
    (hs : HasSum (fun n : ℕ => (J.coeff n : ℂ) * (q ^ p) ^ n) v) :
    HasSum (fun i : ℕ => ((PowerSeries.expand p hp J).coeff i : ℂ) * q ^ i) v := by
  have inj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp
  refine (inj.hasSum_iff ?_).mp ?_
  · intro n hn
    have hn' : ¬ p ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd p hp J hn', Int.cast_zero, zero_mul]
  · simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using hs

private theorem eval_two (P : ℤ[X][Y]) (x y : ℂ) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  have h : (aevalAeval x y : ℤ[X][Y] →ₐ[ℤ] ℂ).toRingHom =
      eval₂RingHom (aeval x).toRingHom y := by ext <;> simp
  exact DFunLike.congr_fun h P

theorem graphs_of_division (series : IntegralNumerator) {p : ℕ} (hp : p.Prime)
    (P : ℤ[X][Y]) (hd : P.natDegree ≤ p + 1)
    (h : ∀ z : ℍ, P.eval₂ (aeval (jInvariant z)).toRingHom
      (jInvariant (ofComplex ((z : ℂ) / p))) = 0) :
    PrimeGraphIdentities p P := by
  obtain ⟨J, hu, hs⟩ := series
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let w (z : ℍ) : ℍ := ⟨(p : ℂ) * z, by simpa [Complex.mul_im] using mul_pos hpr z.im_pos⟩
  have hq (z : ℍ) : qParam 1 (w z) = qParam 1 z ^ p := by
    unfold qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    change 2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) * z) / (↑(1 : ℝ) : ℂ) = _
    ring
  have hw (z : ℍ) : ofComplex ((w z : ℂ) / p) = z := by
    change ofComplex ((p : ℂ) * z / p) = z
    rw [mul_div_cancel_left₀ _ hn, ofComplex_apply]
  have hS (z : ℍ) : ofComplex ((↑(ModularGroup.S • z) : ℂ) / p) = ModularGroup.S • w z := by
    have he : (↑(ModularGroup.S • z) : ℂ) / p = (↑(ModularGroup.S • w z) : ℂ) := by
      rw [modular_S_smul, modular_S_smul]
      change (-(z : ℂ))⁻¹ / p = (-((p : ℂ) * z))⁻¹
      rw [← mul_neg, mul_inv, div_eq_mul_inv, mul_comm]
    rw [he, ofComplex_apply]
  refine graph_identities_of_numerator hp J hu jInvariant (fun z => jInvariant (w z)) hs ?_ P hd ?_ ?_
  · intro z
    apply dilated_series hp.ne_zero
    simpa only [hq] using hs (w z)
  · intro z
    have h' := h (ModularGroup.S • z)
    rw [hS, jInvariant_smul, jInvariant_smul] at h'
    rw [eval_two]
    exact h'
  · intro z
    have h' := h (w z)
    rw [hw] at h'
    rw [eval_two]
    exact h'

theorem automatic_graphs (series : IntegralNumerator) (eqns : BoundedEquations) :
    GraphEquations := by
  intro n hn
  obtain ⟨P, hm, hu, h, hd⟩ := eqns n hn
  exact ⟨P, hm, hu, h, fun hp => graphs_of_division series hp P (hd hp) h⟩

theorem uniformity_of_division (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (series : IntegralNumerator) (eqns : BoundedEquations)
    (bound : ∀ d : ℕ, IntegralCMOrder d → d.Prime → d % 8 = 3 → d ≤ 324) :
    SerreUniformityStatement :=
  uniformity_of_graph_equations B geom (automatic_graphs series eqns) bound

#print axioms uniformity_of_division
end SerreUniformity
