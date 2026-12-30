import SerreUniformity.ClassInput

/-!
# Transferring a geometric non-CM theorem to the rational list

The model-specific premise is just the map from that model's notion of
CM to the period-lattice notion. The conclusion may depend on the curve
and its ellipticity instance. Quantifiers outside the transfer, such as
a bound uniform in the curve, remain outside.
-/
open scoped Classical AddSubgroup
namespace SerreUniformity

theorem transfer_nonCM
    (ModelCM Result : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Prop)
    (periods : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      ModelCM E → E.HasComplexMultiplication)
    (geometric : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ ModelCM E → Result E)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j ∉ cmJInvariants) :
    Result E :=
  geometric E (fun h =>
    hj (mem_cmJInvariants_of_hasComplexMultiplication E (periods E h)))

/-- The same bound works for the list formulation. -/
theorem transfer_torsion (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → B < p → HasFullTorsionAction E p := by
  apply transfer_nonCM (fun E _ => E.HasComplexMultiplication)
    (fun E _ => ∀ p : ℕ, p.Prime → B < p → HasFullTorsionAction E p)
    (fun _ _ h => h)
  intro E _ h p hp hB
  exact geom E h hp hB

example : (∃ B : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
    ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
      ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P) →
    SerreUniformityStatement := by
  rintro ⟨B, geom⟩
  exact ⟨B, transfer_torsion B geom⟩

#print axioms transfer_nonCM
#print axioms transfer_torsion
end SerreUniformity
