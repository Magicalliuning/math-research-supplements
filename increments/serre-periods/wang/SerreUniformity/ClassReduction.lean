import BakerHeegnerStark.Statement
import FormClassGroup.ClassGroup.ClassNumber
import SerreUniformity.BoundedInput

open QuadraticNumberFields BakerHeegnerStark
open BinaryQuadraticForm
namespace SerreUniformity

/-- Only the negative prime fundamental discriminant case of the
class-number-one theorem is needed. -/
theorem forms_of_classification (classification : ClassNumberOneClassification) : TwoReducedForms := by
  intro d hp h8 hlarge
  have : Fact (Squarefree (-(d : ℤ))) := ⟨(Nat.prime_iff_prime_int.mp hp).neg.squarefree⟩
  have : Fact (-(d : ℤ) ≠ 1) := ⟨by omega⟩
  have hd : -(d : ℤ) < 0 := by omega
  have hn : -(d : ℤ) ∉ heegnerSet := by
    simp only [heegnerSet, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc := (classification (-(d : ℤ)) hd).not.mpr hn
  have hpos := NumberField.classNumber_pos (Qsqrtd ((-(d : ℤ) : ℤ) : ℚ))
  have hcard := classNumber_qsqrtd_eq_reducedForms_card (-(d : ℤ)) hd
  rw [fieldDiscriminant_of_mod_four_eq_one (by omega)] at hcard
  have hgt : 1 < (enumPrimitiveReducedForms (-(d : ℤ))).card := by omega
  obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hgt
  let coords (Q : BinaryQuadraticForm) := (Q.a, Q.b, Q.c)
  have h (Q : BinaryQuadraticForm) (hQ : Q ∈ enumPrimitiveReducedForms (-(d : ℤ))) :
      IsReducedTriple d (coords Q) := by
    obtain ⟨hdisc, hdef, hred, _⟩ := of_mem_enumPrimitiveReducedForms hQ
    exact ⟨hdef.1, hred.1, hred.2.1, hred.2.2.1, hdisc⟩
  refine ⟨_, _, h x hx, h y hy, fun e => hne ?_⟩
  cases x
  cases y
  simpa [coords] using e

theorem rational_cm_of_classification (classification : ClassNumberOneClassification) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E.HasComplexMultiplication → E.j ∈ cmJInvariants :=
  rational_cm_of_two_forms (forms_of_classification classification)

open scoped AddSubgroup Classical in
theorem of_classification_and_geometric (B : ℕ)
    (geom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ {p : ℕ}, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P)
    (classification : ClassNumberOneClassification) :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  uniformity_of_geometric_and_forms B geom (forms_of_classification classification)

#print axioms forms_of_classification
#print axioms rational_cm_of_classification
#print axioms of_classification_and_geometric
end SerreUniformity
