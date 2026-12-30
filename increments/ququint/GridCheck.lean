import PeriodExample

open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintIntegrate
theorem real_obstruction :
    ∃ S : F2 → F2 → F2 → F2 → Real.Angle, Coherent S ∧
      ¬ ∃ z, S = third z := by
  let x := 2*Real.pi/5
  let a : Real.Angle := x
  have ha : a ≠ 0 := by
    have e : a.toReal = x :=
      Real.Angle.toReal_coe_eq_self_iff.mpr (by unfold x; constructor <;> linarith [Real.pi_pos])
    intro h
    rw [h,Real.Angle.toReal_zero] at e
    unfold x at e
    linarith [Real.pi_pos]
  have hz : (5:ℕ) • a = 0 := by
    unfold a x
    rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
    push_cast
    rw [show 5 * (2*Real.pi/5) = 2*Real.pi by ring,Real.Angle.coe_two_pi]
  exact ⟨Example.embedded a,Example.five_torsion a ha hz⟩
end QuquintIntegrate

#print axioms QuquintIntegrate.integrate
#print axioms QuquintIntegrate.liftPair
#print axioms QuquintIntegrate.necessary
#print axioms QuquintIntegrate.sufficient
#print axioms QuquintIntegrate.criterion
#print axioms QuquintIntegrate.angles
#print axioms QuquintIntegrate.Example.coherent
#print axioms QuquintIntegrate.Example.five_torsion
#print axioms QuquintIntegrate.real_obstruction
