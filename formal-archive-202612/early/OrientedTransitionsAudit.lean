import YangMillsOrientedTransitions
open YangMillsOrientedTransitions YangMillsPeriodicHeat MeasureTheory

example {I : Type*} [Countable I] (E : I → ℝ) (B : I → I → ℂ) (L Z : ℝ)
    (hz : 0 ≤ Z) (h : Summable (major E B L Z)) {s : ℝ} (hs : 0 ≤ s) (hL : s ≤ L) :
    spectralTrace E B L Z s + spectralTrace E (adj B) L Z s =
      reading (spectrum E B L Z h + spectrum E (adj B) L Z (summable_adj E B L Z h))
        (2 * ∑' p, level E B L Z p) L s := combined_trace E B L Z hz h hs hL

#print axioms YangMillsOrientedTransitions.backward_eq_adjoint
#print axioms YangMillsOrientedTransitions.no_nonpositive_forward
#print axioms YangMillsOrientedTransitions.heat_spectrum
#print axioms YangMillsOrientedTransitions.oriented_trace
#print axioms YangMillsOrientedTransitions.adjoint_reflection
#print axioms YangMillsOrientedTransitions.combined_trace
#print axioms YangMillsOrientedTransitions.summable_major_of_rows_and_columns
#print axioms YangMillsOrientedTransitions.summable_major_of_bounded_operator
#print axioms YangMillsOrientedTransitions.gibbs_operator_trace
#print axioms YangMillsOrientedTransitions.gibbs_operator_trace_complex
#print axioms YangMillsOrientedTransitions.coefficient_adjoint
#print axioms YangMillsOrientedTransitions.combined_atom_pos
#print axioms YangMillsOrientedTransitions.matrix_trace
