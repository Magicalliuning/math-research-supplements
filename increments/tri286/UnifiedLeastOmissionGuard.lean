import UnifiedLeastOmission

theorem check_two_nonpositive :
    ∀ c e : ℤ, c < e → e ≤ 0 →
      (∃ n : ℕ, |c| ≤ n ∧ OMA.S_oeis_a286297.V n c = 2) ∨
      (∃ n : ℕ, |e| ≤ n ∧ OMA.S_oeis_a286297.V n e = 2) :=
  OMA.R_oeis_a286297_R1_H2_R2.two_nonpositive

#print axioms OMA.R_oeis_a286297_R1_H2_R2.two_nonpositive
#print axioms OMA.R_oeis_a286297_R1_H2_R2.two_negative_limit
#print axioms OMA.R_oeis_a286297_R1_H2_R2.two_omissions_parity_balance
#print axioms OMA.R_oeis_a286297_R1_H2_R2.two_omissions_residue_exclusion
#print axioms OMA.R_oeis_a286297_R1_H2_R2.two_omissions_gap_le6_s_eq_one
#print axioms OMA.R_oeis_a286297_R1_H2_R2.no_integer_limit
#print axioms OMA.R_oeis_a286297_R1_H2_R2.main
