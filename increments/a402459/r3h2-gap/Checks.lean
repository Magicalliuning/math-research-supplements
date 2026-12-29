import Structure

/-! Concrete sanity checks for `R3H2Gap` theorems (no `native_decide`). -/

namespace R3H2Gap

-- Example `n = 15, u = 3787`: `a = 2*u - 1 = 7573 = (101101111)_3`, `u^2 = 14341369 = (222222121122211)_3`.
example : wt 9 (2 * 3787 - 1) = 7 := by decide
example : wt2 8 3787 = 3 := by decide
example : wt2 15 (3787 ^ 2) = 10 := by decide
example : wt 16 (4 * 3787 ^ 2) = 13 := by decide

-- Example `n = 15, u = 3785`: `a = 2*u - 1 = 7569 = (101101100)_3`, `wt = 5`, `wt2(u) = 3`.
example : wt 9 (2 * 3785 - 1) = 5 := by decide
example : wt2 8 3785 = 3 := by decide

-- Example `n = 7, u = 43`: `a = (10011)_3`, `wt = 3`, `wt2(u) = 1`, `u^2 = (2112111)_3`.
example : wt 5 (2 * 43 - 1) = 3 := by decide
example : wt2 4 43 = 1 := by decide
example : wt2 7 (43 ^ 2) = 2 := by decide
example : wt 8 (4 * 43 ^ 2) = 5 := by decide

-- Verify `wt_a_automaton_bounds` gives exact match on `u = 3787` and `u = 3785`.
example : wt 8 (2 * 3787 - 1) ≤ 2 * wt2 8 3787 + 1 ∧
    2 * wt2 8 3787 ≤ wt 8 (2 * 3787 - 1) + 2 := by decide

-- Verify `wt2_le_wt_four_exact` tightness on `3^4 - 2 = 79 = (2221)_3`: `wt2 = 3`, `4 * 79 = 316 = (102201)_3`, `wt 4 = wt 5 = 3`.
example : wt2 4 79 = 3 ∧ wt 4 (4 * 79) = 3 ∧ wt 5 (4 * 79) = 3 := by decide

-- Verify `wt2_eq_wt_shift` on `n = 7, u = 43`.
example : wt2 7 (43 ^ 2) = wt 7 (43 ^ 2 - (3 ^ 7 - 1) / 2) := by decide

-- Compile-time signature check for the main exported theorems.
#check @zero_gap_parity_lock
#check @one_run_parity_lock
#check @binary_zero_run_forbid
#check @binary_one_run_forbid
#check @wt_a_log_lower_bound
#check @wt_a_automaton_bounds
#check @wt2_u_log_lower_bound
#check @wt2_le_wt_four_exact
#check @wt2_le_wt_four
#check @wt2_u2_le_quadratic_wt2_u
#check @wt2_eq_wt_shift
#check @witness_prefix_and_mod

end R3H2Gap
