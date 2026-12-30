import Applications

/-! Compile-time sanity checks for `R3H1Freeze` (no `native_decide`). -/

namespace R3H1Freeze

-- Verify `s = 11, k = 99` is an instance of `kill_c_family_pos` at `m = 2`.
example : 3 ^ 2 + 2 = 11 ∧ 3 ^ (2 * 2) + 2 * 3 ^ 2 = 99 := by decide
-- Verify `s = -19, k = 399` is an instance of `freeze_family_neg` at `m = 2`.
example : 2 * 3 ^ 2 + 1 = 19 ∧ 4 * 3 ^ (2 * 2) + 8 * 3 ^ 2 + 3 = 399 := by decide
-- Check `11^2 = 121` and `19^2 = 361` have only base-3 digits in `{0, 1}`.
example : ∀ i < 5, 11 ^ 2 / 3 ^ i % 3 ≤ 1 := by decide
example : ∀ i < 6, 19 ^ 2 / 3 ^ i % 3 ≤ 1 := by decide

-- Signature checks for main exported theorems.
#check @freeze_general
#check @freeze_mod
#check @witness_extract_scaled
#check @c_mod3_ne_two
#check @kill_c_3_pow_v_succ
#check @kill_v1_c9
#check @kill_c_family_pos
#check @freeze_family_neg
#check @high_val_carry_lock
#check @v3c_eq_v_plus_one_mod

end R3H1Freeze
