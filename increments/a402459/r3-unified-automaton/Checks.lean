import Automaton

namespace R3Automaton.Checks

-- Sanity checks on concrete values
example : wt 3 12 = 2 := by decide
example : wt2 3 5 = 1 := by decide
example : wt 3 9 = 2 * wt2 3 4 + PrefixSquare.ds 3 1 := by decide -- tight R3.H1: 1 = 0 + 1
example : PrefixSquare.ds 2 (2 * 4) = 4 := by decide
example : 2 * wt2 2 4 + 2 * PrefixSquare.ds 2 1 = 2 := by decide -- counterexample to ds_two_u_add

-- Check theorem statements apply cleanly on R3.H2 (c = 0) and R3.H3 (c > 0)
example {n u a b : ℕ} (ha_eq : a + 1 = 2 * u) (hb_eq : u ^ 2 + b + 1 = 3 ^ n)
    (ha : ∀ i < n, a / 3 ^ i % 3 ≤ 1) (hb : ∀ i < n, b / 3 ^ i % 3 ≤ 1) :
    let W := wt2 n u + PrefixSquare.ds n 1
    4 * (n / 2) ≤ (2 * W + 2) * ((2 * W) ^ 2 + 2 * (2 * W) + 5) := by
  exact r3_even_cubic_uniform (c := 0) ha_eq (by simpa using hb_eq) ha hb

example {n u a b c : ℕ} (ha_eq : a + c + 1 = 2 * u) (hb_eq : u ^ 2 + b + 1 = 3 ^ n * (c + 1))
    (ha : ∀ i < n, a / 3 ^ i % 3 ≤ 1) (hb : ∀ i < n, b / 3 ^ i % 3 ≤ 1) :
    wt n a ≤ 2 * wt2 n u + PrefixSquare.ds n (c + 1) ∧
    2 * wt2 n u ≤ wt n a + PrefixSquare.ds n (c + 1) + 1 :=
  wt_wt2_equiv (by omega : 2 * u = a + (c + 1)) ha

-- Check R3.H1 exact specialization
example {k u a c : ℕ} (heq : 2 * u + c = a) (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + 2 * wt k c :=
  wt_automaton_add_wt heq ha

end R3Automaton.Checks
