import Structure
import PrefixBound

/-!
# Cubic lower bound on `wt2 n u` in `R3.H2`

Links `wt_a_automaton_bounds` (`wt n (2*u - 1) ≤ 2 * wt2 n u + 1`) to
`PrefixSquare.cubic` (copied verbatim from `../cubic-prefix`), yielding
`wt2 n u = Ω(n^(1/3))` in pure Mathlib (Lean 4.33.1, zero ABC).
-/

namespace R3H2Gap

/-- For any `a` with all ternary digits in `{0, 1}`, its digit sum equals its weight. -/
theorem ds_eq_wt_binary {k a : ℕ} (ha : ∀ i, a / 3 ^ i % 3 ≤ 1) :
    PrefixSquare.ds k a = wt k a := by
  induction k generalizing a with
  | zero => simp [PrefixSquare.ds, wt]
  | succ k ih =>
    have h0 : a % 3 ≤ 1 := by simpa using ha 0
    have h' : ∀ i, (a / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1)
    rw [PrefixSquare.ds, wt, ih h']
    split_ifs <;> omega

/-- Adding `1` increases the base-3 digit sum by at most `1`. -/
theorem ds_add_one_le (k a : ℕ) : PrefixSquare.ds k (a + 1) ≤ PrefixSquare.ds k a + 1 := by
  induction k generalizing a with
  | zero => simp [PrefixSquare.ds]
  | succ k ih =>
    rw [PrefixSquare.ds, PrefixSquare.ds]
    by_cases h : a % 3 = 2
    · rw [show (a + 1) / 3 = a / 3 + 1 by omega, show (a + 1) % 3 = 0 by omega]
      have := ih (a / 3); omega
    · rw [show (a + 1) / 3 = a / 3 by omega, show (a + 1) % 3 = a % 3 + 1 by omega]
      omega

/-- Cubic lower bound on the count of ternary digit `2`s in `u` for any `R3.H2` pair `(n, u)`:
`4 * k ≤ (2 * wt2 n u + 4) * ((2 * wt2 n u + 2)^2 + 2 * (2 * wt2 n u + 2) + 5)` for `2 * k ≤ n`.
In particular `wt2 n u = Ω(n^(1/3))` (pure Mathlib, zero ABC). -/
theorem wt2_u_cubic_lower_bound {n u k : ℕ}
    (hn : 1 ≤ n) (hk : 2 * k ≤ n) (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    4 * k ≤ (2 * wt2 n u + 4) * ((2 * wt2 n u + 2) ^ 2 + 2 * (2 * wt2 n u + 2) + 5) := by
  have hm : PrefixSquare.Dense (2 * k) (u ^ 2) := by
    have hall := (comp_digits_iff husq).mp (fun i _ => hw i)
    intro i hi; exact hall i (by omega)
  have hcub := PrefixSquare.cubic hm
  have hds_step : ∀ m ≤ n, PrefixSquare.ds m (2 * u) ≤ 2 * wt2 n u + 2 := by
    intro m hmn
    calc PrefixSquare.ds m (2 * u)
        = PrefixSquare.ds m ((2 * u - 1) + 1) := by rw [show (2 * u - 1) + 1 = 2 * u by omega]
      _ ≤ PrefixSquare.ds m (2 * u - 1) + 1 := ds_add_one_le m (2 * u - 1)
      _ = wt m (2 * u - 1) + 1 := by rw [ds_eq_wt_binary ha]
      _ ≤ wt n (2 * u - 1) + 1 := Nat.add_le_add_right (wt_mono hmn _) 1
      _ ≤ 2 * wt2 n u + 2 := by have := (wt_a_automaton_bounds hu hn ha).1; omega
  have h1 := hds_step k (by omega)
  have h2 := hds_step (2 * k) hk
  refine hcub.trans (Nat.mul_le_mul (by omega) ?_)
  have hsq : PrefixSquare.ds (2 * k) (2 * u) ^ 2 ≤ (2 * wt2 n u + 2) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  omega

/-- Direct corollary on any `R3.H2` witness (taking `k = n / 2`). -/
theorem witness_wt2_cubic {n u x : ℕ} (h : Witness n u x) :
    4 * (n / 2) ≤ (2 * wt2 n u + 4) * ((2 * wt2 n u + 2) ^ 2 + 2 * (2 * wt2 n u + 2) + 5) := by
  obtain ⟨hn, hu, _, _, husq, _, ha, hw, _⟩ := h
  exact wt2_u_cubic_lower_bound (by omega) (by omega) hu husq ha hw

/-- Direct corollary combining `wt2_u2_le_quadratic_wt2_u` and `wt2_eq_wt_shift` on any `R3.H2` witness. -/
theorem witness_summary {n u x : ℕ} (h : Witness n u x) :
    n + 2 ≤ 2 ^ (wt n (2 * u - 1) + 2) ∧
    wt n (2 * u - 1) ≤ 2 * wt2 n u + 1 ∧
    2 * wt2 n u ≤ wt n (2 * u - 1) + 2 ∧
    wt n (u ^ 2 - (3 ^ n - 1) / 2) ≤ 2 * wt2 n u ^ 2 + 5 * wt2 n u + 3 := by
  obtain ⟨hn, hu, _, _, husq, _, ha, hw, _⟩ := h
  have hlog := wt_a_log_lower_bound hu husq ha hw
  have haut := wt_a_automaton_bounds hu (by omega : 1 ≤ n) ha
  have hq := wt2_u2_le_quadratic_wt2_u (by omega : 1 ≤ n) hu husq ha hw
  have hsh := wt2_eq_wt_shift husq ((comp_digits_iff husq).mp (fun i _ => hw i))
  exact ⟨hlog, haut.1, haut.2, by omega⟩

end R3H2Gap
