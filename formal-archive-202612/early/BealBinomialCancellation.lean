import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Valuation comparison in Step 9 of Frank Vega, *A Note on the
Beal Conjecture*, v21. The example concerns the binomial argument. -/

namespace BealBinomialCancellation

/-- If the actual valuation of the sum is `m`, raising the sum to `p^m`
multiplies its valuation by `p^m`, regardless of its decomposition. -/
theorem valuation_of_power {p u v m : ℕ} (h : (u + v).factorization p = m) :
    ((u + v) ^ (p ^ m)).factorization p = p ^ m * m := by
  simp [Nat.factorization_pow, h]

/-- Binomial terms with indices `k` and `27-k`, including the endpoints
as `k=0`. Binomial symmetry gives the same coefficient for both. -/
def pair (k : ℕ) : ℕ :=
  (27).choose k * (64 ^ k * 125 ^ (27-k) + 64 ^ (27-k) * 125 ^ k)

theorem inputs :
    (4 : ℕ).Coprime 5 ∧ 4 ^ 3 + 5 ^ 3 = 27 * 7 ∧
      (4 ^ 3 + 5 ^ 3 : ℕ).factorization 3 = 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show (4 ^ 3 + 5 ^ 3 : ℕ) = 3 ^ 3 * 7 by decide,
    Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 3),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 7)]

/-- Modulo `3^7`, all fourteen contributions have valuation exactly six. -/
theorem leading_residues :
    (List.range 14).map (fun k => pair k % 2187) =
      729 :: List.replicate 13 1458 := by decide

theorem total :
    ((List.range 14).map pair).sum = (4 ^ 3 + 5 ^ 3) ^ 27 ∧
      ((4 ^ 3 + 5 ^ 3 : ℕ) ^ 27).factorization 3 = 81 := by
  constructor
  · decide
  · exact valuation_of_power (u := 4 ^ 3) (v := 5 ^ 3) (p := 3) (m := 3) inputs.2.2

end BealBinomialCancellation
