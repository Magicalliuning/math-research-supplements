import OMAReductions.R_oeis_a301743_R1

-- The H2 statement only, from @bjquinn, Apache-2.0.
-- https://github.com/lefttosolve2/open-math-agents/pull/385781
namespace OMA.R_oeis_a301743_R1_H2_R2
open OMA.S_oeis_a301743

/-- Shift one decimal block. Starting at the second nonzero digit of
any term, the remaining suffix is exposed at a later-than-seed term
boundary. It only has to be a prefix, with no restriction on its end. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ i d z e u, D (a i) = d :: (z ++ e :: u) →
      (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ j ≥ 12, e :: u <+: D (a j)

end OMA.R_oeis_a301743_R1_H2_R2
