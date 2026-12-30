import Mathlib.Tactic

namespace Erdos564FirstChange

/-- The first discrepant coordinate determines the slice. -/
theorem first_unique {f : ℕ → Prop} {i j : ℕ}
    (hi : f i) (hj : f j) (before_i : ∀ k < i, ¬ f k)
    (before_j : ∀ k < j, ¬ f k) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (before_j _ h hi)
  · exact h
  · exact False.elim (before_i _ h hj)

/-- For a stable witness, a discrepancy makes the two output words equal. -/
theorem common_word {I : Type*} (w u v : I → Bool) (j t cut : ℕ)
    (jt : j < t) (old : j ≤ cut → u = w)
    (early : ∀ i, cut < j → cut < t → u i = v i)
    (changed : u ≠ w) : u = v := by
  have e : cut < j := lt_of_not_ge (fun h => changed (old h))
  exact funext (fun i => early i e (e.trans jt))

/-- No assumptions of independence between the separate scores. -/
theorem attain {X : Type*} (S : Finset X) (good : X → Prop)
    [DecidablePred good] (score : X → ℕ) (m : ℕ)
    (cap : ∀ x ∈ S, score x ≤ m)
    (avg : S.card * m ≤ 2 * ∑ x ∈ S, score x)
    (err : (S.filter (fun x => ¬ good x)).card * (2*m+1) < S.card) :
    ∃ x ∈ S, good x ∧ m ≤ 2 * score x := by
  by_contra! bad
  have local_bound : ∀ x ∈ S,
      2 * score x + 1 ≤ m + if ¬ good x then 2*m+1 else 0 := by
    intro x hx
    split_ifs with h
    · have := bad x hx h
      omega
    · have := cap x hx
      omega
  have h := Finset.sum_le_sum local_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_filter] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  omega

theorem steps (q : ℕ) (hq : 2 ≤ q) :
    3*2^(q-1) - 2*q - 1 + (2^(q-1)-1) + (2^q-1) =
      3*2^q - 2*(q+1) - 1 := by
  have h : 2*q+1 ≤ 3*2^(q-1) := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      have e : 2^q = 2^(q-1)*2 := by
        calc
          _ = 2^(q-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
          _ = _ := by rw [pow_succ]
      rw [Nat.add_sub_cancel_right, e]
      omega
  have e : 2^q = 2^(q-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  rw [e]
  omega

#print axioms first_unique
#print axioms common_word
#print axioms attain
#print axioms steps
end Erdos564FirstChange
