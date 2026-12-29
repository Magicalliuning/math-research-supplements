import SplitRoot

noncomputable section
namespace Clone2.Geometric

/-- Any scalar weights on the first 2n+1 moments. -/
theorem polynomial_same (n : ℕ) (a : Fin (2*n+1) → ℝ) :
    ∑ k : Fin (2*n+1), a k * law n true (pair (signedMoment k.val)) 1 =
    ∑ k : Fin (2*n+1), a k * law n false (pair (signedMoment k.val)) 1 := by
  exact Finset.sum_congr rfl fun k _ => by rw [matched n k.val (by omega)]

theorem four :
    (∀ k ≤ 4, law 2 true (pair (signedMoment k)) 1 = law 2 false (pair (signedMoment k)) 1) ∧
    law 2 false (pair signedWin) 1 - law 2 true (pair signedWin) 1 =
      1701/(512*17*257) ∧
    (∀ s : ℝ, 2 < s → law 2 false (pair (signedSchur s)) 1 <
        law 2 true (pair (signedSchur s)) 1) ∧
    (∃ s ∈ Set.Ioo (3:ℝ) 5, criterionValue 2 false s = 0 ∧ 0 < criterionValue 2 true s) := by
  refine ⟨fun k hk => matched 2 k hk,?_,?_,cutoff 2⟩
  · rw [foldPayoff]
    norm_num [payoff,law,q]
  · intro s hs
    rw [foldSchur hs]
    exact (separation 2 1 one_pos).2.2.2 s hs

end Clone2.Geometric
