import Bridge
import LocalInjection

namespace Tri286
open OMA.S_oeis_a286297

theorem conditional_permutation
    (test : ∀ k : ℕ, 0 < k →
      (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
      ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
      ∀ L : ℕ, ∀ B : ℤ, ∀ H : ℕ, ∃ n ≥ H,
        flux r 0 0 n + (L:ℤ)*|tilt r n| + B < (n:ℤ)) :
    OMA.S_oeis_a286297.main :=
  OMA.R_oeis_a286297_R1.main OMA.solution (surjective test)
end Tri286
