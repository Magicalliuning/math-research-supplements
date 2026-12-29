import Intervals
import Actual

namespace Sum301
open OMA.S_oeis_a301743

theorem actual_complete_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) (k : ℕ) :
    FullGrowth (Set.range a) ↔ FullGrowth (Complete a k) :=
  complete_iff (actual_guards ha) k

theorem queue_complete_iff (k : ℕ) :
    OMA.R_oeis_a301743_R1_H2_R2.H1 ↔ ∀ a, Queue a → FullGrowth (Complete a k) := by
  rw [queue_growth_iff]
  exact forall_congr' fun a => forall_congr' fun ha =>
    (prefix_growth_iff (queue_guards ha)).trans (complete_iff (queue_guards ha) k)

theorem intervals_of_growth (growth : OMA.R_oeis_a301743_R1_H2_R2.H1)
    {a : ℕ → ℕ} (ha : Queue a) (k N : ℕ) :
    ∃ p ≥ N, 0 < p ∧ ∀ t ≤ k, ∀ d < 10^t, ∃ i, a i = 10^t*p+d :=
  arbitrarily_far ((queue_complete_iff k).mp growth a ha) N

end Sum301
