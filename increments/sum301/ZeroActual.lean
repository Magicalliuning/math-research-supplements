import Twice
import Seed

namespace Sum301.ZeroOrder
open OMA.S_oeis_a301743 Crossings

theorem greedy_collisions {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, ∃ j > i, ∃ t, Exact (a i) t ∧ Exact (a j) t := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  apply collisions hv (Inventory.guards ha hv) (L:=11) _ N
  intro i hi
  have base : (digitStr a (11+1)).length < (digitStr (sums a) 11).length := by
    rw [(Sum301.Trace.seed_correct ha).2.2.2.1,List.length_append]
    exact Nat.lt_add_of_pos_right (by decide)
  have hm := Inventory.lead_monotone a hi
  omega

end Sum301.ZeroOrder
