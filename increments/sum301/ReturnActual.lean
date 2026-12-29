import Actual
import Returns

namespace Sum301
open OMA.S_oeis_a301743

/-- Unconditional repeated guarded returns in the actual stream. -/
theorem greedy_fixed_digit {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ∃ d < 10, d ≠ 0 ∧ ∀ N, ∃ i ≥ N, ∃ j t, N < a i ∧ Child a i j d t :=
  fixed_digit (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 (actual_guards ha)

end Sum301
