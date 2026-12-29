import Bridge
import Parts

/-!
# A301743 under three finite sample estimates
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

The three premises concern small significant parts, exceptional long
runs of trailing zeroes, and comparison between right and left
extension deficits. All three estimates remain open.
-/

namespace Sum301
open OMA.S_oeis_a301743

theorem three_estimates
    (small : OMA.R_oeis_a301743_R1_H2_R2_H1_R1.H1)
    (rare : OMA.R_oeis_a301743_R1_H2_R2_H1_R1.H2)
    (compare : OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2) :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m :=
  combined (OMA.R_oeis_a301743_R1_H2_R2_H1_R1.main small rare) compare

end Sum301

#print axioms Sum301.three_estimates
