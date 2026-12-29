import Growth
import Shift

/-!
# Connecting growth to the original A301743 statement

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Sources: PR 385781 by @bjquinn and the reduction by @qxy2003.
-/

namespace Sum301
open OMA.S_oeis_a301743

/-- The old power-scale growth conjecture already supplies the first
hypothesis of the finite branching reduction. -/
theorem old_growth_suffices (g : OMA.R_oeis_a301743_R1_H2_R2.H1) :
    OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H1 := by
  intro a seed law P A R L K
  exact growth_to_branching a (g a seed law) 12 L K

/-- Retain the old growth input and replace exact suffix exposure
by the comparison of finite deficits. -/
theorem insertion (g : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (c : OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2) :
    OMA.R_oeis_a301743_R1.H2 :=
  OMA.R_oeis_a301743_R1_H2_R2.main g
    (OMA.R_oeis_a301743_R1_H2_R2_H2_R1.main (old_growth_suffices g) c)

/-- The full question with its two outstanding inputs made explicit. -/
theorem combined (g : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (c : OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2) :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  intro a ha
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have aux (j : ℕ) : ∃ i, 0 < j → j < m → a i = j := by
      by_cases h : 0 < j ∧ j < m
      · obtain ⟨i,hi⟩ := ih j h.2 h.1
        exact ⟨i,fun _ _ => hi⟩
      · exact ⟨0,fun hj hjm => (h ⟨hj,hjm⟩).elim⟩
    choose f hf using aux
    let N := (Finset.range m).sup f + 1
    have covered (j : ℕ) (hj : 0 < j) (hjm : j < m) : ∃ i < N, a i = j :=
      ⟨f j,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hjm)),hf j hj hjm⟩
    by_contra missing
    obtain ⟨n,hn,b,hb,same,hnm⟩ := insertion g c a ha hv m N hm covered
      (fun i _ he => missing ⟨i,he⟩)
    have le : a n ≤ m := by
      rw [ha n]
      exact Nat.sInf_le ⟨b,hb,same,hnm⟩
    obtain ⟨i,hi,eq⟩ := covered (a n) (hv.1 n) (le.lt_of_ne (fun h => missing ⟨n,h⟩))
    exact (lt_of_lt_of_le hi hn).ne (hv.2.1 eq)

end Sum301
