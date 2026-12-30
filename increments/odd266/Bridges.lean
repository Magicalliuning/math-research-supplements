import Switch

/-!
# Cross-ray formulation of A266191 R2.H3
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/

namespace Odd266
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def Late (u : ℕ) : Prop := ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
  IsFibbinary (u * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)

lemma late_of_cross {u : ℕ} (h : Cross u) : Late u := by
  intro B
  obtain ⟨m,hm,_,hf⟩ := h B
  exact ⟨m,hm,hf⟩

lemma returns_of_late {u : ℕ} (hu : Odd u) (h : Late u) : Returns u := by
  apply returns_of_full_ray hu.pos
  intro e
  obtain ⟨m,hm⟩ := all_powers_of_cofinally_fibbinary hu.pos h e
  obtain ⟨i,hi,_,he⟩ := mem_terms_iff_exists_a.mp hm
  exact ⟨i,hi,he⟩

/-- An equivalent strengthening of R2.H3. Two seed rays suffice as
witnesses for the extra hypothesis in entries_of_two. -/
theorem H3_iff_cross :
    OMA.R_oeis_a266191_R2.H3 ↔ ∀ u n : ℕ, Odd u → u ∈ terms n → Cross u := by
  constructor
  · intro h u n hu hn
    have hr := returns_of_late hu (h u n hu hn)
    apply cross_of_entries
    by_cases he : u = 1
    · have ho : Odd 3 := by decide
      exact entries_of_two hu ho (by omega) hr
        (returns_of_late ho (h 3 0 ho (by simp [terms])))
    · have ho : Odd 1 := by decide
      exact entries_of_two hu ho he hr
        (returns_of_late ho (h 1 0 ho (by simp [terms])))
  · intro h u n hu hn
    exact late_of_cross (h u n hu hn)

/-- A test usable before the first visit. A single late compatible
ray distinct from u makes the three tests equivalent for u. -/
theorem relative_iff {u v : ℕ} (hu : Odd u) (hv : Odd v) (hne : u ≠ v)
    (h : Late v) : Late u ↔ Cross u := by
  exact ⟨fun hf => cross_of_entries (entries_of_two hu hv hne
    (returns_of_late hu hf) (returns_of_late hv h)), late_of_cross⟩

end Odd266
