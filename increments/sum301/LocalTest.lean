import Dichotomy
import ResidueClasses

/-!
# Local congruence criteria for the A301743 permutation question
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Question: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
-/

namespace Sum301
open OMA.S_oeis_a301743

/-- A positive permanent omission leaves the same residue classes
of local density for P and its failed shifts, at every precision. -/
theorem omission_density {a : ℕ → ℕ} (ha : IsLexEarliest a) {P : ℕ → Prop}
    (between : Between a P) {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k c : ℕ) : DenseAt 10 P k c ↔ DenseAt 10 (Loss P) k c :=
  same_density (by decide : 1 < 10) (forbidden ha between hm miss) k c

/-- Only one residue class needs to distinguish the two density tests.
No natural or asymptotic proportion occurs in this statement. -/
theorem local_test {a : ℕ → ℕ} (ha : IsLexEarliest a) {P : ℕ → Prop}
    (between : Between a P) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      ∃ k c : ℕ, c < 10^k ∧ DenseAt 10 P k c ∧ ¬ DenseAt 10 (Loss P) k c := by
  constructor
  · intro h
    have all (x : ℕ) : P x := by
      rcases Nat.eq_zero_or_pos x with hx|hx
      · exact hx.symm ▸ between.1
      obtain ⟨i,hi⟩ := h.2.2 _ hx
      rw [←hi]
      exact between.2.1 _
    refine ⟨1,1,by decide,?_,?_⟩
    · intro n _ r hr _
      exact ⟨r,all r,Nat.mod_eq_of_lt hr⟩
    · intro bad
      obtain ⟨_,⟨_,d,_,miss⟩,_⟩ := bad 1 le_rfl 1 (by decide) (by decide)
      exact miss (all _)
  · rintro ⟨k,c,_,hd,hf⟩
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    by_contra miss
    exact hf ((omission_density ha between hm miss k c).mp hd)

/-- Equivalent form, with one class that has no failed shifts whatsoever.
The class may be narrowed when passing from local_test. -/
theorem clean_class {a : ℕ → ℕ} (ha : IsLexEarliest a) {P : ℕ → Prop}
    (between : Between a P) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      ∃ k c : ℕ, c < 10^k ∧ DenseAt 10 P k c ∧
        ∀ x, P x → x % 10^k = c → ∀ d : ℕ, x < 10^(d+1) → P (x % 10^d) := by
  rw [local_test ha between]
  constructor
  · rintro ⟨k,c,_,hd,hf⟩
    unfold DenseAt at hf
    push Not at hf
    obtain ⟨n,hn,r,hr,he,hno⟩ := hf
    refine ⟨n,r,hr,refine_class hd hn he,?_⟩
    intro x hx hm d hl
    by_contra h
    exact hno x ⟨hx,d,hl,h⟩ hm
  · rintro ⟨k,c,hc,hd,ok⟩
    refine ⟨k,c,hc,hd,?_⟩
    intro bad
    obtain ⟨x,⟨hx,d,hl,h⟩,he⟩ := bad k le_rfl c hc (Nat.mod_eq_of_lt hc)
    exact h (ok x hx he d hl)

end Sum301
