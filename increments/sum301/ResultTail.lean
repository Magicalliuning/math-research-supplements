import Actual
import NoTail

/-!
# An unconditional restriction on both presentations of A301743

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original question of Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
-/

namespace Sum301
open OMA.S_oeis_a301743

theorem actual_no_tail {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a (i+2) ≠ a i + a (i+1) :=
  no_fibonacci (actual_guards ha) (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1.1 N

theorem queue_no_tail {a : ℕ → ℕ} (h : Queue a) (N : ℕ) :
    ∃ i ≥ N, a (i+2) ≠ a i + a (i+1) := by
  apply no_fibonacci (queue_guards h) _ N
  intro i
  by_cases hi : i ≤ 11
  · rw [h.1 i hi]
    interval_cases i <;> decide
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨_,_,_,hp,_⟩ := h.2 j (by omega)
    exact hp.1

theorem not_alignment {a : ℕ → ℕ} {N : ℕ}
    (h : ∃ i ≥ N, a (i+2) ≠ a i + a (i+1)) :
    ∃ n ≥ N, digitStr (fun j => a j+a (j+1)) n ≠ digitStr a (n+2) := by
  by_contra! eq
  obtain ⟨i,hi,ne⟩ := h
  have e := eq (i+1) (by omega)
  have step (b : ℕ → ℕ) (j : ℕ) :
      digitStr b (j+1) = digitStr b j ++ (Nat.digits 10 (b j)).reverse := by
    simp [digitStr,List.range_succ]
  rw [step _ i,show i+1+2=i+2+1 by omega,step a (i+2),eq i hi] at e
  exact ne (Nat.digits_inj_iff.mp (List.reverse_injective (List.append_cancel_left e).symm))

theorem infinitely_many_proper_cuts {a : ℕ → ℕ} (ha : Queue a) (N : ℕ) :
    ∃ n ≥ N, ∃ d w, d ≠ 0 ∧
      digitStr (fun j => a j+a (j+1)) n = digitStr a (n+2) ++ d :: w := by
  obtain ⟨n,hn,hne⟩ := not_alignment (queue_no_tail ha (max N 11))
  obtain ⟨r,hs,_,⟨_,_,u,hu,hne0⟩,_⟩ := ha.2 n (by omega)
  change (Nat.digits 10 r).reverse = (Nat.digits 10 (a (n+1))).reverse ++ u at hu
  have step : digitStr a (n+2) =
      digitStr a (n+1) ++ (Nat.digits 10 (a (n+1))).reverse := by
    simp only [digitStr,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  have hq : digitStr (fun j => a j+a (j+1)) n = digitStr a (n+2) ++ u := by
    rw [step,List.append_assoc,←hu]
    exact hs
  cases u with
  | nil => simp [hq] at hne
  | cons d w => exact ⟨n,by omega,d,w,fun h => hne0 w (by rw [h]),hq⟩

end Sum301
