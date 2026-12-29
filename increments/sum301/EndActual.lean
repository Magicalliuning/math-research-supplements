import EndStability
import Returns
import Window

/-!
# Every eventual constant decimal residue is zero
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
A301743 of Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
-/

namespace Sum301.Ends
open OMA.S_oeis_a301743

theorem no_fixed_nonzero_residue {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (k r : ℕ) (hr : 0 < r) (hl : r < 10^k) (N : ℕ) :
    ∃ i ≥ N, a i % 10^k ≠ r := by
  obtain ⟨t,y,he,hy⟩ := peel r hr
  have hlt : t < k := by
    have big : 10^t ≤ r := by
      rw [he]; exact Nat.le_mul_of_pos_right _ (show 0 < y by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (big.trans_lt hl)
  obtain ⟨i,hi,hno⟩ := no_fixed_tail cut ha t (y%10) (by omega) (by omega) N
  refine ⟨i,hi,?_⟩
  intro eq
  apply hno
  rw [←Nat.mod_mod_of_dvd (a i) (Nat.pow_dvd_pow 10 hlt),eq,he,pow_succ,Nat.mul_mod_mul_left]

theorem greedy_residue {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (k r : ℕ) (hr : 0 < r) (hl : r < 10^k) (N : ℕ) :
    ∃ i ≥ N, a i % 10^k ≠ r :=
  let hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  no_fixed_nonzero_residue (s:=12)
    (fun _ hi _ _ _ hm hd e =>
      OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi hm hd e) hv k r hr hl N

theorem only_zero_limit {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (conv : ∀ k, ∃ r N, ∀ i ≥ N, a i % 10^k = r) :
    Crossings.Vanishes a := by
  intro k
  obtain ⟨r,N,hN⟩ := conv k
  have zero : r=0 := by
    by_contra h
    have hr : r < 10^k := by rw [←hN N le_rfl]; exact Nat.mod_lt _ (by positivity)
    obtain ⟨i,hi,he⟩ := greedy_residue ha k r (Nat.pos_of_ne_zero h) hr N
    exact he (hN i hi)
  exact ⟨N,fun i hi => Nat.dvd_of_mod_eq_zero ((hN i hi).trans zero)⟩

end Sum301.Ends
