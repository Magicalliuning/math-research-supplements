import OMAReductions.R_oeis_a383941_R3
import Mathlib

-- Step oeis-a383941.R3.H1
-- Credit: @Magicalliuning (with Antigravity / Gemini)
-- Source: https://oeis.org/A383941
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a383941.R3.lean
-- Reduction credit: @kkvirani (statement credit: @jarrettbranch).

/-!
# Every prime occurs in OEIS A383941

Proves step `H1` of `oeis-a383941.R3`: every prime `p` occurs in the greedy coprime-to-last-and-sum
sequence `a`.

## Proof summary
Suppose for contradiction that a prime `p` never occurs in `a`.
1. Since `a` is injective, there is `N` such that `p < a n` for all `n ≥ N`.
2. By minimality of `a (n + 1)`, for every `n ≥ N` the prime `p` must fail coprimality with either
   `a n` or `(terms n).sum`, i.e., `p ∣ a n ∨ p ∣ (terms n).sum`.
3. If `p ∣ (terms n).sum` for some `n ≥ N`, then `Coprime (a (n + 1)) (terms n).sum` forces
   `¬ p ∣ a (n + 1)`, hence `¬ p ∣ (terms n).sum + a (n + 1) = (terms (n + 1)).sum`, contradicting
   (2) at `n + 1`.
4. Thus `¬ p ∣ (terms n).sum` for all `n ≥ N`, forcing `p ∣ a N` and `p ∣ a (N + 1)`, contradicting
   `Coprime (a (N + 1)) (a N)`.
-/

namespace A383941R3H1

open OMA.S_oeis_a383941

private def Admissible (n m : ℕ) : Prop :=
  1 ≤ m ∧ m ∉ terms n ∧ Nat.Coprime m (a n) ∧ Nat.Coprime m (terms n).sum

private lemma a_succ_eq_sInf (n : ℕ) :
    a (n + 1) = sInf {m | Admissible n m} := by
  simp [a, terms, Admissible]

private lemma terms_succ_eq (n : ℕ) :
    terms (n + 1) = terms n ++ [a (n + 1)] := by
  simp [a, terms]

private lemma sum_terms_succ (n : ℕ) :
    (terms (n + 1)).sum = (terms n).sum + a (n + 1) := by
  rw [terms_succ_eq, List.sum_append, List.sum_singleton]

private lemma step_props :
    ∀ n : ℕ, Admissible n (a (n + 1)) ∧ 1 ≤ a (n + 1) ∧ 1 ≤ (terms (n + 1)).sum := by
  intro n
  induction n with
  | zero =>
    have h1 : Admissible 0 1 := by
      simp [Admissible, a, terms]
    have hmem : Admissible 0 (a 1) := by
      rw [a_succ_eq_sInf]
      exact Nat.sInf_mem (s := {m | Admissible 0 m}) ⟨1, h1⟩
    refine ⟨hmem, hmem.1, ?_⟩
    rw [sum_terms_succ]
    have : 1 ≤ a (0 + 1) := hmem.1
    omega
  | succ n ih =>
    obtain ⟨_, ha_pos, hsum_pos⟩ := ih
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((terms (n + 1)).sum + a (n + 1) + 2)
    have hq_not_mem : q ∉ terms (n + 1) := by
      intro hmem
      have hle : q ≤ (terms (n + 1)).sum := List.le_sum_of_mem hmem
      omega
    have hq_cop_a : Nat.Coprime q (a (n + 1)) :=
      hq_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hq_cop_sum : Nat.Coprime q (terms (n + 1)).sum :=
      hq_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hne : {m | Admissible (n + 1) m}.Nonempty :=
      ⟨q, hq_prime.one_lt.le, hq_not_mem, hq_cop_a, hq_cop_sum⟩
    have hmem : Admissible (n + 1) (a (n + 2)) := by
      rw [a_succ_eq_sInf]
      exact Nat.sInf_mem hne
    refine ⟨hmem, hmem.1, ?_⟩
    rw [sum_terms_succ]
    omega

private lemma mem_terms_of_le {k n : ℕ} (h : k ≤ n) : a k ∈ terms n := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [a, terms]
  | succ n ih =>
    rw [terms_succ_eq, List.mem_append, List.mem_singleton]
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · exact Or.inl (ih (by omega))
    · exact Or.inr rfl

private lemma exists_index_of_mem_terms {n x : ℕ} (hx : x ∈ terms n) :
    ∃ k ≤ n, a k = x := by
  induction n with
  | zero =>
    simp only [terms, List.mem_singleton] at hx
    exact ⟨0, le_rfl, by simp [a, terms, hx]⟩
  | succ n ih =>
    rw [terms_succ_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨k, hk, rfl⟩ := ih hx
      exact ⟨k, by omega, rfl⟩
    · exact ⟨n + 1, le_rfl, rfl⟩

private lemma a_injective : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : a i ∈ terms (j - 1) := mem_terms_of_le (by omega)
    have hnot : a j ∉ terms (j - 1) := by
      have hj : j = (j - 1) + 1 := by omega
      rw [hj]
      exact (step_props (j - 1)).1.2.1
    exact hnot (hij ▸ hmem)
  · have hmem : a j ∈ terms (i - 1) := mem_terms_of_le (by omega)
    have hnot : a i ∉ terms (i - 1) := by
      have hi : i = (i - 1) + 1 := by omega
      rw [hi]
      exact (step_props (i - 1)).1.2.1
    exact hnot (hij.symm ▸ hmem)

private lemma not_dvd_of_coprime_prime {p m k : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime m k) (hdvd : p ∣ k) : ¬ p ∣ m := by
  intro hpm
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hdvd)

end A383941R3H1

open OMA.S_oeis_a383941 A383941R3H1 in
theorem OMA.solution : OMA.R_oeis_a383941_R3.H1 := by
  intro p hp
  by_contra hmiss
  push Not at hmiss
  have hfin : {n : ℕ | a n < p}.Finite :=
    (Set.finite_Iio p).preimage a_injective.injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  set N := B + 1
  have hgt : ∀ n, N ≤ n → p < a n := by
    intro n hn
    have hnotlt : ¬ a n < p := fun h => by have := hB h; omega
    have hne : a n ≠ p := hmiss n
    omega
  have hblock : ∀ n, N ≤ n → p ∣ a n ∨ p ∣ (terms n).sum := by
    intro n hn
    by_contra hnb
    push Not at hnb
    obtain ⟨hnda, hnds⟩ := hnb
    have hp_not_mem : p ∉ terms n := by
      intro hmem
      obtain ⟨k, _, hk⟩ := exists_index_of_mem_terms hmem
      exact hmiss k hk
    have hadm : Admissible n p :=
      ⟨hp.one_lt.le, hp_not_mem, hp.coprime_iff_not_dvd.mpr hnda, hp.coprime_iff_not_dvd.mpr hnds⟩
    have hle : a (n + 1) ≤ p := by
      rw [a_succ_eq_sInf]
      exact Nat.sInf_le hadm
    have hlt := hgt (n + 1) (by omega)
    omega
  have hndvd_sum : ∀ n, N ≤ n → ¬ p ∣ (terms n).sum := by
    intro n hn hsum
    have hcop_sum : Nat.Coprime (a (n + 1)) (terms n).sum := (step_props n).1.2.2.2
    have hnda1 : ¬ p ∣ a (n + 1) := not_dvd_of_coprime_prime hp hcop_sum hsum
    have hnds1 : ¬ p ∣ (terms (n + 1)).sum := by
      rw [sum_terms_succ]
      intro hsum1
      exact hnda1 ((Nat.dvd_add_right hsum).mp hsum1)
    rcases hblock (n + 1) (by omega) with ha1 | hs1
    · exact hnda1 ha1
    · exact hnds1 hs1
  have hdN : p ∣ a N := (hblock N le_rfl).resolve_right (hndvd_sum N le_rfl)
  have hdN1 : p ∣ a (N + 1) := (hblock (N + 1) (by omega)).resolve_right (hndvd_sum (N + 1) (by omega))
  exact not_dvd_of_coprime_prime hp (step_props N).1.2.2.1 hdN hdN1
