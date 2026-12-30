import Track
/-!
# A266191. Compare the old count and envelope with the new length budget
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The inputs reproduce the two hypotheses of PR #403426 verbatim.
-/
namespace Odd266.Compare
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1 Odd266.Barrier Odd266.Local
open Classical

lemma factor (d : ℕ) : (d+9)*9^d ≤ 9*10^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right 10 ih, Nat.zero_le (d*9^d)]

lemma compare (d : ℕ) (hd : 3456 ≤ d)
    (h₁ : ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 2^(2^(d/2)) ≤ x)).card ≤ 3^d)
    (h₂ : ∀ i : ℕ, i < 11^d+2 → (a (i+2)).divMaxPow 2 < 2^(3^d)) :
    384 * mass (11^d) (2^(d-3)) ≤ 10^d := by
  let S := stock (11^d) (2^(d-3))
  have hi : 2^(d/2) < 2^(d-3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs : S.card ≤ 3^d := by
    refine le_trans (Finset.card_le_card ?_) h₁
    intro x hx
    obtain ⟨hi',hb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hi'
    refine Finset.mem_filter.mpr ⟨hm,ho,?_⟩
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2^(d/2) ≤ Nat.log 2 x by unfold bits at hb;omega)).trans
      (Nat.pow_log_le_self 2 ho.pos.ne')
  have hlen (x : ℕ) (hx : x ∈ S) : bits x ≤ 3^d := by
    obtain ⟨hx,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hj' : j < 11^d+3 := by rwa [← len]
    have hx' : a (j+1) = x := (at_index hj).trans he
    have hp : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
    apply bit_le _ hp
    cases j with
    | zero =>
      rw [← hx',show a (0+1) = 1 by rfl]
      exact Nat.one_lt_pow (by omega) (by decide)
    | succ j =>
      have hh := h₂ j (by omega)
      change a (j+2) = x at hx'
      rwa [hx',core_unique (x:=x) (u:=x) (e:=0) (by simp) ho] at hh
  have hm : mass (11^d) (2^(d-3)) ≤ 9^d := by
    calc
      _ ≤ ∑ _x ∈ S, 3^d := Finset.sum_le_sum hlen
      _ = S.card*3^d := by simp
      _ ≤ 3^d*3^d := Nat.mul_le_mul_right _ hs
      _ = _ := (mul_pow 3 3 d).symm
  have hh := factor d
  have hl := Nat.mul_le_mul_right (9^d) (show 3456 ≤ d+9 by omega)
  omega

theorem old_to_budget
    (h₁ : ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 2^(2^(d/2)) ≤ x)).card ≤ 3^d)
    (h₂ : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ i : ℕ, i < 11^d + 2 →
      (a (i+2)).divMaxPow 2 < 2^(3^d)) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 384 * mass (11^d) (2^(d-3)) ≤ 10^d := by
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂
  exact ⟨A+B+3456,fun d hd => compare d (by omega) (hA _ (by omega)) (hB _ (by omega))⟩

end Odd266.Compare

#print axioms Odd266.Compare.factor
#print axioms Odd266.Compare.compare
#print axioms Odd266.Compare.old_to_budget
