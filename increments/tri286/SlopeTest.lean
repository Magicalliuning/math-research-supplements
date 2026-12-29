import IntegerSlope

namespace Tri286.Offset
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

theorem no_integer_limit {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (test : ∀ q : ℤ, 1 ≤ q → ∃ ε : ℝ, 0<ε ∧ ∀ H : ℕ, ∃ n ≥ H,
      ε*n < |(flux r 0 0 n:ℝ)-q*n|)
    (c : ℤ) : ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  by_contra miss
  obtain ⟨q,hq,lim,_⟩ := integer_slope hr c miss
  obtain ⟨ε,he,w⟩ := test q hq
  obtain ⟨H,h⟩ := lim ε he
  obtain ⟨n,hn,b⟩ := w H
  exact (h n hn).not_gt b

theorem permutation_of_nonintegrality
    (test : ∀ k : ℕ, 0 < k →
      (∀ v : ℕ, v < k → ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=v) →
      ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=k) →
      ∀ q : ℤ, 1 ≤ q → ∃ ε : ℝ, 0<ε ∧ ∀ H : ℕ, ∃ n ≥ H,
        ε*n < |(flux r 0 0 n:ℝ)-q*n|) :
    OMA.S_oeis_a286297.main := by
  have all (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hz : k=0
      · subst k
        exact all_zero_columns_Q
      choose r hr using fun i => actual_left_rays i k
      exact no_integer_limit hr (test k (by omega) ih r hr)
  apply OMA.R_oeis_a286297_R1.main OMA.solution
  apply OMA.R_oeis_a286297_R1_H2_R1.main
  · exact fun c _ => all 1 c
  exact fun k _ _ c _ _ => all k c

theorem unbounded_tilt {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (test : ∀ B : ℤ, ∃ n, B < |tilt r n|)
    (c d : ℤ) (ne : c ≠ d) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨ (∃ n : ℕ, |d| ≤ n ∧ V n d=v) := by
  by_contra! h
  have hc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by rintro ⟨i,hi,e⟩;exact h.1 i hi e
  have hd : ¬ ∃ n : ℕ, |d| ≤ n ∧ V n d=v := by rintro ⟨i,hi,e⟩;exact h.2 i hi e
  obtain ⟨_,_,B,b⟩ := two_lines hr c d ne hc hd
  obtain ⟨n,h⟩ := test B
  exact (b n).1.not_gt h

end Tri286.Offset
