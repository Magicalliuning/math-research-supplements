import Single

namespace Tri286.One
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1.Diag

/-- Twice the input hinge sum has nonpositive upper linear error. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) →
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ n ≥ H,
    2*((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℝ) ≤
      Real.sqrt 2/2*(n:ℝ)^2 + ε*n

/-- Twice the combined output sum has lower error strictly better than
minus two times the cutoff along an unbounded subsequence. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H,
    Real.sqrt 2/2*(n:ℝ)^2 - (2-ε)*n ≤
      2*((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℝ)

lemma gap_at (r : ℕ → ℕ) (n : ℕ) :
    (flux r 0 0 n:ℝ) =
      ((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℝ) -
      ((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℝ) := by
  have e : flux r 0 0 n =
      ((∑ i ∈ (range n).filter (fun i => i < r i), (n-i) : ℕ) : ℤ) -
      ((∑ i ∈ (range n).filter (fun i => i < r i),
        ((n-r i)+(n-(2*r i-i))) : ℕ) : ℤ) := by
    unfold flux
    rw [← sum_filter]
    simp only [add_zero,Nat.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have := (mem_filter.mp hi).2
    dsimp [term]
    omega
  exact_mod_cast e

lemma input_output (h₁ : H1) (h₂ : H2) (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℕ, ∃ n ≥ H, (flux r 0 0 n:ℝ) ≤ (1-ε)*n := by
  obtain ⟨ε,he,t⟩ := h₂ r hr
  obtain ⟨M,hM⟩ := h₁ r hr (ε/2) (by positivity)
  refine ⟨ε/4,by positivity,fun H => ?_⟩
  obtain ⟨n,hn,h⟩ := t (H+M)
  refine ⟨n,by omega,?_⟩
  rw [gap_at]
  linarith [hM n (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  intro h₁ h₂ c hc
  choose r hr using fun i => actual_left_rays i 1
  by_contra h
  have miss (i : ℕ) : r i+c.toNat ≠ i+0 := by
    intro e
    exact h (OMA.R_oeis_a286297_R1_H2_R1.occurs_at_Y r hr c i (by omega))
  obtain ⟨K,hK⟩ := upper_missing r hr _ _ miss
  apply h
  apply cover_right r hr _ c hc.le
  intro C B H
  obtain ⟨n,hn,he⟩ := upgrade r hr K hK (input_output h₁ h₂ r hr) C B H
  refine ⟨n,hn,?_⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (tilt r n)) (Int.natCast_nonneg C)]

end Tri286.One
