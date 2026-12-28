import Mathlib.Tactic
namespace Erdos564Groups
open Finset
/-- Summing the two guaranteed lower bounds does not suffice after deletion. -/
theorem deletionGap {m l : ℝ} (j : ℕ) (hm : 0 < m) (hl : 0 < l) (h : l < 1/2) :
    2*m*l^(j+1) < m*l^j := by
  have p : 0 < m*l^j := by positivity
  have w := mul_lt_mul_of_pos_left h p
  rw [pow_succ]
  linarith

/-- A normalized pair of positions passes the whole-word test and fails the projection. -/
theorem concrete : (1:ℚ)/16 ≥ (1/4)^2 ∧ (7:ℚ)/16 ≥ (1/4)^2 ∧
    2*(1:ℚ)/16+2*(7:ℚ)/16 = 1 ∧ 2*(1:ℚ)/16 < 1/4 := by norm_num

theorem partialWords (q : ℕ) :
    Fintype.card (Fin q → Option Bool) = 3 ^ q := by
  simp [Fintype.card_option]

theorem project {V : Type*} [DecidableEq V] {x : V} {A B I : Finset V}
    (hb : B ⊆ insert x A) (hi : I ⊆ B) :
    I ⊆ A ∨ ∃ U ⊆ A, I = insert x U := by
  by_cases hx : x ∈ I
  · refine Or.inr ⟨I.erase x, ?_, (insert_erase hx).symm⟩
    intro i h
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    exact (mem_insert.mp (hb (hi mem))).resolve_left ne
  · left
    intro i h
    exact (mem_insert.mp (hb (hi h))).resolve_left (fun e => hx (e ▸ h))

theorem splitCount {m l u b : ℝ} (i : ℕ) (hl : 0 ≤ l)
    (g : m*l^i ≤ u) (k : l*u ≤ b) : m*l^(i+1) ≤ b := by
  rw [pow_succ, ← mul_assoc, mul_comm]
  exact (mul_le_mul_of_nonneg_left g hl).trans k

theorem charge (s q : ℕ) : 2 * ∑ i ∈ range s, (i-q) = (s-q)*(s-q-1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases e : s < q
    · rw [Nat.sub_eq_zero_of_le e.le, Nat.sub_eq_zero_of_le e]
    · have h : s+1-q = s-q+1 := by omega
      rw [h]
      cases (s-q) with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_sub_one]
        ring

theorem unionGap {q l s : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l)
    (h : 4*(q+l+1) ≤ s) : 1+s*l < (s-q)*(s-q-1)/2 := by
  have ha : 4 ≤ s := by linarith
  have hb : 3*s/4 ≤ s-q := by linarith
  have m : (3*s/4)*(3*s/4-1) ≤ (s-q)*(s-q-1) :=
    mul_le_mul hb (by linarith) (by linarith) (by linarith)
  have t : s*l ≤ s*(s/4-1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg s]

#print axioms deletionGap
#print axioms concrete
#print axioms partialWords
#print axioms project
#print axioms splitCount
#print axioms charge
#print axioms unionGap
end Erdos564Groups
