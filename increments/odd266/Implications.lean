import Mathlib

/-! Comparison of sufficient conditions in the pending A266191 reductions.
No permutation hypothesis or result about the actual sequence is assumed.
Liuning Peng (@Magicalliuning) with Codex. Based on our A266191 reductions
for lefttosolve2/open-math-agents. See https://oeis.org/A266191.

For the same target and unchanged other hypotheses, geometric_to_polynomial
allows R14 to cover R9 and R15 to cover R12. Along with polynomial_to_sqrt
it lets R17 cover both R13 and R16. At the step R7.H1, follow_H1 and
follow_H2 show that the R4 assumptions follow from the R3 assumptions.
Only the implications between the criteria are asserted here.
Lean 4.33.1 with Mathlib 4.33.1. -/
namespace A266191Comparison
open Finset

private theorem square_exponential (d : ℕ) (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith [Nat.mul_le_mul_right d hd]

theorem scale (d : ℕ) (hd : 4 ≤ d) :
    (d * 2^(7*d/2))^5 ≤ (11^d)^6 := by
  have h : (d * 2^(7*d/2))^2 ≤ (2^8)^d := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      _ ≤ 2^d * 2^(7*d/2*2) := Nat.mul_le_mul_right _ (square_exponential d hd)
      _ ≤ 2^(8*d) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = ((d * 2^(7*d/2))^2)^5 := by ring
    _ ≤ ((2^8)^d)^5 := Nat.pow_le_pow_left h _
    _ = ((2^8)^5)^d := by simp only [← pow_mul]; congr 1; ring
    _ ≤ ((11^6)^2)^d := Nat.pow_le_pow_left (by decide) _
    _ = ((11^d)^6)^2 := by simp only [← pow_mul]; congr 1; ring

theorem geometric_to_polynomial (a : ℕ → ℕ)
    (old : ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
      2 * (∑ i ∈ Finset.range (11 ^ d), a (i + 2)) ≤ d * (11 ^ d / 3) * 2 ^ (7 * d / 2)) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ (∑ i ∈ Finset.range N, a (i + 2)) ^ 5 ≤ N ^ 11 := by
  intro B
  obtain ⟨d,hb,hs⟩ := old (max B 4)
  have hd : 4 ≤ d := by omega
  refine ⟨11^d, (show B ≤ d from by omega).trans (Nat.lt_pow_self (by decide : 1 < 11)).le, ?_⟩
  have hn : ∑ i ∈ Finset.range (11 ^ d), a (i + 2) ≤ (d * 2^(7*d/2)) * 11^d := by
    have h1 := Nat.mul_le_mul_right (2 ^ (7 * d / 2)) (Nat.mul_le_mul_left d (Nat.div_le_self (11^d) 3))
    rw [mul_right_comm d (11^d) (2^(7*d/2))] at h1
    exact le_trans (by omega) (hs.trans h1)
  calc
    _ ≤ ((d * 2^(7*d/2)) * 11^d)^5 := Nat.pow_le_pow_left hn _
    _ ≤ (11^d)^6 * (11^d)^5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (scale d hd)
    _ = _ := by ring

theorem polynomial_to_sqrt (a : ℕ → ℕ)
    (old : ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ (∑ i ∈ Finset.range N, a (i + 2)) ^ 5 ≤ N ^ 11) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ (∑ i ∈ Finset.range N, Nat.sqrt (a (i + 2))) ^ 5 ≤ N ^ 8 := by
  intro B
  obtain ⟨N,hb,hs⟩ := old B
  refine ⟨N,hb,?_⟩
  let t := ∑ i ∈ Finset.range N, Nat.sqrt (a (i + 2))
  have h : t ^ 2 ≤ N * ∑ i ∈ Finset.range N, a (i + 2) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1:ℕ)) (fun i => Nat.sqrt (a (i+2)))
    simp only [one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one] at hc
    apply hc.trans
    exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => by rw [sq]; exact Nat.sqrt_le _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (t^5)^2 = (t^2)^5 := by ring
    _ ≤ (N * ∑ i ∈ Finset.range N, a (i + 2))^5 := Nat.pow_le_pow_left h _
    _ ≤ N^5 * N^11 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs
    _ = (N^8)^2 := by ring

theorem quantile_1 (m x : ℕ) (h : 7*x ≤ m-1) : 10*x ≤ 3*m-1 := by omega
theorem quantile_2 (m x y : ℕ) (h : 7*x+7*y ≤ 2*m) : 10*x+10*y ≤ 6*m := by omega


theorem follow_H1 (a : ℕ → ℕ) (old : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
    7 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 2) ^ 5)).card ≤ m - 1) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 2) ^ 5)).card ≤ 3 * m - 1 := by
  obtain ⟨M,h⟩ := old
  exact ⟨M,fun m hm => quantile_1 m _ (h m hm)⟩

theorem follow_H2 (a : ℕ → ℕ) (old : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    7 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 3) ^ 5)).card +
    7 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 4) ^ 5)).card ≤ 2 * m) :
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 3) ^ 5)).card +
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 6 ≤ a (3 * k + 4) ^ 5)).card ≤ 6 * m := by
  intro B
  obtain ⟨m,hm,h⟩ := old B
  exact ⟨m,hm,quantile_2 m _ _ h⟩

#print axioms follow_H1
#print axioms follow_H2
#print axioms geometric_to_polynomial
#print axioms polynomial_to_sqrt
#print axioms quantile_1
#print axioms quantile_2
end A266191Comparison
