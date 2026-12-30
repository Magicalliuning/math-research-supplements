import Mathlib.Tactic

namespace Erdos564SignedLift
open Finset

/-- An optimal packing of Z witnesses has at most J*Z essential coordinates. -/
theorem packing_charge {ι : Type*} (T A : Finset ι) (J Z : ℕ)
    (d : ι → ℝ) (hA : A.card ≤ J * Z)
    (h1 : ∀ i ∈ T, d i ≤ 1) (h0 : ∀ i ∈ T, i ∉ A → d i = 0) :
    ∑ i ∈ T, d i ≤ (J:ℝ)*Z := by
  classical
  calc
    _ ≤ ∑ i ∈ T, if i ∈ A then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i hi
      split_ifs with h
      · exact h1 i hi
      · exact (h0 i hi h).le
    _ ≤ (J:ℝ)*Z := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hc : (T.filter (· ∈ A)).card ≤ J * Z :=
        (card_le_card (show T.filter (· ∈ A) ⊆ A from
          fun _ h => (mem_filter.mp h).2)).trans hA
      exact_mod_cast hc

/-- The full intersection bound at the right endpoint, per variable. -/
theorem endpoint (d C L : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    let q := 1000*(d+C+L+20)
    (2*d+1/2+(C+L+4-q)/3 + (q/2)/2 < -q/100) ∧
    (2*d+1/2+(C+L+4-2*q)/3 + (31*q/24)/2 < -q/100) := by
  dsimp
  constructor <;> linarith

/-- Enough slack even when the exceptional pair fraction is 7/25. -/
theorem pair_budget (q p : ℝ) (hq : 100 ≤ q) (hp : p ≤ 7/25) :
    1+p*q < q/2 ∧ q+p*q < 31*q/24 := by
  have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ q by linarith)
  constructor <;> linarith

/-- Number of within-part ordered pairs for balanced parts of a finite set. -/
theorem four_blocks (v : ℕ) (g : Fin 4 → ℕ) (h : ∑ i, g i = v)
    (hb : ∀ i, 4 * g i ≤ v + 3) :
    4 * (∑ i, g i * (g i - 1)) ≤ v * (v - 1) := by
  calc
    _ = ∑ i, g i * (4 * (g i - 1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, g i * (v - 1) := by
      apply sum_le_sum
      intro i _
      apply Nat.mul_le_mul_left
      have := hb i
      omega
    _ = _ := by rw [← sum_mul, h]

#print axioms packing_charge
#print axioms endpoint
#print axioms pair_budget
#print axioms four_blocks
end Erdos564SignedLift
