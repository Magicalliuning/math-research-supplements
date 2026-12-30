import Mathlib

namespace E86Column
open Finset

/-- Disjoint translates, with no equidistribution assumption on the ambient set. -/
theorem translate_pack {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (f : ι → Ω → ℝ) (a : ℝ)
    (ht : ∀ i, a ≤ ∑ x, p x * f i x) (hd : ∀ x, ∑ i, f i x ≤ 1) :
    Fintype.card ι * a ≤ (1:ℝ) := by
  calc
    _ = ∑ _i : ι, a := by simp
    _ ≤ ∑ i, ∑ x, p x * f i x := Finset.sum_le_sum fun i _ => ht i
    _ = ∑ x, p x * ∑ i, f i x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ x, p x := Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) (hd x)
    _ = 1 := h1

theorem packing_cut (t a : ℝ) (ht : 0 < t) (ha : 2 < t * a^2)
    (hu : (t*a)^2 ≤ t + t*(t-1)*(a^2/2)) : False := by
  have hw := mul_lt_mul_of_pos_left ha ht
  nlinarith [mul_nonneg ht.le (sq_nonneg a)]

theorem shared_dist (a b c d e f g r s : ℝ)
    (h₁ : a ≤ r) (h₂ : b ≤ s) (h₃ : c ≤ r) (h₄ : d ≤ s)
    (h₅ : e ≤ r) (h₆ : f ≤ s) (h₇ : g ≤ r) :
    a+b+c+d+e+f+g ≤ 4*r+3*s := by linarith

theorem move_zero {G : Type*} [AddCommGroup G] (d u v : G)
    (h : d+u=0) (k : d+v=0) : u=v := add_left_cancel (h.trans k.symm)

theorem second_swap (a b c d e : Bool) :
    ((a ^^ c ^^ e) ^^ (a ^^ d ^^ e) ^^ (b ^^ c ^^ e) ^^ (b ^^ d ^^ e)) = false := by
  revert a b c d e
  decide

theorem same_column (a b c d e : Bool) :
    ((a ^^ c ^^ e) ^^ (b ^^ c ^^ e)) = ((a ^^ d ^^ e) ^^ (b ^^ d ^^ e)) := by
  revert a b c d e
  decide

theorem three_positions (a b x y z : Bool) :
    ((a ^^ x ^^ z) ^^ (a ^^ y ^^ z)) = ((b ^^ x) ^^ (b ^^ y)) := by
  revert a b x y z
  decide

theorem score_gap (ε price ρ η : ℝ) (h : 0 < ε)
    (hl : price = 2*ε) (ha : η = ε/8) (hr : 2*ρ/price < ε/8) :
    1/2 + price/4 + η < 1/2 + ε - ε/8 - 2*ρ/price := by linarith

end E86Column
#print axioms E86Column.translate_pack
#print axioms E86Column.packing_cut
#print axioms E86Column.shared_dist
#print axioms E86Column.move_zero
#print axioms E86Column.second_swap
#print axioms E86Column.same_column
#print axioms E86Column.three_positions
#print axioms E86Column.score_gap
