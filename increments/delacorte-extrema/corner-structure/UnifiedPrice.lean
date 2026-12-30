import SparePenalty
import FoldGrid
import TwoMarks

namespace DelacorteRadialBound.Pack.Nested.Projection
open Finset PrimeExchange
variable {n : ℕ} [NeZero n]

/-- Charge a signed cell-dependent adjustment in the original score
    units. All positions, including those with zero adjustment, are tested. -/
theorem adjusted (p : Projection n) (v : p.valid)
    (row : Label n → ℤ) (col : Cell n → ℤ) (fee : Label n → Cell n → ℤ)
    (fit : ∀ i s, p.sc * (weight n i * radius n s + 4 * fee i s) ≤
      row i + col s + ∑ j ∈ p.menu i, (p.bank j).base.grant i s)
    (T : ℕ) (budget : (∑ i, row i) + (∑ s, col s) + p.margin < p.sc * (4 * ((T:ℤ) + 1)))
    (q : Board n) (ob : obey p.pins q) :
    (siteScore q:ℤ) + ∑ i, fee i (q i) ≤ T := by
  have reserve := p.reserved v q ob T ∅ (empty_subset _) (by simp)
  simp only [sum_empty,add_zero] at reserve
  have cell (i : Label n) :
      (p.test T).gain i (q i) + p.sc * (4 * fee i (q i)) ≤ row i + col (q i) := by
    unfold test
    have step := fit i (q i)
    rw [mul_add] at step
    linarith only [step]
  have all := sum_le_sum (s:=univ) (fun i _ => cell i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,Equiv.sum_comp q col] at all
  have lt : (siteScore q:ℤ) + ∑ i, fee i (q i) < (T:ℤ) + 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*p.sc from by have := v.1;positivity)
    linarith only [reserve,all,budget]
  omega

theorem rebate {P : Type} [Fintype P] {fee : P → ℤ} {A U B : ℤ}
    (price : A + ∑ i, fee i ≤ U) (positive : ∀ i, 0 ≤ fee i)
    (i : P) (paid : B ≤ fee i) : A ≤ U - B := by
  have := single_le_sum (f:=fee) (fun j _ => positive j) (mem_univ i)
  omega

end DelacorteRadialBound.Pack.Nested.Projection
#print axioms DelacorteRadialBound.Pack.Nested.Projection.adjusted
#print axioms DelacorteRadialBound.Pack.Nested.Projection.rebate
