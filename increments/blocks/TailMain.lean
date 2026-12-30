import ReserveRange
import TailReserve

/-!
Combining dense transfers, pair reservoirs, and the adaptive upper tail
bound. Liuning Peng with OpenAI Codex. No upper bound on the target sum.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks

theorem combine {n K m c h r L s : ℕ}
    (hn : 2≤n) (pk : 1≤K) (hm : 1≤m) (kc : K≤c)
    (step : K≤r*L) (space : 2*h+3*r+L ≤ K+2)
    (sk : 3≤s) (sq : K+1≤s*s)
    (bd : 4*K≤2*n+h) (bd' : 2*K+2*s≤n+h+3)
    (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  by_cases enough : 2*K≤n+1
  · exact wide n K m c hn pk hm kc enough y hy mass wt
  by_cases dense : (K+1)*m ≤ h*m + ∑ i ∈ range (K+1), min m (y i)
  · exact DenseRows.dense hm step space y hy mass wt dense
  have small := lt_of_not_ge dense
  by_cases plenty : (K-2)*(m-1)≤y 0
  · exact BlockTrade.enough_zeros pk kc y (fun i _ => hy i) mass wt plenty
  let u := y 0/m
  have qu : u < K-2 := by
    by_contra! big
    have b1 := Nat.mul_le_mul_right m big
    have b2 := Nat.mul_le_mul_left (K-2) (show m-1≤m by omega)
    exact plenty (b2.trans (b1.trans (Nat.div_mul_le_self _ _)))
  by_cases easy : u+K+2≤n
  · exact available hm y hy mass wt easy
  have hle : h≤K := by omega
  have uq : 1≤u := by omega
  let t := 2*u+2-K
  have pt : 1≤t := by unfold t;omega
  have tk : t≤K := by unfold t;omega
  by_cases tail : BlockTrade.tail K t y ≤ m
  · have d : PositiveBlocks.Down K y := fun _ _ _ xy yk => decline hy xy yk
    exact BlockTrade.top_test hm pt tk kc y d mass wt tail (by change _ ≤ 2*u+2;unfold t;omega)
  let S := (range (K+1)).filter fun i => m≤y i
  have one : m≤y 0 := by
    have e := Nat.mul_le_mul_right m uq
    rw [one_mul] at e
    exact e.trans (Nat.div_mul_le_self _ _)
  have nonempty : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),one⟩⟩
  let a := S.max' nonempty
  have ha : a∈S := S.max'_mem nonempty
  obtain ⟨ma,full⟩ := mem_filter.mp ha
  have ak : a≤K := by have := mem_range.mp ma;omega
  have last (i) (ai : a<i) (ik : i≤K) : y i<m := by
    by_contra! no
    have le : i≤a := le_max' S i (mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩)
    omega
  by_cases strip : 2*s≤a+1
  · exact complete_start hm hy mass wt sk sq ak full strip
  let w := max (a+1) (K-t)
  apply solve_barrier (w:=w) hm hy mass wt ak full last small (le_max_left _ _)
    (le_max_right _ _) (lt_of_not_ge tail)
  change u + (K-h)+1+w≤n
  unfold w t
  omega

/-- One convenient choice is r just above the square root of K.
The range is n ≥ 7K/4+r, subject to the explicit side bounds on r. -/
theorem seven_fourths {n K m c r : ℕ}
    (hn : 2≤n) (pk : 1≤K) (hm : 1≤m) (kc : K≤c)
    (pr : 3≤r) (sqrt : K+1≤r*r) (big : 12*r≤K+14)
    (width : 7*K+4*r≤4*n)
    (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m) :
    ∃ F : Fin m → Bag, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  exact combine (h:=(K+2-4*r)/2) (r:=r) (L:=r) hn pk hm kc
    (by omega) (by omega) pr sqrt (by omega) (by omega) y hy mass wt
end Reserves
