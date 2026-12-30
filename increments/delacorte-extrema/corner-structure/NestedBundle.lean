import NestedAxis
namespace DelacorteRadialBound.Pack.Nested
open Finset

structure Bundle (n : ℕ) where
  base : Band n
  points : Array (Cut n)
  dx : Adjust
  dy : Adjust

namespace Bundle
variable {n : ℕ} (b : Bundle n)
def ids := range b.points.size
def cut (j : ℕ) := b.points[j]?.getD ⟨0,0,0,0,0,∅⟩
def key (j : ℕ) := (b.cut j).d
def keys := b.ids.image b.key

def bill (f : Cut n → ℤ) (t z : ℕ) :=
  ∑ j ∈ b.ids, if (b.cut j).len = t then (b.cut j).rate * (f (b.cut j) + 2 * (z:ℤ))^2 else 0

def check [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :=
  b.base.accurate pins sc ∧ (∀ j ∈ b.ids, (b.cut j).correct b.base pins sc) ∧
  (∀ i ∈ b.ids, ∀ j ∈ b.ids, b.key i = b.key j → i = j) ∧
  checked n b.base.count b.base.X b.dx (b.bill Cut.bX) = true ∧
  checked n b.base.count b.base.Y b.dy (b.bill Cut.bY) = true

instance checkDec [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (b.check pins sc) := by unfold check;infer_instance

theorem collect [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (f : Cut n → ℤ) (c : ℕ → Fin n) :
    (∑ t ∈ range (b.base.count+1), b.bill f t (accum c t)) =
      ∑ j ∈ b.ids, (b.cut j).rate * (f (b.cut j) + 2 * (accum c (b.cut j).len : ℤ))^2 := by
  unfold bill
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  have small : (b.cut j).len ∈ range (b.base.count+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).1)
  simp only [sum_ite_eq,if_pos small]

theorem bounded [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) : b.keys ⊆ range (n*n+1) := by
  intro d h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).2.1)

theorem payment [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (q : Label n ≃ Cell n) (h : obey pins q) :
    (∑ i, b.base.grant i (q i)) ≤
      b.base.X.margin + b.base.Y.margin + ∑ d ∈ b.keys, sc * penalty n q d := by
  let X := fun j => x (q (b.base.tile j))
  let Y := fun j => y (q (b.base.tile j))
  have r := axis _ _ _ _ _ X ok.2.2.2.1
  have c := axis _ _ _ _ _ Y ok.2.2.2.2
  rw [b.collect ok Cut.bX X] at r
  rw [b.collect ok Cut.bY Y] at c
  have inj : Set.InjOn b.key ↑b.ids := fun i hi j hj eq => ok.2.2.1 i hi j hj eq
  rw [b.base.total ok.1,keys,sum_image inj]
  have s := sum_congr (show b.ids = b.ids from rfl)
    (fun j hj => Cut.price ok.1 (ok.2.1 j hj) q h)
  rw [sum_add_distrib] at s
  unfold key
  rw [← s]
  simp only [X,Y,x,y] at r c ⊢
  linarith only [r,c]

end Bundle

variable {n m : ℕ} [NeZero n]

theorem cap (q : Label n ≃ Cell n) (sc : ℤ) (pos : 0 < sc)
    (pins : Array (Option (Cell n))) (h : obey pins q)
    (b : Fin m → Bundle n) (menu : Label n → Finset (Fin m))
    (disjoint : ∀ i j, i ≠ j → Disjoint (b i).keys (b j).keys)
    (ok : ∀ i, (b i).check pins sc)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).base.grant i (q i))
    (T : ℕ) (total : (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).base.X.margin + (b j).base.Y.margin)) < sc * (4*((T:ℤ)+1))) :
    siteScore q ≤ T := by
  have nonneg (d : ℕ) : 0 ≤ sc * penalty n q d := by
    unfold penalty;split <;> positivity
  have sub : (univ.biUnion fun j => (b j).keys) ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
    exact (b j).bounded (ok j) hj
  have joint : (∑ j, ∑ d ∈ (b j).keys, sc * penalty n q d) ≤
      sc * ∑ d ∈ range (n*n+1), penalty n q d := by
    rw [← sum_biUnion (show (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => (b j).keys) from fun i _ j _ e => disjoint i j e),mul_sum]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have allowed (i) : sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).base.grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have all := sum_le_sum (s:=univ) (fun i _ => allowed i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp q col,sum_comm] at all
  have bill := sum_le_sum (s:=univ) (fun j _ => (b j).payment (ok j) q h)
  rw [sum_add_distrib] at bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n*n+1), penalty n q d <
      4*((T:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [all,bill,joint,total]
  apply place_deduction q T (fun _ => 0) (fun _ => 0) (-4*((T:ℤ)+1)+1)
  · simp only [zero_add,zero_sub,sum_neg_distrib];omega
  · simp only [sum_const_zero];omega
end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteRadialBound.Pack.Nested.Bundle.payment
#print axioms DelacorteRadialBound.Pack.Nested.cap
