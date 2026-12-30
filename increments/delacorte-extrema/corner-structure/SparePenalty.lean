import Checkerboard
import NestedTests

namespace DelacorteRadialBound.Checkerboard
open Finset PrimeExchange
variable {n : ℕ}

theorem four (q : Board n) :
    (∑ i, weight n i * radius n (q i)) - (∑ d ∈ range (n*n+1), penalty n q d) =
      4*(siteScore q : ℤ) := by
  have h := ordered_eq n q (fun d _ => group_card _ _)
  have e (a b : Cell n) :
      (coord n a.1 - coord n b.1)^2 + (coord n a.2 - coord n b.2)^2 = 4 * dst a b := by
    unfold coord dst;ring
  simp only [e,mul_left_comm _ (4:ℤ),← mul_sum] at h
  change 4 * raw q = _ at h
  rw [← twice] at h
  omega

theorem bump (q : Board n) (T : ℕ) (even : Even T) (h : T < siteScore q) :
    4 * (((T+1:ℕ):ℤ)+1) ≤ 4 * (siteScore q:ℤ) + penalty n q 2 := by
  have pos : 0 ≤ penalty n q 2 := by unfold penalty;split <;> positivity
  obtain ⟨k,hk⟩ := multiple_eight q
  obtain ⟨u,hu⟩ := even
  omega

end DelacorteRadialBound.Checkerboard

namespace DelacorteRadialBound.Pack.Nested.Projection
open Finset PrimeExchange DelacorteFilter
variable {n : ℕ} [NeZero n] (p : Projection n)

def used := univ.biUnion fun j => (p.bank j).keys
def margin := ∑ j, ((p.bank j).base.X.margin + (p.bank j).base.Y.margin)

/-- Any disjoint set of unused costs can be retained after linearization.
    This statement concerns the actual layout, with no counterexample
    assumption. -/
theorem reserved (v : p.valid) (q : Board n) (h : obey p.pins q) (T : ℕ)
    (D : Finset ℕ) (validD : D ⊆ range (n*n+1)) (dis : Disjoint p.used D) :
    p.sc * (4 * (siteScore q:ℤ) + ∑ d ∈ D, penalty n q d) ≤
      (∑ i, (p.test T).gain i (q i)) + p.margin := by
  have sub : p.used ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
    exact (p.bank j).bounded (v.2.2 j) hj
  have small : (∑ d ∈ p.used, penalty n q d) + (∑ d ∈ D, penalty n q d) ≤
      ∑ d ∈ range (n*n+1), penalty n q d := by
    rw [← sum_union dis]
    apply sum_le_sum_of_subset_of_nonneg (union_subset sub validD)
    intro d _ _
    unfold penalty;split <;> positivity
  have joint := mul_le_mul_of_nonneg_left small v.1.le
  rw [mul_add,mul_sum,used,sum_biUnion (show (↑(univ : Finset (Fin p.size)) :
      Set (Fin p.size)).PairwiseDisjoint (fun j => (p.bank j).keys) from
      fun i _ j _ ne => v.2.1 i j ne)] at joint
  have part : (∑ i, ∑ j ∈ p.menu i, (p.bank j).base.grant i (q i)) ≤
      ∑ j, ∑ i, (p.bank j).base.grant i (q i) := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => (p.bank j).base.grant i (q i))]
    apply sum_le_sum
    intro i _
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have paid := sum_le_sum (s:=univ) (fun j _ => (p.bank j).payment (v.2.2 j) q h)
  rw [sum_add_distrib] at paid
  simp only [test,margin,sum_sub_distrib,← mul_sum]
  rw [← Checkerboard.four q]
  linarith only [part,paid,joint]

theorem even_test (v : p.valid) (hn : 2 ≤ n) (unused : 2 ∉ p.used)
    (q : Board n) (h : obey p.pins q) (T : ℕ) (even : Even T)
    (high : T < siteScore q) : (p.test (T+1)).accepts q := by
  have two : ({2} : Finset ℕ) ⊆ range (n*n+1) := by
    rw [singleton_subset_iff,mem_range]; nlinarith
  have a := p.reserved v q h (T+1) {2} two (disjoint_singleton_right.mpr unused)
  rw [sum_singleton] at a
  have g := mul_le_mul_of_nonneg_left (Checkerboard.bump q T even high) v.1.le
  exact sub_le_iff_le_add.mpr (g.trans a)

/-- An even target may be increased by one in the assignment test
    provided the even-label divisor class was not billed. -/
theorem improved (v : p.valid) (hn : 2 ≤ n) (unused : 2 ∉ p.used)
    {ok : Label n → Cell n → Prop} (T : ℕ) (even : Even T)
    (price : (p.test (T+1)).refutes ok) (q : Board n)
    (h : obey p.pins q) (fit : ∀ i, ok i (q i)) : siteScore q ≤ T := by
  by_contra! high
  exact ((p.test (T+1)).restricted ok q).mp price q fit (p.even_test v hn unused q h T even high)

end DelacorteRadialBound.Pack.Nested.Projection
#print axioms DelacorteRadialBound.Checkerboard.four
#print axioms DelacorteRadialBound.Checkerboard.bump
#print axioms DelacorteRadialBound.Pack.Nested.Projection.reserved
#print axioms DelacorteRadialBound.Pack.Nested.Projection.improved
