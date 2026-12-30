import Marks9Checks0
import Marks9Checks1
import Marks9Checks2
import Marks9Prices
namespace DelacorteRadialBound.Pack.Marks9
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem valid : plan.valid := by
  refine ⟨by change 0 < (4:ℤ);norm_num,different,?_⟩
  change ∀ j : J, (bank j).check pins 4
  intro j
  fin_cases j
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19

theorem estimate (q : I ≃ S) :
    (siteScore q:ℤ) + ∑ i, premium i (q i) ≤ 299125 :=
  plan.adjusted valid row col premium fit 299125 total q (unpinned q)
theorem nonneg (q : I ≃ S) (i : I) : 0 ≤ premium i (q i) := by
  unfold premium;split <;> norm_num
theorem upper (q : I ≃ S) : siteScore q ≤ 299125 := by
  have h := estimate q
  have p := sum_nonneg (s:=univ) (fun i _ => nonneg q i)
  omega
theorem original : OMA.S_oeis_a261177.a 9 ≤ 299125 := by
  apply Finset.sup_le
  intro σ _
  exact upper ((σ.trans finProdFinEquiv).symm)
theorem miss (q : I ≃ S) (i : I) (mem : i ∈ focus) (out : ¬Two.corner (q i)) :
    siteScore q ≤ 298833 := by
  have off : ∀ s : S, ¬Two.corner s → inCorner s = false := by
    unfold Two.corner Two.edge;decide +kernel
  have h : premium i (q i) = 292 := if_pos ⟨mem,off _ out⟩
  have p := Projection.rebate (estimate q) (nonneg q) i h.ge
  omega
theorem force (q : I ≃ S) (high : 298833 < siteScore q) :
    ∀ i ∈ focus, Two.corner (q i) := by
  intro i mem
  by_contra out
  exact high.not_ge (miss q i mem out)
end DelacorteRadialBound.Pack.Marks9
#print axioms DelacorteRadialBound.Pack.Marks9.estimate
#print axioms DelacorteRadialBound.Pack.Marks9.upper
#print axioms DelacorteRadialBound.Pack.Marks9.original
#print axioms DelacorteRadialBound.Pack.Marks9.miss
#print axioms DelacorteRadialBound.Pack.Marks9.force
