import Marks13Checks0
import Marks13Checks1
import Marks13Checks2
import Marks13Checks3
import Marks13Checks4
import Marks13Checks5
import Marks13Prices
namespace DelacorteRadialBound.Pack.Marks13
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
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
  · exact pass40
  · exact pass41

theorem estimate (q : I ≃ S) :
    (siteScore q:ℤ) + ∑ i, premium i (q i) ≤ 3217988 :=
  plan.adjusted valid row col premium fit 3217988 total q (unpinned q)
theorem nonneg (q : I ≃ S) (i : I) : 0 ≤ premium i (q i) := by
  unfold premium;split <;> norm_num
theorem upper (q : I ≃ S) : siteScore q ≤ 3217988 := by
  have h := estimate q
  have p := sum_nonneg (s:=univ) (fun i _ => nonneg q i)
  omega
theorem original : OMA.S_oeis_a261177.a 13 ≤ 3217988 := by
  apply Finset.sup_le
  intro σ _
  exact upper ((σ.trans finProdFinEquiv).symm)
theorem miss (q : I ≃ S) (i : I) (mem : i ∈ focus) (out : ¬Two.corner (q i)) :
    siteScore q ≤ 3216072 := by
  have off : ∀ s : S, ¬Two.corner s → inCorner s = false := by
    unfold Two.corner Two.edge;decide +kernel
  have h : premium i (q i) = 1916 := if_pos ⟨mem,off _ out⟩
  have p := Projection.rebate (estimate q) (nonneg q) i h.ge
  omega
theorem force (q : I ≃ S) (high : 3216072 < siteScore q) :
    ∀ i ∈ focus, Two.corner (q i) := by
  intro i mem
  by_contra out
  exact high.not_ge (miss q i mem out)
theorem frames :
    OMA.S_oeis_a261177.a 13 ≤ 3216080 ↔
    ∀ q : I ≃ S, q 119 = (0,0) → (q 167 = Two.side 13 ∨ q 167 = Two.far 13) →
      siteScore q ≤ 3216080 := by
  refine Two.bound (by decide) 119 167 (by decide) _ ?_
  intro q hi
  have t := force q (by omega)
  exact ⟨t _ (by decide),t _ (by decide)⟩
end DelacorteRadialBound.Pack.Marks13
#print axioms DelacorteRadialBound.Pack.Marks13.estimate
#print axioms DelacorteRadialBound.Pack.Marks13.upper
#print axioms DelacorteRadialBound.Pack.Marks13.original
#print axioms DelacorteRadialBound.Pack.Marks13.frames
#print axioms DelacorteRadialBound.Pack.Marks13.miss
#print axioms DelacorteRadialBound.Pack.Marks13.force
