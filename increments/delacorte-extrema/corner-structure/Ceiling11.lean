import Ceiling11Checks0
import Ceiling11Checks1
import Ceiling11Checks2
import Ceiling11Checks3
import Ceiling11Checks4
import Ceiling11Prices
namespace DelacorteRadialBound.Pack.Ceiling11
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

theorem estimate (q : I ≃ S) :
    (siteScore q:ℤ) + ∑ i, premium i (q i) ≤ 1102254 :=
  plan.adjusted valid row col premium fit 1102254 total q (unpinned q)
theorem nonneg (q : I ≃ S) (i : I) : 0 ≤ premium i (q i) := by
  unfold premium;split <;> norm_num
theorem upper (q : I ≃ S) : siteScore q ≤ 1102254 := by
  have h := estimate q
  have p := sum_nonneg (s:=univ) (fun i _ => nonneg q i)
  omega
theorem original : OMA.S_oeis_a261177.a 11 ≤ 1102254 := by
  apply Finset.sup_le
  intro σ _
  exact upper ((σ.trans finProdFinEquiv).symm)
end DelacorteRadialBound.Pack.Ceiling11
#print axioms DelacorteRadialBound.Pack.Ceiling11.estimate
#print axioms DelacorteRadialBound.Pack.Ceiling11.upper
#print axioms DelacorteRadialBound.Pack.Ceiling11.original
