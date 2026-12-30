import BoxSixLevels
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem hitsB6 {T L : ℝ} (h : Req B6 T L) (hm : 902/1000 ≤ T → 826/1000 < L) (hl : L < 1) :
    ∃ B ∈ sectors6, window 3 B T L := by
  have hf := levelB60 h
  rcases le_total L (820/1000) with e|e
  · have h1 : T ≤ 902/1000 := le_of_not_gt fun g => by linarith only [hm g.le,e]
    refine ⟨band61,by decide,?_⟩
    norm_num [window,band61,den,stepP]
    exact ⟨by linarith only [hf],by linarith only [e],by linarith only [h1]⟩
  rcases le_total L (826/1000) with f|f
  · have h1 : T ≤ 902/1000 := le_of_not_gt fun g => by linarith only [hm g.le,f]
    refine ⟨band62,by decide,?_⟩
    norm_num [window,band62,den,stepP]
    exact ⟨by linarith only [e],by linarith only [f],by linarith only [h1]⟩
  rcases le_total L (900/1000) with g|g
  · refine ⟨band63,by decide,?_⟩
    norm_num [window,band63,den,stepP]
    exact ⟨by linarith only [f],by linarith only [g],by linarith only [h.hi]⟩
  · refine ⟨band64,by decide,?_⟩
    norm_num [window,band64,den,stepP]
    exact ⟨by linarith only [g],by linarith only [hl],by linarith only [h.hi]⟩

def Windows (k : ℕ) (bs : List Band) : Prop :=
  ∀ {W R U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ},
    Best W R → Effect k R → Sorted (rowPT W) U e s →
    price k < (W*R).trace.re → s (e 0)<1 →
    ∃ B ∈ bs, window k B (purity W) (s (e 0))

theorem windows4 : Windows 5 sectors4 := by
  intro W R U e s h hr hs hu hl
  exact hits4 (req_box4 h hr hs (by norm_num [price,cash] at hu; exact hu.le)) hl

theorem windows5 : Windows 4 sectors5 := by
  intro W R U e s h hr hs hu hl
  exact hits5 (req_box5 h hr hs (by norm_num [price,cash] at hu; exact hu.le)) hl

theorem windows6 : Windows 3 sectors6 := by
  intro W R U e s h hr hs hu hl
  have hq : 149999/100000 ≤ (W*R).trace.re := by norm_num [price,cash] at hu; exact hu.le
  exact hitsB6 (req_box6 h hr hs hq) (levelB62 h hr hs hq) hl

end
end Wave.Interval
#print axioms Wave.Interval.windows4
#print axioms Wave.Interval.windows5
#print axioms Wave.Interval.windows6

