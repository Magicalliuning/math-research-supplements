import LevelSix
import BandSix
import Rigid
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Edge Wave.Witness Wave.Mom Wave.SOS
noncomputable section

theorem pure_upper6 : PureUpper 3 2 := by
  apply upper_from (by norm_num)
  norm_num
  exact Weights.s6 (by norm_num) le_rfl

theorem hits6 {T L : ℝ} (h : Req R6 T L) (hm : 902/1000 ≤ T → 826/1000 < L) (hl : L < 1) :
    ∃ B ∈ sectors6, window 3 B T L := by
  have hf := level60 h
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

theorem pure_max6 (h : Complete 3 sectors6) {W Q : Op}
    (hm : MaxPair 3 W Q) (ht : 3/2 ≤ (W*Q).trace.re) : PureDual W := by
  obtain ⟨_,_,_,P,_,hm',hc,_,he⟩ := Three.sort_pair rfl hm
  obtain ⟨U,e,s,hs⟩ := sorted_exists (normal_pt hm.1).1.1
  have hh := ht.trans he
  have hy : price 3 < (W*P).trace.re := by norm_num [price,cash]; linarith only [hh]
  obtain ⟨A,B,a,ha,hb,heq,hd⟩ := standardize hm' hc hs hy
  apply pure_at_one hm.1 hs
  by_contra! hl
  have H := hits6 (req6 hm' hs hh) (level62 hm' hs hh) hl
  have hu : 1+(2:ℝ)⁻¹ ≤ (A*B).trace.re := by rw [heq]; linarith only [hh]
  exact forbid_equal h (by decide +kernel) pure_upper6 ha hb hu hl (by rw [hd]; exact H)

theorem support_of_pure6 {W Q : Op} (h : PureDual W) (hq : Proj 3 Q) :
    (W*Q).trace.re ≤ 3/2 := by
  obtain ⟨v,hv,rfl⟩ := h
  have ht : Q.trace.re = 3 := by rw [hq.2.2]; norm_num
  have he : ScalarBound 3 2 := Weights.s6 (by norm_num) le_rfl
  have hu := bound_projection hq.1 hq.2.1 ht (by norm_num : (0:ℝ) ≤ 2) he v
  rw [pt_bilinear,trace_mul_comm,trace_form]
  rw [hv,Complex.one_re] at hu
  linarith only [hu]

/-- A second proof of the rank-six threshold using the same general separation
    principle as ranks four and five. The exterior-cube proof is independent. -/
theorem sos_sound6 (h : Complete 3 sectors6) : AllSep 6 2 := by
  apply duality (m:=3) (by decide) (by norm_num)
  intro W Q hw hh hi hr
  have hq : Proj 3 Q := proj_iff.mpr ⟨hh,hi,hr⟩
  obtain ⟨A,B,hm,he⟩ := max_pair hw hq
  by_contra! hy
  have ht : 3/2 ≤ (A*B).trace.re := by linarith only [hy,he]
  linarith only [hy,he,support_of_pure6 (pure_max6 h hm ht) hm.2.1]

theorem rigid_sound6 (h : Complete 3 sectors6) : Rigid 3 2 := by
  intro W Q hw hq ht
  have hm : MaxPair 3 W Q := extremal_pair (by decide) (by norm_num) (sos_sound6 h) hw hq ht
  exact pure_max6 h hm (by linarith only [ht])
end
end Wave
#print axioms Wave.pure_max6
#print axioms Wave.sos_sound6
#print axioms Wave.rigid_sound6
