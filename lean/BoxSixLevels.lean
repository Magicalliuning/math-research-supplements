import BoxSix
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem levelB60 {T L : ℝ} (h : Req B6 T L) : 810/1000 < L := by
  refine spectral_gap goodB6 h (by norm_num) (base B6) 1 0 ?_ h.lo h.hi le_rfl (Or.inl rfl) ?_ ?_ <;>
    norm_num [Cert,baseGap,B6,base]

def major6 (T : ℝ) :=
  let d := T-base B6
  3*B6.m^4 + 6*B6.m^2*d +
    4*B6.m*B6.a*(434/1000*d-8/100*(1-T)) + B6.b*d^2+4*B6.y^4

theorem major_le6 {T : ℝ} (hl : 902/1000 ≤ T) (hr : T ≤ 1) : Wave.Mom.high B6 T ≤ major6 T := by
  let d := T-base B6
  have hd : 8/100 ≤ d := by
    unfold d
    norm_num [base,B6]
    linarith only [hl]
  have hd0 : 0 ≤ d := by linarith only [hd]
  have h : √d ≤ 434/1000-(1-T) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
    rw [Real.sq_sqrt hd0]
    unfold d
    norm_num [base,B6]
    linarith only [hr,sq_nonneg (1-T)]
  have h' : d*√d ≤ 434/1000*d-8/100*(1-T) := by
    linarith only [mul_le_mul_of_nonneg_left h hd0,
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr)]
  rw [Wave.Mom.high,Wave.Mom.cost]
  dsimp only [major6,d] at h' ⊢
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h'
    (show 0≤4*B6.m*B6.a by norm_num [B6])]

theorem capped6 {T : ℝ} (hl : 902/1000 ≤ T) (hr : T ≤ 1) :
    Wave.Mom.high B6 T + max (hSmall T) (hLarge T) < 10/9*T^2-2*(1-T)^2 := by
  have ht := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have hc := major_le6 hl hr
  unfold major6 at hc
  unfold hSmall hLarge
  rw [add_max,max_lt_iff]
  norm_num [base,B6] at hc ⊢
  constructor <;> linarith only [hl,hr,ht,hc]

theorem levelB62 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : Best W Q) (hr : Effect 3 Q) (h : Sorted (rowPT W) U e s)
    (ht : 149999/100000 ≤ (W*Q).trace.re) (hl : 902/1000 ≤ purity W) :
    826/1000 < s (e 0) := by
  by_contra! hu
  have hd := upper_box6 hm hr ht
  have hreq := req_box6 hm hr h ht
  have hg := split_head (wprop (normal_pt hm.1) h) (levelB60 hreq) hu
  have he : purity W = p2 (s ∘ e) := (purity_pt W).symm.trans (sorted_totals h).2.1
  have hf : fourth (rowPT W) = p4 (s ∘ e) := (sorted_totals h).2.2
  have hq : fourth (rowPT W) ≤ max (hSmall (purity W)) (hLarge (purity W)) := by
    rw [hf,he,le_max_iff]
    exact hg
  have hc : 3 ≤ 4*(1:ℝ)*(2*(W*Q).trace.re-1)^2 := by nlinarith only [ht]
  have hn := fixed_fourth hm hr (by norm_num : (0:ℝ) ≤ 1) hc
  have hx := capped6 hl hreq.hi
  linarith only [hn,hd.2,hq,hx,le_max_right (1-purity W-1) 0]

end
end Wave.Interval
#print axioms Wave.Interval.levelB60
#print axioms Wave.Interval.capped6
#print axioms Wave.Interval.levelB62

