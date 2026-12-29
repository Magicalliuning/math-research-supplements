import SplitG6
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Mom
open Wave.Witness
noncomputable section

theorem level60 {T L : ℝ} (h : Req R6 T L) : 810/1000 < L := by
  refine spectral_gap good6 h (by norm_num) (base R6) 1 0 ?_ h.lo h.hi le_rfl (Or.inl rfl) ?_ ?_ <;>
    norm_num [Cert,baseGap,R6,base]

def highCap (T : ℝ) :=
  let d := T-13/16
  3*(1/2:ℝ)^4 + 6*(1/2:ℝ)^2*d + 2*(408249/1000000:ℝ)*(434/1000*d-8/100*(1-T)) +
    1/2*d^2+4*(-1/8:ℝ)^4

theorem high_cap6 {T : ℝ} (hl : 902/1000 ≤ T) (hr : T ≤ 1) : high R6 T ≤ highCap T := by
  let d := T-13/16
  have hd : 8/100 ≤ d := by unfold d; linarith
  have hd0 : 0 ≤ d := by linarith
  have h : √d ≤ 434/1000-(1-T) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
    rw [Real.sq_sqrt hd0]
    unfold d
    linarith only [hr,sq_nonneg (1-T)]
  have h' : d*√d ≤ 434/1000*d-8/100*(1-T) := by
    linarith only [mul_le_mul_of_nonneg_left h hd0,
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr)]
  have e : base R6 = 13/16 := by norm_num [base,R6]
  rw [high,e,cost]
  dsimp only [highCap,R6,d] at h' ⊢
  push_cast
  linarith only [h']

theorem both_caps6 {T : ℝ} (hl : 902/1000 ≤ T) (hr : T ≤ 1) :
    high R6 T + max (hSmall T) (hLarge T) < 10/9*T^2-2*(1-T)^2 := by
  have ht := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have hc := high_cap6 hl hr
  unfold highCap at hc
  unfold hSmall hLarge
  rw [add_max,max_lt_iff]
  constructor <;> linarith only [hl,hr,ht,hc]

theorem level62 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : MaxPair 3 W Q) (h : Sorted (rowPT W) U e s)
    (ht : 3/2 ≤ (W*Q).trace.re) (hl : 902/1000 ≤ purity W) :
    826/1000 < s (e 0) := by
  by_contra! hu
  have hd := upper6_max hm ht
  have hreq := req6 hm h ht
  have hg := split_head (wprop (normal_pt hm.1) h) (level60 hreq) hu
  have he : purity W = p2 (s ∘ e) := (purity_pt W).symm.trans (sorted_totals h).2.1
  have hf : fourth (rowPT W) = p4 (s ∘ e) := (sorted_totals h).2.2
  have hq : fourth (rowPT W) ≤ max (hSmall (purity W)) (hLarge (purity W)) := by
    rw [hf,he,le_max_iff]
    exact hg
  have hc : 3 ≤ 4*(1:ℝ)*(2*(W*Q).trace.re-1)^2 := by nlinarith only [ht]
  have hn := max_fourth hm (by norm_num : (0:ℝ) ≤ 1) hc
  have hx := both_caps6 hl hreq.hi
  linarith only [hn,hd.2,hq,hx,le_max_right (1-purity W-1) 0]
end
end Wave.Mom
#print axioms Wave.Mom.level60
#print axioms Wave.Mom.level62
