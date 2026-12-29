import BoxPeaks
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

/-- The original R6 uses 3/2. An effect only yields the lower
    threshold 149999/100000, even in the fourth moment argument. -/
def B6 : Par 3 := ⟨149999/300000,-49999/400000,408249/1000000,1/2,1⟩
theorem goodB6 : Good B6 := by
  constructor <;> norm_num [base,B6]
  exact moment3

structure BoxSplit6 (x : Fin 3 → ℝ) (r s : ℝ) (z : Fin 4 → ℝ) (T F : ℝ) : Prop where
  top : 3 * B6.m ≤ ∑ i,x i
  low : ∀ i, z i ∈ Set.Icc (-1/2:ℝ) (1/2)
  middle : 0 ≤ r ∧ r ≤ 1/2
  second : 0 ≤ s ∧ s ≤ 1/2
  tr : (∑ i,x i) + r + s + (∑ i,z i) = 1
  two : T = p2 x + r^2 + s^2 + p2 z
  four : F = p4 x + r^4 + s^4 + p4 z
  maxT : T ≤ 1

theorem boxGlobal6 {x : Fin 3 → ℝ} {r s : ℝ} {z : Fin 4 → ℝ} {T F : ℝ}
    (h : BoxSplit6 x r s z T F) : base B6 ≤ T ∧ F ≤ Wave.Mom.high B6 T := by
  have g := goodB6
  have hm : s^4 ≤ 6*B6.m^2*s^2 := by
    have hl : s^2 ≤ 1/4 := by nlinarith only [h.second.1,h.second.2]
    rw [show s^4=s^2*s^2 by ring]
    exact mul_le_mul_of_nonneg_right (hl.trans (by norm_num [B6])) (sq_nonneg _)
  let u := (∑ i,x i)/(↑(3:ℕ):ℝ)
  let V := p2 (center x u)
  let v := p2 x-(↑(3:ℕ):ℝ)*B6.m^2
  have hu : B6.m ≤ u := (le_div_iff₀ g.card).mpr (by rw [mul_comm]; exact h.top)
  have hs : (∑ i,x i)=(↑(3:ℕ):ℝ)*u := by rw [show u = (∑ i,x i)/(↑(3:ℕ):ℝ) from rfl,mul_div_cancel₀ _ g.card.ne']
  have hv : v = V+(↑(3:ℕ):ℝ)*(u^2-B6.m^2) := by
    unfold v V
    rw [center_two,hs]
    ring
  have hV : 0 ≤ V := p2_nn _
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact add_nonneg hV (mul_nonneg g.card.le
      (sub_nonneg.mpr ((sq_le_sq₀ g.mp (g.mp.trans hu)).mpr hu)))
  have htail := tail_cost g r z h.middle h.low (by linarith only [h.tr,h.top,h.middle.1,h.second.1,show 3*B6.m+4*B6.y=1 by norm_num [B6]])
  have hcost : T-base B6-v = r^2+s^2+p2 z-4*B6.y^2 := by rw [h.two,base]; unfold v; ring
  have hd : v ≤ T-base B6 := by linarith only [hcost,htail.1,sq_nonneg s]
  have hVv : V ≤ v := by
    rw [hv]
    exact le_add_of_nonneg_right (mul_nonneg g.card.le
      (sub_nonneg.mpr ((sq_le_sq₀ g.mp (g.mp.trans hu)).mpr hu)))
  have ht : V ≤ 1-base B6 := by linarith only [hVv,hd,h.maxT]
  have hs0 := (upper_at_mean g.fourth g.card (g.mp.trans hu) hs g.ap g.third).trans
    (cap_cost g hu hV hv ht)
  have hc := extend_cost g hv0 hd
  rw [hcost] at hc
  refine ⟨by linarith only [hv0,hd],?_⟩
  rw [Wave.Mom.high,h.four]
  linarith only [hs0,hc,htail.2,hm]


theorem boxParts6 {w : Spec} (h : Wprop w) (ht : 3*B6.m ≤ partialS 3 w) :
    BoxSplit6 (heads6 w) (w 3) (w 4) (tails w) (p2 w) (p4 w) := by
  refine ⟨?_,tails_bound h,⟨h.half.trans (h.sorted (by decide)),tail_hi h.sorted h.pure _ (by decide)⟩,
    ⟨h.half,tail_hi h.sorted h.pure _ (by decide)⟩,?_,?_,?_,h.pure⟩
  · simp only [partialS,Nine,Fin.sum_univ_succ] at ht
    norm_num [picked] at ht
    simpa [heads6,Fin.sum_univ_succ,add_assoc] using ht
  · have tr := h.tr
    simpa [heads6,tails,Nine,Fin.sum_univ_succ,add_assoc] using tr
  · simp [p2,heads6,tails,Fin.sum_univ_succ,add_assoc]
  · simp [p4,heads6,tails,Fin.sum_univ_succ,add_assoc]

theorem upper_box6 {W Q : Op} (hm : Best W Q) (he : Effect 3 Q) (ht : 149999/100000 ≤ (W*Q).trace.re) :
    base B6 ≤ purity W ∧ fourth W ≤ Wave.Mom.high B6 (purity W) := by
  obtain ⟨V,f,v,hv⟩ := sorted_exists hm.1.1.1
  have hh := ht.trans (effect_peak hv (Or.inl rfl) he)
  rw [trace_peak hv] at hh
  rw [(sorted_totals hv).2.1,(sorted_totals hv).2.2]
  exact boxGlobal6 (boxParts6 (wprop hm.1 hv) (by norm_num [B6]; exact hh))

theorem req_box6 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : Best W Q) (he : Effect 3 Q) (h : Sorted (rowPT W) U e s)
    (ht : 149999/100000 ≤ (W*Q).trace.re) : Req B6 (purity W) (s (e 0)) :=
  fixed_req goodB6 hm he h (by norm_num [B6]; exact ht) (upper_box6 hm he ht)

end
end Wave.Interval
#print axioms Wave.Interval.goodB6
#print axioms Wave.Interval.boxGlobal6
#print axioms Wave.Interval.req_box6

