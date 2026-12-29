import BoxMoment
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem valid_top {k : ℕ} {V : Op} (hk : Valid k) (hv : ortho V) (e : Nine ≃ Idx) :
    Proj k (topProj V e k) := by
  rcases hk with hk|hk
  · exact Three.top_valid hv e hk
  exact top_valid hv e hk

theorem effect_peak {W U R : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (h : Sorted W U e s) {k : ℕ} (hk : Valid k) (hr : Effect k R) :
    (W * R).trace.re ≤ (W * topProj U e k).trace.re := by
  rw [trace_peak h,h.out,model_product,← e.sum_comp (fun i => s i * ((Uᴴ*R*U) i i).re)]
  let B := Uᴴ*R*U
  have hb := hr.pull h.un
  have hi := fun i : Nine => diag_bounds hb.pos hb.upper (e i)
  have he : B.trace.re = (k:ℝ) := by rw [show B.trace=(k:ℂ) from hb.tr,Complex.natCast_re]
  have ht : ∑ i, (B (e i) (e i)).re = k := by
    rw [← he]
    simp only [Matrix.trace,diag_apply,Complex.re_sum]
    exact e.sum_comp (fun i => (B i i).re)
  rcases hk with h3|h45
  · exact Three.peak_bound h3 (s ∘ e) (fun i => (B (e i) (e i)).re) h.sorted hi ht
  exact peak_bound h45 (s ∘ e) (fun i => (B (e i) (e i)).re) h.sorted hi ht

/-- This peak may change after extrapolation. It is not the effect R. -/
theorem select_peak {k : ℕ} (hk : Valid k) {R W : Op} (hr : Effect k R) (hw : W.IsHermitian) :
    ∃ Q : Op, Proj k Q ∧ W*Q=Q*W ∧ (W*R).trace.re ≤ (W*Q).trace.re := by
  obtain ⟨U,e,s,h⟩ := sorted_exists hw
  exact ⟨_,valid_top hk h.un e,comm_peak h _,effect_peak h hk hr⟩

theorem fixed_req {k : ℕ} {p : Par k} (g : Good p) {W Q U : Op} {e : Nine ≃ Idx}
    {s : Idx → ℝ} (hm : Best W Q) (he : Effect k Q) (h : Sorted (rowPT W) U e s)
    (ht : k*p.m ≤ (W*Q).trace.re) (hf : base p ≤ purity W ∧ fourth W ≤ high p (purity W)) :
    Req p (purity W) (s (e 0)) := by
  have hb : (2*(k*p.m)-1)^2 ≤ (2*(W*Q).trace.re-1)^2 := by
    exact (sq_le_sq₀ (by linarith only [g.level]) (by linarith only [g.level,ht])).mpr
       (by linarith only [ht])
  have hc := g.cap.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) g.cp))
  refine ⟨hf.1,trace_normal hm.1,fun q hq hl => ?_⟩
  have hu := upper_G hm.1 h (g.range.1.le.trans hf.1) hq hl
  exact (fixed_fourth hm he g.cp hc).trans (add_le_add hf.2 hu)

theorem req_box4 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : Best W Q) (he : Effect 5 Q) (h : Sorted (rowPT W) U e s)
    (ht : 178077/100000 ≤ (W*Q).trace.re) :
    Req R4 (purity W) (s (e 0)) := by
  have ht' : 5*R4.m ≤ (W*Q).trace.re := by norm_num [R4]; exact ht
  apply fixed_req good4 hm he h (by norm_num; exact ht')
  obtain ⟨V,f,v,hv⟩ := sorted_exists hm.1.1.1
  have hh := ht'.trans (effect_peak hv (Or.inr (Or.inr rfl)) he)
  rw [trace_peak hv] at hh
  rw [(sorted_totals hv).2.1,(sorted_totals hv).2.2]
  exact global_upper good4 (parts4 (wprop hm.1 hv) hh)

theorem req_box5 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : Best W Q) (he : Effect 4 Q) (h : Sorted (rowPT W) U e s)
    (ht : 317/200 ≤ (W*Q).trace.re) :
    Req R5 (purity W) (s (e 0)) := by
  have ht' : 4*R5.m ≤ (W*Q).trace.re := by norm_num [R5]; exact ht
  apply fixed_req good5 hm he h (by norm_num; exact ht')
  obtain ⟨V,f,v,hv⟩ := sorted_exists hm.1.1.1
  have hh := ht'.trans (effect_peak hv (Or.inr (Or.inl rfl)) he)
  rw [trace_peak hv] at hh
  rw [(sorted_totals hv).2.1,(sorted_totals hv).2.2]
  exact global_upper good5 (parts5 (wprop hm.1 hv) hh)

end
end Wave.Interval
#print axioms Wave.Interval.effect_peak
#print axioms Wave.Interval.select_peak
#print axioms Wave.Interval.fixed_req
#print axioms Wave.Interval.req_box4
#print axioms Wave.Interval.req_box5

