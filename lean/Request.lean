import Parts
import Levels
import DefectCap
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

open Wave.Mom

theorem upper_G {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ} (hw : Normal W)
    (h : Sorted (rowPT W) U e s) (ht : 1/2 ≤ purity W) {q : ℝ}
    (hq : 1/2 ≤ q) (hl : s (e 0) ≤ q) :
    fourth (rowPT W) ≤ q^4+(purity W-q^2)^2 := by
  have he : purity W = p2 (s ∘ e) := (purity_pt W).symm.trans (sorted_totals h).2.1
  have hf : fourth (rowPT W) = p4 (s ∘ e) := (sorted_totals h).2.2
  rw [he,hf]
  rw [he] at ht
  exact global_G (n:=8) _ h.sorted (fun i => sorted_floor (normal_pt hw) h _) ht hq hl

theorem req_max {k : ℕ} {p : Par k} (g : Good p) {W Q U : Op} {e : Nine ≃ Idx}
    {s : Idx → ℝ} (hm : MaxPair k W Q) (h : Sorted (rowPT W) U e s)
    (ht : k*p.m ≤ (W*Q).trace.re) (hf : base p ≤ purity W ∧ fourth W ≤ high p (purity W)) :
    Req p (purity W) (s (e 0)) := by
  have he : (2*(k*p.m)-1)^2 ≤ (2*(W*Q).trace.re-1)^2 := by
    exact (sq_le_sq₀ (by linarith only [g.level]) (by linarith only [g.level,ht])).mpr
       (by linarith only [ht])
  have hc := g.cap.trans (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) g.cp))
  refine ⟨hf.1,trace_normal hm.1,fun q hq hl => ?_⟩
  have hu := upper_G hm.1 h (g.range.1.le.trans hf.1) hq hl
  exact (max_fourth hm g.cp hc).trans (add_le_add hf.2 hu)

theorem req4 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : MaxPair 5 W Q) (h : Sorted (rowPT W) U e s)
    (ht : 178077/100000 ≤ (W*Q).trace.re) :
    Req R4 (purity W) (s (e 0)) := by
  have ht' : 5*R4.m ≤ (W*Q).trace.re := by norm_num [R4]; exact ht
  apply req_max good4 hm h (by norm_num; exact ht')
  obtain ⟨V,f,v,hv⟩ := sorted_exists hm.1.1.1
  have hh := ht'.trans (peak_max hv (Or.inr rfl) hm.2.1)
  rw [trace_peak hv] at hh
  rw [(sorted_totals hv).2.1,(sorted_totals hv).2.2]
  exact global_upper good4 (parts4 (wprop hm.1 hv) hh)

theorem req5 {W Q U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hm : MaxPair 4 W Q) (h : Sorted (rowPT W) U e s)
    (ht : 317/200 ≤ (W*Q).trace.re) :
    Req R5 (purity W) (s (e 0)) := by
  have ht' : 4*R5.m ≤ (W*Q).trace.re := by norm_num [R5]; exact ht
  apply req_max good5 hm h (by norm_num; exact ht')
  obtain ⟨V,f,v,hv⟩ := sorted_exists hm.1.1.1
  have hh := ht'.trans (peak_max hv (Or.inl rfl) hm.2.1)
  rw [trace_peak hv] at hh
  rw [(sorted_totals hv).2.1,(sorted_totals hv).2.2]
  exact global_upper good5 (parts5 (wprop hm.1 hv) hh)

end
end Wave.Witness

#print axioms Wave.Witness.req4
#print axioms Wave.Witness.req5
