import Weighted
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

variable {k : ℕ} {X Q : Op}

theorem paint_list (v : Picture) (u : List ℤ) (L : List Ink) :
    seeP X Q (mixPaint v u L) = seeP X Q v + cost u (L.map (measure X Q)) := by
  induction u generalizing L v with
  | nil => simp [cost,mixPaint]
  | cons r u ih =>
    cases L with
    | nil => simp [cost,mixPaint]
    | cons m L =>
      change seeP X Q (mixPaint (paint v r m) u L) = _
      rw [ih,paint_ok]
      simp [cost,add_assoc]
theorem ident_paint (h : Common k X Q) (v : Picture) (u : List ℤ) (c : ℤ) :
    seeP X Q (mixPaint v u (projList.map (fun f => project k (timesF c f)))) = seeP X Q v := by
  suffices hall : ∀ L : List Form, (∀ f ∈ L, valF X Q f=0) →
      ∀ (V : Picture) (w : List ℤ),
      seeP X Q (mixPaint V w (L.map (fun f => project k (timesF c f)))) = seeP X Q V from
    hall projList (proj_list_zero h) v u
  intro L
  induction L with
  | nil => intro _ V w; simp [mixPaint]
  | cons f L ih =>
    intro hf V w
    rw [List.forall_mem_cons] at hf
    cases w with
    | nil => simp [mixPaint]
    | cons r w =>
      change seeP X Q (mixPaint (paint V r (project k (timesF c f))) w
        (L.map (fun g => project k (timesF c g)))) = _
      rw [ih hf.2,paint_ok,project_ok h,val_times,hf.1]
      ring

theorem test_values (h : Common k X Q) (b : Z3) :
    ((fieldTests k (den k) (cut k) b).map (project k)).map (measure X Q) =
      (atRF (realGroup k X Q) (lift3 b)).map (fun t => 2*t) := by
  unfold atRF
  rw [← group_cast]
  simp only [List.map_map,Function.comp_def,project_ok h]
def samples (k : ℕ) := stencilTable k (den k) (cut k) (cash k)
theorem node_val (h : Common k X Q) (u : WeightsZ) (b : Z3) :
    seeP X Q (nodePic u (rawStencils k (den k) (cut k) (cash k) b)) =
    2*valueAt k X Q u (lift3 b) := by
  simp only [nodePic,rawStencils]
  rw [paint_list,ident_paint h,paint_ok,project_ok h,val_times,normWeight_cast,
    test_values h,scale_cost,see_black,Int.cast_one]
  change 0+1*(2*(normR k (lift3 b)*valF X Q (target k)))+_ = _
  rw [valueAt]
  ring

end
end Wave.SOS

#print axioms Wave.SOS.node_val
