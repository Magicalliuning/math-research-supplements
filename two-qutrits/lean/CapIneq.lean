import CoreCap
import PairMean
import MinorPos
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

variable {X Q : Op} {k : ℕ}
theorem axis_zero (x y : Shape) : axis 0 x y=0 := by simp [axis]
theorem job_pos (h : BP X) (Q : Op) (p : Job) : 0 ≤ valF X Q (jobF p) := by
  rw [jobF,pairF_cast]
  exact mixed_pos _ h.1 (bp_plane h 0) (axis_zero _ _) (axis_zero _ _) _
theorem test_pos (h : BP X) (Q : Op) (k : ℕ) (b : Z3) :
    ∀ f ∈ tests k b, 0 ≤ valF X Q f := by
  intro f hf
  simp only [tests,List.mem_append] at hf
  rcases hf with (hf|hf)|hf
  · exact loss_pos h _ hf
  · exact minor_list Q b h _ hf
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
    exact job_pos h _ _
theorem atWeight_pos (y : List ℤ) (i : ℕ) : 0 ≤ (atWeight y i:ℝ) := by
  unfold atWeight absZ
  positivity

def capMatrix (k : ℕ) (B : Band) (r : CapRow) :=
  capProgram k (den k) (stepP k) (cash k) radius B.lo B.hi B.purityMax r.b r.r r.u r.y
def capVote (k : ℕ) (B : Band) (r : CapRow) :=
  checkCap k (den k) (stepP k) (cash k) radius B.lo B.hi B.purityMax r.b r.r r.u r.y
theorem cap_neg (h : Common k X Q) (hb : BP X) (hq : X*Q=Q*X) {B : Band}
    (hp : (stepP k:ℝ)*purity X ≤ B.purityMax) (r : CapRow)
    (he : 0 ≤ corrected k B (rowPT X) r) : valF X Q (capMatrix k B r) < 0 := by
  have hid : ∀ f ∈ projList ++ commList, valF X Q f=0 := by
    intro f hf
    rcases List.mem_append.mp hf with e|e
    · exact proj_list_zero h _ e
    · exact comm_list_zero hq _ e
  have hl : 0 ≤ valF X Q (combo ((r.y.drop 2).map absZ) (tests k r.b)) :=
    combo_pos _ (test_pos hb _ k _)
  have ht : 0 ≤ valF X Q (baseF B.purityMax ++ timesF (-(stepP k)) (traceF false)) := by
    rw [val_append,val_base,val_times,val_trace,if_neg (by decide),Int.cast_neg,neg_mul]
    exact sub_nonneg.mpr hp
  have hg : 0 ≤ valF X Q (capG k B r) := by
    rw [capG_ok]
    exact mul_nonneg radius_pos.le he
  change valF X Q (timesF radius (target k ++ combo r.u (projList++commList) ++
    timesF (-(atWeight r.y 0)) (baseF B.purityMax ++ timesF (-(stepP k)) (traceF false)) ++
    timesF (-1) (combo ((r.y.drop 2).map absZ) (tests k r.b))) ++ timesF (-(atWeight r.y 1)) (capG k B r)) < 0
  rw [val_append,val_times,val_append,val_append,val_append,combo_zero _ hid,
     val_times,val_times,val_times,Int.cast_neg,Int.cast_neg,Int.cast_one,Int.cast_neg]
  have h1 := mul_nonneg (atWeight_pos r.y 1) hg
  have h0 := mul_nonneg (atWeight_pos r.y 0) ht
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg radius_pos
    (by linarith only [h0,hl,val_target h])) (by linarith only [h1])
theorem caps_ok {B : Band} {D : List CapRow} (hc : D.all (capVote k B)) : Excludes k B D := by
  intro X Q h hb hq hp r hr he
  have ok : test (item (brew k (capMatrix k B r))) := List.all_eq_true.mp hc r hr
  have hn : 0 ≤ seeP X Q (brew k (capMatrix k B r)) := test_ok _ _ ok
  rw [brew_ok h] at hn
  linarith only [cap_neg h hb hq hp r he,hn]

end
end Wave.SOS

#print axioms Wave.SOS.caps_ok
