import Energy
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

def Proj (k : ℕ) (Q : Op) : Prop :=
  Q.IsHermitian ∧ Q*Q=Q ∧ Q.trace=k
def MaxPair (k : ℕ) (W Q : Op) : Prop :=
  Normal W ∧ Proj k Q ∧ ∀ A B : Op, Normal A → Proj k B →
    (A*B).trace.re ≤ (W*Q).trace.re

theorem proj_iff {Q : Op} {k : ℕ} :
    Proj k Q ↔ Q.IsHermitian ∧ Q*Q=Q ∧ Q.rank=k := by
  unfold Proj
  constructor
  · rintro ⟨hh,hp,ht⟩
    rw [trace_rank hh hp] at ht
    exact ⟨hh,hp,by exact_mod_cast ht⟩
  · rintro ⟨hh,hp,hr⟩
    exact ⟨hh,hp,by rw [trace_rank hh hp,hr]⟩
theorem bp_pos {Q : Op} (h : Q.PosSemidef) : BP Q :=
  ⟨h.isHermitian,fun _ _ => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg _)).1⟩

theorem bp_ball {W : Op} (h : BP W) :
    W ∈ Metric.closedBall (0:Op) W.trace.re := by
  have ht := (Complex.nonneg_iff.mp (marg_pos h).trace_nonneg).1
  rw [marg_trace] at ht
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff ht]
  intro i j
  exact (sq_le_sq₀ (norm_nonneg _) ht).mp ((bp_entry h i j).trans (purity_bound h))

theorem closed_h : IsClosed {W : Op | W.IsHermitian} := by
  change IsClosed {W : Op | Wᴴ=W}
  apply isClosed_eq _ continuous_id
  apply continuous_matrix
  intro i j
  simp only [conjTranspose_apply]
  fun_prop
theorem ctrace : Continuous fun A : Op => A.trace := by
  unfold Matrix.trace
  simp only [diag_apply]
  fun_prop
theorem closed_bp : IsClosed {W : Op | BP W} := by
  refine closed_h.inter (show IsClosed {W : Op | ∀ x y : Col, 0 ≤
    (star (tensorCol x y) ⬝ᵥ W *ᵥ tensorCol x y).re} from ?_)
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  apply isClosed_le continuous_const
  simp only [← trace_form]
  exact Complex.continuous_re.comp (ctrace.comp (continuous_id.mul continuous_const))

theorem compact_normal : IsCompact {W : Op | Normal W} := by
  apply (isCompact_closedBall (0:Op) 1).of_isClosed_subset
  · exact closed_bp.inter (isClosed_eq ctrace continuous_const)
  intro W hw
  change Normal W at hw
  simpa [hw.2] using bp_ball hw.1

theorem compact_proj (k : ℕ) : IsCompact {Q : Op | Proj k Q} := by
  apply (isCompact_closedBall (0:Op) k).of_isClosed_subset
  · exact closed_h.inter ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
       (isClosed_eq ctrace continuous_const))
  intro Q hq
  change Proj k Q at hq
  simpa [hq.2.2] using bp_ball (bp_pos (project_pos hq.1 hq.2.1))

theorem max_pair {k : ℕ} {W Q : Op} (hw : Normal W) (hq : Proj k Q) :
    ∃ A B : Op, MaxPair k A B ∧ (W*Q).trace.re ≤ (A*B).trace.re := by
  have h : Continuous fun p : Op × Op => (p.1*p.2).trace.re :=
    Complex.continuous_re.comp (ctrace.comp (continuous_fst.mul continuous_snd))
  obtain ⟨⟨A,B⟩,⟨ha,hb⟩,hm⟩ := (compact_normal.prod (compact_proj k)).exists_isMaxOn
    ⟨(W,Q),hw,hq⟩ h.continuousOn
  exact ⟨A,B,⟨ha,hb,fun X Y hx hy => hm (a:=(X,Y)) ⟨hx,hy⟩⟩,hm (a:=(W,Q)) ⟨hw,hq⟩⟩

end
end Wave.Witness

#print axioms Wave.Witness.max_pair
