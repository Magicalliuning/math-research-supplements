import ContinuousTree
import RowMotion

/-! Continuity of the construction on the full closed cube, with no
generic-position or distinct-parent assumptions. -/
open Set Metric
noncomputable section
namespace V13.Orbit.Motion
variable {n : ℕ}

theorem cubeCompact (n : ℕ) : IsCompact {c : Controls n | bounded c} := by
  have cl : IsClosed {c : Controls n | bounded c} := by
    simp only [bounded,ofPred_forall,ofPred_and]
    exact isClosed_iInter fun i =>
      IsClosed.inter (isClosed_le continuous_const (by fun_prop))
        (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
          (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const))
  have big : IsCompact {c : Controls n | ∀ i, c i ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:E) 2} :=
    isCompact_pi_infinite fun _ => isCompact_Icc.prod (isCompact_closedBall _ _)
  refine big.of_isClosed_subset cl fun c h i => ⟨⟨(h i).1,(h i).2.1⟩,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact le_of_sq_le_sq ((squared (h i).2.2).trans (by norm_num)) (by norm_num)

theorem controlValue (i : Labels n) : Continuous (fun c : Controls n => controlsAt c i) := by
  induction i using Fin.cases with
  | zero => simpa only [controlsAt,Fin.cons_zero] using
      (continuous_const (X:=Controls n) (y:=((0,0):ℝ × E)))
  | succ j =>
    simp only [controlsAt,Fin.cons_succ]
    exact continuous_apply _

theorem ballContinuous : Continuous ballMap := by
  have h : Continuous (fun x : E => (2:ℝ)/(1+‖x‖^2)) :=
    continuous_const.div (by fun_prop) (by intro x;positivity)
  exact h.smul continuous_id

theorem pieceContinuous (i j : Labels n) : Continuous (piece i j) := by
  unfold piece
  exact continuous_finsetProd _ fun _ _ => by fun_prop

theorem blendContinuous {Y : Controls n → Labels n → E} (y : Continuous Y)
    (i : Labels n) (ni : i ≠ 0) (t : Controls n → ℝ) (cont : Continuous t) :
    Continuous (fun c => blend (Y c) i (t c)) := by
  have total : Continuous (fun c => totalPiece i (t c)) :=
    continuous_finsetSum _ fun j _ => (pieceContinuous i j).comp cont
  exact (total.inv₀ (fun c => (totalPiecePos ni (t c)).ne')).smul
    (continuous_finsetSum _ fun j _ =>
      ((pieceContinuous i j).comp cont).smul ((continuous_apply j).comp y))

theorem allStages (m : ℕ) : Continuous (fun c : Controls n => stage c m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    apply continuous_pi
    intro i
    by_cases e : i=0
    · simp only [e,atRoot];exact continuous_const
    have u := ballContinuous.comp (controlValue i).snd
    have b := blendContinuous ih i e (fun c => ((n+1:ℕ):ℝ)*(controlsAt c i).1)
      (continuous_const.mul (controlValue i).fst)
    simp only [stage,update,if_neg e,send]
    exact (u.inner (𝕜:=ℝ) b).smul u

theorem outputContinuous (n : ℕ) : Continuous (output (n:=n)) := allStages n

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.cubeCompact
#print axioms V13.Orbit.Motion.outputContinuous
