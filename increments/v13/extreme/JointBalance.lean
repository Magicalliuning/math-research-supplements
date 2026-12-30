import BallSteps
import RawCount
import GreedyHull

/-!
Eliminate all step inequalities by a product of closed unit balls. Only
the positive volume test and three simultaneous first moment equations
remain after choosing the parent map, unit root and unit-ball controls.
-/
open V13.Partition V13.Separation
noncomputable section
namespace V13.Orbit.Motion

variable {n : ℕ} {v X : Labels n → E} {p : Tree n} {R : E}

def anchorAt (X : Labels n → E) (R : E) := fun i => X i-R

def balance (X : Labels n → E) (R : E) :=
  let v := anchorAt X R
  0 < sumWeights v 0 ∧ sumWeightedCorners v 0 + (4 * sumWeights v 0) • R = 0

theorem balance_iff (root : X 0=R) : balance X R ↔
    Body (hull (anchorAt X R)) ∧ centroid (hull (anchorAt X R)) = -R := by
  let v := anchorAt X R
  have o : v 0 = 0 := by simp [v,anchorAt,root]
  change (0 < sumWeights v 0 ∧ sumWeightedCorners v 0+(4*sumWeights v 0) • R=0) ↔
    Body (hull v) ∧ centroid (hull v) = -R
  rw [← positive_iff o]
  refine and_congr_right fun pos => ?_
  have h := (positive_iff o).mp pos
  have mp : 0 < 4*sumWeights v 0 := by positivity
  rw [← detCenter_eq h o,detCenter,add_eq_zero_iff_eq_neg]
  constructor
  · intro e
    rw [e,smul_neg,inv_smul_smul₀ mp.ne']
  intro e
  have q := congrArg (fun x : E => (4*sumWeights v 0) • x) e
  simpa only [smul_inv_smul₀ mp.ne',smul_neg] using q

theorem steps_iff (w : Labels n → E) :
    weak w 0 p ↔ ∀ i, i ≠ 0 → canStep (spoke w (p i)) (spoke w i) := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [slack,show w (p i)-w i=spoke w (p i)-spoke w i by unfold spoke;abel,
    inner_sub_right,real_inner_self_eq_norm_sq,sub_nonneg,real_inner_comm,canStep]

theorem goodRoot (order : forward p) (body : Body (hull v)) (weak' : weak v 0 p) :
    spoke v 0 ≠ 0 := by
  have ok : V13.Separation.allowed (spoke v) 0 p := by
    intro i n
    rw [real_inner_comm]
    exact (steps_iff _).mp weak' _ n
  intro zero
  obtain ⟨u,nz⟩ := exists_ne (0:E)
  obtain ⟨i,hi⟩ := positiveSide body nz
  have le := radius (forwardRooted order) ok i
  rw [zero,norm_zero,norm_le_zero_iff] at le
  rw [le,inner_zero_right] at hi
  exact lt_irrefl _ hi

theorem normalizeRaw (order : forward p) (pass : rawPass v p) :
    ∃ (Y : Labels n → E) (A : E), ‖A‖=1 ∧ balance Y A ∧
      Y 0=A ∧ ∀ i, i ≠ 0 → canStep (Y (p i)) (Y i) := by
  obtain ⟨o,h,w⟩ := raw_iff.mp pass
  have np := norm_pos_iff.mpr (goodRoot order h w)
  let t := ‖spoke v 0‖⁻¹
  have tp : 0 < t := inv_pos.mpr np
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun x => t • x
      invFun := fun x => t⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ tp.ne' x
      right_inv := fun x => smul_inv_smul₀ tp.ne' x
      map_add' := smul_add _
      map_smul' := fun u x => smul_comm _ u x }
  let Y := fun i => t • spoke v i
  have eq : anchorAt Y (Y 0) = L ∘ v := by
    funext i
    change t • (v i-centroid (hull v))-t • (v 0-centroid (hull v)) = t • v i
    rw [← smul_sub,sub_sub_sub_cancel_right,o,sub_zero]
  refine ⟨Y,Y 0,?_,(balance_iff rfl).mpr ?_,rfl,fun i n => ?_⟩
  · change ‖t • spoke v 0‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    exact inv_mul_cancel₀ np.ne'
  · rw [eq]
    constructor
    · apply fullBody
      rw [linearHull]
      change (interior (L.toContinuousLinearEquiv.toHomeomorph '' hull v)).Nonempty
      rw [← Homeomorph.image_interior]
      exact h.full.image _
    rw [linearHull,linearCentroid h]
    change t • centroid (hull v) = -(t • (v 0-centroid (hull v)))
    rw [o,zero_sub,smul_neg,neg_neg]
  have e := (steps_iff _).mp w i n
  unfold canStep Y
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg t)

def controlled (p : Tree n) :=
  ∃ (R : E) (u : Labels n → E), ‖R‖=1 ∧ (∀ i, ‖u i‖ ≤ 1) ∧
    balance (generated p R u) R

theorem controls (order : forward p) : (∃ v, rawPass v p) ↔ controlled p := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨Y,A,unit,b,root,steps⟩ := normalizeRaw order h
    obtain ⟨u,le,hit⟩ := (generatesAll order).mp ⟨root,steps⟩
    exact ⟨A,u,unit,le,by rw [hit];exact b⟩
  rintro ⟨A,u,_,le,b⟩
  let Y := generated p A u
  obtain ⟨root,steps⟩ := (generatesAll (X:=Y) (R:=A) order).mpr ⟨u,le,rfl⟩
  obtain ⟨bd,g⟩ := (balance_iff root).mp b
  have same (i) : spoke (anchorAt Y A) i = Y i := by
    rw [spoke,g,anchorAt,sub_neg_eq_add,sub_add_cancel]
  refine ⟨anchorAt Y A,raw_iff.mpr ⟨by rw [anchorAt,root,sub_self],bd,(steps_iff _).mpr ?_⟩⟩
  intro i ne
  rw [same,same]
  exact steps i ne

theorem jointBalance (n : ℕ) :
    minimum ≤ n+1 ↔ ∃ p : Tree n, forward p ∧ controlled p := by
  rw [rawCount]
  constructor
  · rintro ⟨q,Y,f,w⟩
    exact ⟨q,f,(controls f).mp ⟨Y,w⟩⟩
  rintro ⟨q,f,w⟩
  obtain ⟨Y,pass⟩ := (controls f).mpr w
  exact ⟨q,Y,f,pass⟩

theorem joint13 : minimum ≤ 13 ↔ ∃ p : Tree 12, forward p ∧ controlled p :=
  jointBalance 12

end V13.Orbit.Motion

#print V13.Orbit.Motion.balance
#print V13.Orbit.Motion.controlled
#print axioms V13.Orbit.Motion.balance_iff
#print axioms V13.Orbit.Motion.normalizeRaw
#print axioms V13.Orbit.Motion.controls
#print axioms V13.Orbit.Motion.jointBalance
#print axioms V13.Orbit.Motion.joint13
