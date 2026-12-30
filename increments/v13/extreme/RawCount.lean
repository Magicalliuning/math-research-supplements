import RankOrder
import LexCenter

/-!
A direct primal criterion on real labels. The equations use a finite
determinant sum, with a strictly positive denominator for full dimension.
Repeated and redundant positions are retained. There is no metric variable,
conditioning parameter, or prescribed face lattice.
-/
open Set V13.Partition
noncomputable section
namespace V13.Orbit.Motion

variable {n : ℕ} {v : Labels n → E} {p : Tree n}

theorem positive_iff (o : v 0 = 0) :
    0 < sumWeights v 0 ↔ Body (hull v) := by
  classical
  refine ⟨fun pos => ?_,fun body => sumWeightPositive body o⟩
  have non : Nonempty (Sel v 0) := by
    by_contra no
    let _ : IsEmpty (Sel v 0) := not_nonempty_iff.mp no
    simp [sumWeights] at pos
  obtain ⟨t⟩ := non
  have good := (select_iff t.val o).mp t.property
  have full := (spanFull (independent (by simp) good)).mpr t.val.property.2
  exact fullBody (full.mono (interior_mono (regionSub v t.val.val)))

def displacement (v : Labels n → E) (i : Labels n) :=
  (4 * sumWeights v 0) • v i - sumWeightedCorners v 0

def rawScore (v : Labels n → E) (i j : Labels n) :=
  inner ℝ (displacement v i) (v j-v i)

def rawPass (v : Labels n → E) (p : Tree n) :=
  v 0 = 0 ∧ 0 < sumWeights v 0 ∧ ∀ i, i ≠ 0 → 0 ≤ rawScore v i (p i)

theorem displacement_eq (o : v 0 = 0) (pos : 0 < sumWeights v 0) (i : Labels n) :
    displacement v i = (4 * sumWeights v 0) • spoke v i := by
  have h := (positive_iff o).mp pos
  rw [displacement,spoke,← detCenter_eq h o,detCenter,smul_sub,smul_inv_smul₀ (by positivity)]

theorem raw_iff :
    rawPass v p ↔ v 0 = 0 ∧ Body (hull v) ∧ weak v 0 p := by
  unfold rawPass weak
  refine and_congr_right fun o => ?_
  rw [← positive_iff o]
  refine and_congr_right fun h => forall_congr' fun i => forall_congr' fun _ => ?_
  have pos : 0 < 4*sumWeights v 0 := by positivity
  rw [rawScore,displacement_eq o h,real_inner_smul_left,slack]
  exact ⟨fun t => nonneg_of_mul_nonneg_right t pos,fun t => mul_nonneg pos.le t⟩

theorem realizeUncentered (b : box v 0) (pass : ¬excludes v 0 p) :
    ∃ w, rawPass w p := by
  obtain ⟨z,pos,ok⟩ := failMetric pass
  obtain ⟨L,eq⟩ := fullFactor pos
  have body := fullBox b
  have full : Body (hull (L ∘ v)) := by
    apply fullBody
    rw [linearHull]
    change (interior (L.toContinuousLinearEquiv.toHomeomorph '' hull v)).Nonempty
    rw [← Homeomorph.image_interior]
    exact body.full.image _
  refine ⟨_,raw_iff.mpr ⟨by rw [Function.comp_apply,b.1,map_zero],full,fun i ne => ?_⟩⟩
  rw [slack,spoke,linearHull,linearCentroid body,Function.comp_apply,Function.comp_apply,
    ← map_sub,← map_sub,show v (p i)-v i = -(v i-v (p i)) by abel,map_neg,inner_neg_right,eq]
  exact neg_nonneg.mpr (ok i ne)

theorem rawCount (n : ℕ) :
    minimum ≤ n+1 ↔ ∃ (p : Tree n) (v : Labels n → E), forward p ∧ rawPass v p := by
  constructor
  · intro le
    have hit := mt (forwardCount n).mpr (not_lt.mpr le)
    push Not at hit
    obtain ⟨q,ok,w,b,yes⟩ := hit
    obtain ⟨v,h⟩ := realizeUncentered b yes
    exact ⟨q,v,ok,h⟩
  rintro ⟨q,w,prev,ok⟩
  obtain ⟨_,body,steps⟩ := raw_iff.mp ok
  obtain ⟨m,le,h⟩ := trueCount body (forwardRooted prev) steps
  rw [Fintype.card_fin] at le
  exact (least.2 h).trans le

theorem raw13 :
    minimum ≤ 13 ↔ ∃ (p : Tree 12) (v : Labels 12 → E), forward p ∧ rawPass v p :=
  rawCount 12

end V13.Orbit.Motion
#print V13.Orbit.Motion.rawPass
#print axioms V13.Orbit.Motion.positive_iff
#print axioms V13.Orbit.Motion.raw_iff
#print axioms V13.Orbit.Motion.rawCount
#print axioms V13.Orbit.Motion.raw13
