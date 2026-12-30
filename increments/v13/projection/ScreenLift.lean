import ScreenCell
import Anchor

/-!
A test on a finite projected list that bounds the actual volume
centroid of every full-dimensional lift, independent of its heights.
-/
open V13.Partition V13.Orbit Set
open scoped Classical
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r : ι}
  {x y : Form} {u : ι → Plan} {b : ℝ}

theorem determinantBound (h : Body (hull v)) (o : v r=0)
    (good : proper (projected x y v)) (ok : tested (projected x y v) u b) :
    4*sumWeights v r * b ≤ x (sumWeightedCorners v r) := by
  have sum : 0 ≤ ∑ t : Cell v r, |signedWeight v t.val| *
      (∑ i, ∑ j, piece (projected x y v) u b (nodes t) i j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun j _ => sumAtPair h o good ok i j
  simp_rw [atCell o good,mul_left_comm _ (2:ℝ),mul_sub,mul_comm (4:ℝ) b,← mul_assoc _ b,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at sum
  rw [sumWeightedCorners,map_sum]
  simp only [map_smul,smul_eq_mul]
  unfold sumWeights
  linarith only [sum]

theorem atOrigin (h : Body (hull v)) (o : v r=0)
    (good : proper (projected x y v)) (ok : tested (projected x y v) u b) :
    b ≤ x (centroid (hull v)) := by
  have p := sumWeightPositive h o
  rw [← detCenter_eq h o,detCenter,map_smul,smul_eq_mul,inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_comm b]
  exact determinantBound h o good ok

def footprint (x y : Form) (v : ι → E) (r : ι) :=
  projected x y (fun i => v i-v r)

theorem allHeights (h : Body (hull v)) (r : ι)
    (good : proper (footprint x y v r)) (ok : tested (footprint x y v r) u b) :
    x (v r)+b ≤ x (centroid (hull v)) := by
  let z := -v r
  let w := fun i => z+v i
  have full : Body (hull w) := by
    apply fullBody
    unfold w
    rw [shiftHull]
    change (interior ((Homeomorph.addLeft z) '' hull v)).Nonempty
    rw [← Homeomorph.image_interior]
    exact h.full.image _
  have zero : w r=0 := neg_add_cancel _
  have e : footprint x y v r = projected x y w := by
    unfold footprint
    simp only [sub_eq_neg_add]
    rfl
  rw [e] at good ok
  have low := atOrigin full zero good ok
  unfold w z at low
  rw [shiftHull,shiftCenter h,map_add,map_neg] at low
  linarith only [low]

theorem rejectCenter (h : Body (hull v)) (r : ι)
    (good : proper (footprint x y v r)) (ok : tested (footprint x y v r) u b)
    (gt : -b < x (v r-centroid (hull v))) : False := by
  rw [map_sub] at gt
  linarith only [gt,allHeights h r good ok]

end V13.Screen
#print V13.Screen.proper
#print V13.Screen.tested
#check V13.Screen.allHeights
#print axioms V13.Screen.determinantBound
#print axioms V13.Screen.atOrigin
#print axioms V13.Screen.allHeights
#print axioms V13.Screen.rejectCenter
