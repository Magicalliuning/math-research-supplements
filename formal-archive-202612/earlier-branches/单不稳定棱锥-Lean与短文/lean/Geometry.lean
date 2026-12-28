import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Pyramid
open Real

def block (x y a b : ℝ) := x*(a-x) + y*(b-y)

theorem farthest_base (x y a b : ℝ)
    (hle : a^2+b^2 ≤ x^2+y^2) (hneq : a ≠ x ∨ b ≠ y) :
    block x y a b < 0 := by
  unfold block
  rcases hneq with h|h
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),sq_nonneg (b-y)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),sq_nonneg (a-x)]

/-- x,y are the components of v-s, s,t of the projected centroid
relative to the base centroid. Input is containment of -v/2 in the disk. -/
theorem apex_escape (x y s t h : ℝ) (hh : 0 < h)
    (hdisk : ((x+3*s)/2)^2+((y+3*t)/2)^2 ≤ x^2+y^2) :
    block x y (3*s) (3*t) - h^2/4 < 0 := by
  unfold block
  nlinarith only [hdisk,sq_nonneg (x-3*s),sq_nonneg (y-3*t),sq_pos_of_pos hh]

/-- First moment along one direction for a triangle fan from a
minimum vertex. The third field of each entry is the other endpoint. -/
def fanMoment (m : ℝ) (v : List (ℝ × ℝ × ℝ)) :=
  (v.map fun t => t.1 * (m + t.2.1 + t.2.2)).sum
theorem fan_support (m M : ℝ) (v : List (ℝ × ℝ × ℝ))
    (hv : ∀ t ∈ v, 0 ≤ t.1 ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M) :
    fanMoment m v ≤ (v.map Prod.fst).sum * (m+2*M) := by
  induction v with
  | nil => simp [fanMoment]
  | cons t v ih =>
    have a := ih (fun u hu => hv u (by simp [hu]))
    obtain ⟨ht,hx,hy⟩ := hv t (by simp)
    have b := mul_le_mul_of_nonneg_left (show m + t.2.1 + t.2.2 ≤ m+2*M by linarith) ht
    unfold fanMoment at *
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add b a

theorem support_half (m M u : ℝ) (v : List (ℝ × ℝ × ℝ))
    (hv : ∀ t ∈ v, 0 ≤ t.1 ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M)
    (ha : 0 < (v.map Prod.fst).sum) (hc : fanMoment m v = 0)
    (hu : m ≤ u) : -u/2 ≤ M := by
  have he := fan_support m M v hv
  rw [hc] at he
  have h : 0 ≤ m+2*M := nonneg_of_mul_nonneg_right he ha
  linarith

theorem endpoint_bound (g b : ℝ) (v : List (ℝ × ℝ × ℝ))
    (hv : ∀ t ∈ v, 0 ≤ t.1 ∧ t.2.1 ≤ b ∧ t.2.2 ≤ b)
    (ha : 0 < (v.map Prod.fst).sum)
    (hc : fanMoment (-1) v = (v.map Prod.fst).sum * (3*g))
    (h : 0 < 3*g+b) : 1/3 < b := by
  have he := fan_support (-1) b v hv
  rw [hc] at he
  have hs := le_of_mul_le_mul_left he ha
  linarith

theorem reflected_fixed {ι : Type} (U : ι → Prop) (mirrorOp : ι → ι)
    (root : ι) (hr : U root) (hu : ∀ i, U i → i = root)
    (hm : ∀ i, U i → U (mirrorOp i)) : mirrorOp root = root := hu _ (hm _ hr)

theorem axis_order (a g x h : ℝ) (hc : 3*g+a=0) (hh : 0 < h)
    (hblock : h^2/4 ≤ a*(x-a)) :
    (g < 0 ∧ 0 < a ∧ a < x) ∨ (x < a ∧ a < 0 ∧ 0 < g) := by
  have hp : 0 < a*(x-a) := lt_of_lt_of_le (by positivity) hblock
  rcases mul_pos_iff.mp hp with ⟨ha,hx⟩|⟨ha,hx⟩
  · left; constructor <;> [linarith; exact ⟨ha,by linarith⟩]
  · right; exact ⟨by linarith,ha,by linarith⟩

/-- A nonzero blocked direction written in the cone of the two rim edges. -/
theorem rim_neighbor (D L R s t : ℝ)
    (hn : 0 ≤ D) (he : D = s*L + t*R) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hne : 0 < s+t) : 0 ≤ L ∨ 0 ≤ R := by
  by_contra! h
  rcases lt_or_eq_of_le hs with hs|hs
  · linarith [mul_neg_of_pos_of_neg hs h.1, mul_nonpos_of_nonneg_of_nonpos ht h.2.le]
  · have ht' : 0 < t := by linarith
    rw [← hs, zero_mul, zero_add] at he
    linarith [mul_neg_of_pos_of_neg ht' h.2]

theorem no_reversal (x y a b : ℝ) (hne : a ≠ x ∨ b ≠ y)
    (h : 0 ≤ block x y a b) : block a b x y < 0 := by
  unfold block at *
  rcases hne with h'|h'
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h'),sq_nonneg (b-y)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h'),sq_nonneg (a-x)]

theorem force_chain (X Y : ℕ → ℝ) (k : ℕ)
    (hY : 0 < Y k) (hclose : X (k+1)=X k ∧ Y (k+1) = -Y k)
    (hord : ∀ i, i < k → X i < X (i+1))
    (hblocked : ∀ i, i < k →
       0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) ∨
       0 ≤ block (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2))) :
    ∀ i, i < k → 0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) := by
  have rev : ∀ i, i ≤ k → block (X i) (Y i) (X (i+1)) (Y (i+1)) < 0 := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hclose.1,hclose.2]
      unfold block
      nlinarith [sq_pos_of_pos hY]
    | of_succ i hi ih =>
      have b := (hblocked i hi).resolve_right (not_le.mpr ih)
      exact no_reversal _ _ _ _ (Or.inl (ne_of_lt (hord i hi))) b
  exact fun i hi => (hblocked i hi).resolve_right (not_le.mpr (rev (i+1) hi))

theorem polar_bound (r R a b : ℝ) (hr : 0 < r)
    (hx : 0 ≤ block (-r*cos b) (r*sin b) (-R*cos a) (R*sin a)) :
    r ≤ R*cos (b-a) := by
  apply le_of_mul_le_mul_left _ hr
  rw [Real.cos_sub]
  unfold block at hx
  have ht := congrArg (fun t : ℝ => r^2*t) (Real.sin_sq_add_cos_sq b)
  linarith only [ht,hx]

theorem tight_order (R a b : ℝ) (hR : 0 < R)
    (ht : 0 < sin b) (hd : 0 < sin (b-a)) :
    -R*cos a < -(R*cos (b-a))*cos b := by
  have hc : cos a = cos b * cos (b-a) + sin b * sin (b-a) := by
    rw [← Real.cos_sub,sub_sub_cancel]
  rw [hc]
  linarith only [mul_pos (mul_pos hR ht) hd]
#print axioms farthest_base
#print axioms apex_escape
#print axioms fan_support
#print axioms support_half
#print axioms endpoint_bound
#print axioms reflected_fixed
#print axioms axis_order
#print axioms rim_neighbor
#print axioms no_reversal
#print axioms force_chain
#print axioms polar_bound
#print axioms tight_order
end Pyramid
