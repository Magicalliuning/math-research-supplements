import ScreenTurn

/-!
The geometric crossing comparison fixes the sign of the assembled
coefficient at each pair. No boundary-face list is supplied.
-/
open V13.Partition
open scoped Classical
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}
  {ne : i ≠ j} {f g : Form}

def stress (ne : i ≠ j) (f : Form) (t : Star v r i j) :=
  -|signedWeight v t.val.val| / (fa ne t f*fb ne t f)

def slopeA (ne : i ≠ j) (f g : Form) (t : Star v r i j) := fa ne t g/fa ne t f
def slopeB (ne : i ≠ j) (f g : Form) (t : Star v r i j) := fb ne t g/fb ne t f

theorem sumSlopes (body : Body (hull v)) (o : v r=0) (pair : QuotientPair (dir v i j) f g)
    (cf : clean v r ne f) (op : twoSides v i f) :
    0 ≤ ∑ t : Star v r i j, sense (fa ne t f) (fb ne t f) *
      |slopeA ne f g t-slopeB ne f g t| := by
  refine sumGaps _ _ _ _ cf ?_
  intro z hz
  let m : Form := g-z • f
  have left (t : Star v r i j) : fa ne t m = fa ne t f * (slopeA ne f g t-z) := by
    rw [slopeA,mul_sub,mul_div_cancel₀ _ (cf t).1,fa,fa]
    simp [m,fa,mul_comm z]
  have right (t : Star v r i j) : fb ne t m = fb ne t f * (slopeB ne f g t-z) := by
    rw [slopeB,mul_sub,mul_div_cancel₀ _ (cf t).2,fb,fb]
    simp [m,fb,mul_comm z]
  have cm : clean v r ne m := by
    intro t
    rw [left,right]
    exact ⟨mul_ne_zero (cf t).1 (sub_ne_zero.mpr (hz t).1.symm),
      mul_ne_zero (cf t).2 (sub_ne_zero.mpr (hz t).2.symm)⟩
  have h := countLe body o (pair.tilt z) cf cm op
  change ∑ t : Star v r i j, cuts (fa ne t m) (fb ne t m) ≤ _ at h
  simp_rw [left,right] at h
  exact h

theorem signedRatio {p q a b c d : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (id : p*b-q*a=c*d) :
    sense p q * |a/p-b/q| = |c| * (-|d|/(p*q)) := by
  rw [div_sub_div _ _ hp hq,abs_div,show a*q-p*b=-(c*d) by linarith only [id],
    abs_neg,abs_mul]
  by_cases h : p*q<0
  · rw [sense,if_pos h,abs_of_neg h]
    ring
  rw [sense,if_neg h,abs_of_nonneg (le_of_not_gt h)]
  ring

theorem termIdentity (o : v r=0) (zero : f (dir v i j)=0) (cf : clean v r ne f)
    (h : E) (t : Star v r i j) :
    sense (fa ne t f) (fb ne t f) *
      |slopeA ne f (axle (dir v i j) h) t - slopeB ne f (axle (dir v i j) h) t| =
    |f h| * stress ne f t := by
  rw [stress,← weight o ne t]
  exact signedRatio (cf t).1 (cf t).2
    (productRule zero h (dir v i (a ne t)) (dir v i (b ne t)))

theorem nonnegative (body : Body (hull v)) (o : v r=0) (zero : f (dir v i j)=0)
    (cf : clean v r ne f) (op : twoSides v i f) :
    0 ≤ ∑ t : Star v r i j, stress ne f t := by
  cases isEmpty_or_nonempty (Star v r i j) with
  | inl e => simp
  | inr ex =>
    obtain ⟨s⟩ := ex
    let h := dir v i (a ne s)
    have nz : f h ≠ 0 := (cf s).1
    have pair : QuotientPair (dir v i j) f (axle (dir v i j) h) :=
      axlePair zero nz (weightNZ o ne s)
    have q := sumSlopes body o pair cf op
    simp_rw [termIdentity o zero cf h,← Finset.mul_sum] at q
    exact nonneg_of_mul_nonneg_right q (abs_pos.mpr nz)

theorem nonpositive (ne : i ≠ j) (op : ¬twoSides v i f) (r : ι) :
    ∑ t : Star v r i j, stress ne f t ≤ 0 := by
  apply Finset.sum_nonpos
  intro t _
  apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
  by_contra! bad
  rcases mul_neg_iff.mp bad with ⟨p,q⟩|⟨p,q⟩
  · exact op ⟨b ne t,a ne t,q,p⟩
  exact op ⟨a ne t,b ne t,p,q⟩

end V13.Screen
#print axioms V13.Screen.sumSlopes
#print axioms V13.Screen.termIdentity
#print axioms V13.Screen.nonnegative
#print axioms V13.Screen.nonpositive
