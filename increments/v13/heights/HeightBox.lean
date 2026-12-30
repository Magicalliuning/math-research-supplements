import HeightBarrier
import ShortRect
import PlaneRows

/-! A closed horizontal centroid rectangle gives one simultaneous
table of bounds for all directed vertical comparisons. -/
open V13.Orbit V13.ShortFan V13.Screen
namespace V13.Barrier

def evalI (u p : IP) := u.1*p.1+u.2*p.2
def corner (T : Rect) (u : IP) : IP :=
  (if 0 ≤ u.1 then T.xh else T.xl, if 0 ≤ u.2 then T.yh else T.yl)
def supportI (T : Rect) (u : IP) := evalI u (corner T u)

variable {ι : Type}
def table (P : ι → IP) (T : Rect) (i j : ι) :=
  supportI T (P i-P j) - evalI (P i-P j) (P i)

noncomputable section
def level (u : IP) (x y : ℝ) := u.1*x+u.2*y

theorem cap (u : IP) {T : Rect} {x y : ℝ} (h : T.has x y) :
    level u x y ≤ (supportI T u:ℝ) := by
  unfold level supportI corner evalI
  push_cast
  apply add_le_add
  · split
    next e => exact mul_le_mul_of_nonneg_left h.2.1 (by exact_mod_cast e)
    next e => exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast le_of_not_ge e)
  split
  next e => exact mul_le_mul_of_nonneg_left h.2.2.2 (by exact_mod_cast e)
  next e => exact mul_le_mul_of_nonpos_left h.2.2.1 (by exact_mod_cast le_of_not_ge e)

def frame (a b c : E) := ∀ U V : E, inner ℝ U V =
  inner ℝ a U*inner ℝ a V+inner ℝ b U*inner ℝ b V+inner ℝ c U*inner ℝ c V

theorem frame.flip {a b c : E} (h : frame a b c) : frame a b (-c) := by
  intro U V
  rw [inner_neg_left,inner_neg_left,neg_mul_neg]
  exact h U V

variable {v : ι → E} {P : ι → IP} {a b c : E}
  {T : Rect} {r : ι} {p : ι → ι}

structure View (P : ι → IP) (v : ι → E) (a b : E) : Prop where
  body : Body (hull v)
  first : ∀ i, inner ℝ a (v i)=(P i).1
  second : ∀ i, inner ℝ b (v i)=(P i).2

def inBox (v : ι → E) (a b : E) (T : Rect) :=
  T.has (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v)))

def ht (v : ι → E) (c : E) (i : ι) := inner ℝ c (spoke v i)

theorem vertical (h : View P v a b) (fr : frame a b c) (pass : weak v r p)
    (mem : inBox v a b T) : steps (table P T) (ht v c) r p := by
  intro i n
  have le := cap (P i-P (p i)) mem
  have w : inner ℝ (spoke v i) (v i-v (p i)) ≤ 0 := by
    rw [show v i-v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
    exact neg_nonpos.mpr (pass i n)
  rw [fr] at w
  simp only [spoke,inner_sub_right,h.first,h.second] at w
  unfold ht spoke table evalI
  simp only [inner_sub_right,Int.cast_sub,Int.cast_add,Int.cast_mul]
  unfold level at le
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at le ⊢
  linarith only [w,le]

end
end V13.Barrier
#print axioms V13.Barrier.cap
#print axioms V13.Barrier.frame.flip
#print axioms V13.Barrier.vertical
