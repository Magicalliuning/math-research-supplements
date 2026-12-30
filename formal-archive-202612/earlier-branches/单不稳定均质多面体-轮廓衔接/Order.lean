import Width
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Border
open Shadow Lens Mesh Real
noncomputable section

def mirror (u : P) : P := ⟨u.x,-u.y⟩
theorem flip (u : P) : mirror (mirror u)=u := by simp [mirror]

theorem reflected (a r : ℝ) : mirror (atAngle a r)=atAngle (-a) r := by
  simp [mirror,atAngle]

theorem reflectTurn (u v w : P) :
    Shadow.turn (mirror u) (mirror w) (mirror v) = Shadow.turn u v w := by
  simp only [Shadow.turn,mirror]; ring

theorem reflectSlope (u v : P) :
    Shadow.slope O (mirror u) (mirror v) = Shadow.slope O u v := by
  simp only [Shadow.slope,O,mirror];ring

theorem reflectLinear (z : ℤ) (u : P) : Lens.linear (-z) (mirror u) = Lens.linear z u := by
  simp [Lens.linear,mirror,tiltR,neg_div]

structure Polar (u : P) (a r : ℝ) : Prop where
  low : 0 ≤ a
  high : a < 2*π
  pos : 0 < r
  point : u = atAngle a r

theorem polar {u : P} (h : u≠O) : ∃ a r, Polar u a r := by
  let z : ℂ := ⟨-u.x,u.y⟩
  have ne : z≠0 := by
    intro e
    have a : -u.x=0 := congrArg Complex.re e
    have b : u.y=0 := congrArg Complex.im e
    apply h
    cases u; exact congrArg₂ P.mk (neg_eq_zero.mp a) b
  have x : ‖z‖*cos z.arg = -u.x := Complex.norm_mul_cos_arg z
  have y : ‖z‖*sin z.arg = u.y := Complex.norm_mul_sin_arg z
  have pt : u = atAngle z.arg ‖z‖ := by simp [atAngle,x,y]
  rcases le_or_gt 0 z.arg with d|d
  · exact ⟨z.arg,‖z‖,d,by linarith only [pi_pos,Complex.arg_le_pi z],norm_pos_iff.mpr ne,pt⟩
  exact ⟨z.arg+2*π,‖z‖,by linarith only [pi_pos,Complex.neg_pi_lt_arg z],
    by linarith only [d],norm_pos_iff.mpr ne,by simpa only [atAngle,cos_add_two_pi,sin_add_two_pi] using pt⟩

theorem forbidden {u v : P} (x : -1 ≤ u.x) (y : -1 < v.x)
    (a : u.y < 0) (b : 0 ≤ v.y) : Shadow.turn rootV v u < 0 := by
  simp only [Shadow.turn,rootV,sub_zero]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr y) a).trans_le
    (mul_nonneg b (sub_nonneg.mpr x)))

theorem below {a : ℝ} (l : π < a) (u : a < 2*π) : sin a < 0 := by
  have t := sin_pos_of_pos_of_lt_pi (show 0 < 2*π-a by linarith) (by linarith)
  rw [sub_eq_add_neg,add_comm,sin_add_two_pi,sin_neg] at t
  linarith

variable {a b r s : ℝ} {u v : P}

/-- Positive consecutive determinants alone would permit wrapping.
The second orientation, based at the actual root, rules it out. -/
theorem progress (p : Polar u a r) (q : Polar v b s) (x : -1 ≤ u.x) (y : -1 < v.x)
    (o : 0 < Shadow.turn O v u) (d : 0 ≤ Shadow.turn rootV v u) :
    a < b ∧ b-a < π := by
  rw [p.point,q.point,determinant] at o
  have h : 0 < sin (b-a) := pos_of_mul_pos_right o (mul_pos p.pos q.pos).le
  have lo : a < b := by
    by_contra! le
    have jump : π < a-b := by
      by_contra! e
      rw [← neg_sub a b,sin_neg] at h
      linarith only [h,sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr le) e]
    apply (forbidden x y _ _).not_ge d
    · rw [p.point]
      exact mul_neg_of_pos_of_neg p.pos (below (by linarith only [jump,q.low]) p.high)
    · rw [q.point]
      exact mul_nonneg q.pos.le (sin_nonneg_of_nonneg_of_le_pi q.low (by linarith only [p.high,jump]))
  refine ⟨lo,?_⟩
  by_contra! le
  rcases le.eq_or_lt with e|e
  · rw [← e,sin_pi] at h;exact lt_irrefl _ h
  exact (below e (by linarith only [p.low,q.high])).not_ge h.le

theorem closure (p : Polar u a r) (q : Polar v b s) (x : -1 ≤ v.x)
    (strict : π < a → -1 < u.x)
    (o : 0 < Shadow.turn O (mirror u) v) (d : 0 ≤ Shadow.turn rootV (mirror u) v) :
    π < a+b ∧ a+b < 2*π := by
  rw [p.point,q.point,reflected,lastDet] at o
  have h : 0 < -sin (a+b) := pos_of_mul_pos_right o (mul_pos p.pos q.pos).le
  constructor
  · by_contra! le
    linarith only [h,sin_nonneg_of_nonneg_of_le_pi (add_nonneg p.low q.low) le]
  by_contra! le
  have jump : 3*π < a+b := by
    by_contra! e
    have l := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr le) (by linarith)
    rw [sin_sub_two_pi] at l
    linarith only [h,l]
  have g : π < a := by linarith only [jump,q.high]
  apply (forbidden x (show -1 < (mirror u).x from strict g) _ _).not_ge d
  · rw [q.point]
    exact mul_neg_of_pos_of_neg q.pos (below (by linarith only [jump,p.high]) q.high)
  · have e : u.y < 0 := by rw [p.point];exact mul_neg_of_pos_of_neg p.pos (below g p.high)
    exact neg_nonneg.mpr e.le

end
end Border
