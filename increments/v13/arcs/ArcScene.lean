import ArcFold
import ManyShell
import ShortCheck

/-!
The original full-dimensional body provides one chart. Its intermediate
marks supply additional centers for contractions, all in that same chart.
-/
open V13.Shell V13.ShortFan Set
noncomputable section
namespace V13.Arc

structure Scene (d s k : ℕ) where
  F : Axes
  A : ℕ → E
  x : ℝ
  y : ℝ
  start : A 0 = F.R
  steps : ∀ i, i < d → canStep (A i) (A (i+1))
  finish : F.vec x y = (S:ℝ) • A d
  K : Set E
  body : Body K
  C : Chart K
  ox : C.x (centroid K) = 0
  oy : C.y (centroid K) = 0
  seen : ∀ i ≤ d, ∃ z ∈ K, C.x z = inner ℝ F.R (A i)/‖F.R‖^2 ∧
      C.y z = inner ℝ F.V (A i)/‖F.R‖^2
  valid : ∀ l : Plane, safe F s l S 0 →
    (∀ i, s < i → i < d → 0 ≤ F.height l (A i)) → safe F k l x y →
    (∀ z ∈ K, 0 ≤ Shell.value l (C.x z) (C.y z)) ∧
    (∀ i ≤ d, inner ℝ (F.normDir l) (A i) ≤ 3*l.1*‖F.R‖^2)

def EmptyCell (d s k : ℕ) (T : Rect) :=
  ∀ P : Scene d s k, T.has P.x P.y → False

variable {d s k i : ℕ} {T : Rect} {a b : ℤ}

theorem splitX {a b c d e : ℤ} {u : ℕ} (left : EmptyCell u s k ⟨a,e,c,d⟩)
    (right : EmptyCell u s k ⟨e,b,c,d⟩) : EmptyCell u s k ⟨a,b,c,d⟩ := by
  intro P h
  rcases le_total P.x (e:ℝ) with q|q
  · exact left P ⟨h.1,q,h.2.2⟩
  exact right P ⟨q,h.2⟩

theorem splitY {a b c d e : ℤ} {u : ℕ} (left : EmptyCell u s k ⟨a,b,c,e⟩)
    (right : EmptyCell u s k ⟨a,b,e,d⟩) : EmptyCell u s k ⟨a,b,c,d⟩ := by
  intro P h
  rcases le_total P.y (e:ℝ) with q|q
  · exact left P ⟨h.1,h.2.1,h.2.2.1,q⟩
  exact right P ⟨h.1,h.2.1,q,h.2.2.2⟩

namespace Scene
variable (P : Scene d s k)

theorem route (h : T.has P.x P.y) : Route P.F P.A d T :=
  ⟨P.start,P.steps,P.x,P.y,h,P.finish⟩

theorem origin : ∃ z ∈ P.K, P.C.x z = 1 ∧ P.C.y z = 0 := by
  obtain ⟨z,hz,x,y⟩ := P.seen 0 (Nat.zero_le _)
  rw [P.start,real_inner_self_eq_norm_sq,
    div_self (sq_pos_of_pos (norm_pos_iff.mpr P.F.nz)).ne'] at x
  rw [P.start,real_inner_comm,P.F.ort,zero_div] at y
  exact ⟨z,hz,x,y⟩

theorem root : P.C.atPoint 1000 0 := by
  obtain ⟨z,hz,x,y⟩ := P.origin
  exact ⟨z,hz,by rw [x];norm_num,by rw [y];norm_num⟩

theorem terminal (h : T.has P.x P.y) (ok : hitTest T a b = true) :
    P.C.atPoint a b := by
  obtain ⟨z,hz,rx,ry⟩ := P.origin
  obtain ⟨q,hq,qx,qy⟩ := P.seen d le_rfl
  apply force P.body hz hq rx ry P.ox P.oy
  have n := (sq_pos_of_pos (norm_pos_iff.mpr P.F.nz)).ne'
  have ux : P.C.x q=P.x/S := by
    have e := atMark (0,1,0) P.finish
    norm_num [Axes.normDir,Axes.vec] at e
    rw [qx,div_eq_div_iff n posS.ne',mul_comm]
    exact e
  have uy : P.C.y q=P.y/S := by
    have e := atMark (0,0,1) P.finish
    norm_num [Axes.normDir,Axes.vec] at e
    rw [qy,div_eq_div_iff n posS.ne',mul_comm]
    exact e
  rw [ux,uy]
  exact included h ok

theorem forced (j : i ≤ d) (pos : 0 < b)
    (left : 0 ≤ P.F.height (0,-b,a) (P.A i))
    (right : 0 ≤ P.F.height (-b,b,1000-a) (P.A i)) : P.C.atPoint a b := by
  obtain ⟨z,hz,rx,ry⟩ := P.origin
  obtain ⟨q,hq,qx,qy⟩ := P.seen i j
  apply force P.body hz hq rx ry P.ox P.oy
  have p : 0 < (b:ℝ) := by exact_mod_cast pos
  have n := sq_pos_of_pos (norm_pos_iff.mpr P.F.nz)
  simp only [Axes.height,aff,Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,
    Int.cast_neg,Int.cast_zero,Int.cast_ofNat,Int.cast_sub] at left right
  have e : 0 < inner ℝ P.F.V (P.A i) := by
    linarith only [left,right,mul_pos p n]
  rw [reaches,qx,qy]
  refine ⟨div_pos e n,by positivity,?_,?_⟩
  · rw [div_mul_div_comm,div_mul_div_comm,div_le_div_iff_of_pos_right (by positivity)]
    linarith only [left]
  rw [show (1:ℝ)=‖P.F.R‖^2/‖P.F.R‖^2 from (div_self n.ne').symm,
    ← sub_div]
  have e1 : ‖P.F.R‖^2/‖P.F.R‖^2-(a:ℝ)/1000=(1000-(a:ℝ))/1000 := by
    rw [div_self n.ne'];ring
  rw [e1,div_mul_div_comm,div_mul_div_comm,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [right]

end Scene
end V13.Arc
#print axioms V13.Arc.Scene.root
#print axioms V13.Arc.Scene.terminal
#print axioms V13.Arc.Scene.forced
#print axioms V13.Arc.splitX
#print axioms V13.Arc.splitY
