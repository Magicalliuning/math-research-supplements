import ArcStep

/-!
One integer multiplier per step checks an affine inequality at any
position on a path ending in a specified rectangle. Intermediate
positions and all step inequalities remain in three dimensions.
-/
open V13.Shell V13.ShortFan
namespace V13.Arc

abbrev Data := ℕ × ℕ × List ℕ
abbrev Source := ℕ → ℤ × ℤ

def init (a : ℤ) (f : Source) (z : ℕ) : Row :=
  ⟨a,(f 1).1-z,(f 1).2,z,1⟩

def go (T : Rect) (f : Source) : List ℕ → ℕ → Row → Bool
  | [],_,g => bottom T g.a g.b g.c g.t
  | z::tail,k,g => decide (0 < g.t) &&
      go T f tail (k+1) (g.next z (f (k+1)).1 (f (k+1)).2)

def pick (i : ℕ) (l : Plane) (u : ℕ) : Source :=
  fun k => if i=k then (↑u*l.2.1,↑u*l.2.2) else (0,0)

def line (T : Rect) (d i : ℕ) (l : Plane) (q : Data) : Bool :=
  let f := pick i l q.1
  decide (0 < q.1 ∧ 0 < i ∧ i ≤ d ∧ 1+q.2.2.length=d) &&
    go T f q.2.2 1 (init (q.1*l.1) f q.2.1)

noncomputable section

def cost (F : Axes) (A : ℕ → E) (a : ℤ) (f : Source) : ℕ → ℝ
  | 0 => (a:ℝ)*‖F.R‖^2
  | n+1 => cost F A a f n + limb F (f (n+1)).1 (f (n+1)).2 (A (n+1))

structure Route (F : Axes) (A : ℕ → E) (d : ℕ) (T : Rect) : Prop where
  start : A 0 = F.R
  step : ∀ k, k < d → canStep (A k) (A (k+1))
  mark : ∃ x y, T.has x y ∧ F.vec x y = (S:ℝ) • A d

variable {F : Axes} {A : ℕ → E} {d i k : ℕ} {T : Rect} {a : ℤ}
  {f : Source} {g : Row} {l : Plane} {q : Data}

theorem initial (X : E) (s : canStep F.R X) (a : ℤ) (f : Source) (z : ℕ) :
    Bounds F X ((a:ℝ)*‖F.R‖^2+limb F (f 1).1 (f 1).2 X) (init a f z) := by
  refine ⟨by exact zero_lt_one,?_⟩
  simp only [init,Row.eval,limb,Int.cast_natCast,Int.cast_sub,Int.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (show ‖X‖^2 ≤ inner ℝ F.R X from s)
    (Nat.cast_nonneg (α:=ℝ) z)]

theorem unfoldCost (r : Route F A d T) {L : List ℕ} (size : k+L.length=d)
    (paid : Bounds F (A k) (cost F A a f k) g) (check : go T f L k g = true) :
    0 ≤ cost F A a f d := by
  induction L generalizing g k with
  | nil =>
    simp only [List.length_nil,add_zero] at size
    subst k
    obtain ⟨x,y,ok,eq⟩ := r.mark
    exact paid.finish eq ok check
  | cons z zs ih =>
    rw [go,Bool.and_eq_true,decide_eq_true_eq] at check
    rw [List.length_cons] at size
    exact ih (k:=k+1) (by omega)
      (paid.next (r.step k (by omega)) check.1 (Int.natCast_nonneg z)
        (f (k+1)).1 (f (k+1)).2) check.2

theorem costCheck (r : Route F A d T) {z : ℕ} {L : List ℕ} (size : 1+L.length=d)
    (check : go T f L 1 (init a f z) = true) : 0 ≤ cost F A a f d := by
  have s := r.step 0 (by omega)
  rw [r.start] at s
  exact unfoldCost r size (initial _ s a f z) check

theorem oneHit (F : Axes) (A : ℕ → E) (l : Plane) (u : ℕ) (ip : 0 < i) (k : ℕ) :
    cost F A (u*l.1) (pick i l u) k =
      (u:ℝ) * ((l.1:ℝ)*‖F.R‖^2 + if i ≤ k then inner ℝ (F.normDir l) (A i) else 0) := by
  induction k with
  | zero =>
    rw [cost,if_neg (by omega),Int.cast_mul,Int.cast_natCast]
    ring
  | succ k ih =>
    rw [cost,ih]
    by_cases e : i=k+1
    · subst i
      simp only [pick,ite_true,le_refl,ite_false,Nat.not_succ_le_self,limb,
        Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,Int.cast_mul,Int.cast_natCast]
      ring
    have eq : (i ≤ k+1) ↔ i ≤ k := by omega
    simp only [pick,if_neg e,limb,Int.cast_zero,zero_mul,add_zero,eq]

theorem plane (r : Route F A d T) (h : line T d i l q = true) :
    0 ≤ F.height l (A i) := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at h
  have hit := costCheck r h.1.2.2.2 h.2
  rw [oneHit F A l q.1 h.1.2.1,if_pos h.1.2.2.1] at hit
  exact nonneg_of_mul_nonneg_right hit (by exact_mod_cast h.1.1)

end
end V13.Arc
#print V13.Arc.Route
#print axioms V13.Arc.unfoldCost
#print axioms V13.Arc.costCheck
#print axioms V13.Arc.plane
