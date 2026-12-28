import Trig
import Batch
/-! Derivative bounds by affine trigonometric factors and products. -/
namespace Lens
open Real Remainder
noncomputable section
def dx (f : Plane) : Plane := fun x y => deriv (fun a => f a y) x
def dy (f : Plane) : Plane := fun x y => deriv (f x) y
def Xd (f g : Plane) := ∀ x y, HasDerivAt (fun t => f t y) (g x y) x
def Yd (f g : Plane) := ∀ x y, HasDerivAt (f x) (g x y) y

theorem xe {f g : Plane} (h : Xd f g) : dx f = g :=
  funext fun x => funext fun y => (h x y).deriv
theorem ye {f g : Plane} (h : Yd f g) : dy f = g :=
  funext fun x => funext fun y => (h x y).deriv

def S : ℕ → Plane → ℝ → ℝ → ℝ → Prop
  | 0, f,A,_,_ => ∀ x y, |f x y| ≤ A
  | k+1,f,A,m,n => (∀ x y, |f x y| ≤ A) ∧ Xd f (dx f) ∧ Yd f (dy f) ∧
    S k (dx f) (A*m) m n ∧ S k (dy f) (A*n) m n

variable {k : ℕ} {f g : Plane} {A C m n a b : ℝ}

theorem S.val (h : S k f A m n) (x y : ℝ) : |f x y| ≤ A := by
  cases k
  · exact h x y
  · exact h.1 x y

theorem S.nn (h : S k f A m n) : 0 ≤ A := (abs_nonneg _).trans (h.val 0 0)
theorem S.x (h : S (k+1) f A m n) : Xd f (dx f) := h.2.1
theorem S.y (h : S (k+1) f A m n) : Yd f (dy f) := h.2.2.1
theorem S.left (h : S (k+1) f A m n) : S k (dx f) (A*m) m n := h.2.2.2.1
theorem S.right (h : S (k+1) f A m n) : S k (dy f) (A*n) m n := h.2.2.2.2

theorem S.prev (h : S (k+1) f A m n) : S k f A m n := by
  induction k generalizing f A with
  | zero => exact h.val
  | succ k ih => exact ⟨h.val,h.x,h.y,ih h.left,ih h.right⟩

theorem build {u v : Plane} (z : ∀ x y, |f x y| ≤ A) (p : Xd f u) (q : Yd f v)
    (l : S k u (A*m) m n) (r : S k v (A*n) m n) : S (k+1) f A m n := by
  rw [S,xe p,ye q]
  exact ⟨z,p,q,l,r⟩

theorem S.add (h : S k f A m n) (u : S k g C m n) :
    S k (fun x y => f x y + g x y) (A+C) m n := by
  induction k generalizing f A g C with
  | zero => exact fun x y => (abs_add_le _ _).trans (add_le_add (h.val x y) (u.val x y))
  | succ k ih =>
    apply build (u:=fun x y => dx f x y+dx g x y) (v:=fun x y => dy f x y+dy g x y)
    · exact fun x y => (abs_add_le _ _).trans (add_le_add (h.val x y) (u.val x y))
    · exact fun x y => (h.x x y).add (u.x x y)
    · exact fun x y => (h.y x y).add (u.y x y)
    · rw [add_mul];exact ih h.left u.left
    · rw [add_mul];exact ih h.right u.right

theorem S.mul (h : S k f A m n) (u : S k g C a b) :
    S k (fun x y => f x y * g x y) (A*C) (m+a) (n+b) := by
  induction k generalizing f A g C with
  | zero =>
    intro x y
    rw [abs_mul]
    exact mul_le_mul (h.val x y) (u.val x y) (abs_nonneg _) h.nn
  | succ k ih =>
    apply build (u:=fun x y => dx f x y*g x y+f x y*dx g x y)
      (v:=fun x y => dy f x y*g x y+f x y*dy g x y)
    · intro x y
      rw [abs_mul]
      exact mul_le_mul (h.val x y) (u.val x y) (abs_nonneg _) h.nn
    · exact fun x y => (h.x x y).mul (u.x x y)
    · exact fun x y => (h.y x y).mul (u.y x y)
    · rw [show A*C*(m+a) = A*m*C+A*(C*a) by ring]
      exact (ih h.left u.prev).add (ih h.prev u.left)
    · rw [show A*C*(n+b) = A*n*C+A*(C*b) by ring]
      exact (ih h.right u.prev).add (ih h.prev u.right)

def wave (P T d r s : ℝ) : Plane := fun x y =>
  P*cos (d+r*x+s*y) + T*sin (d+r*x+s*y)

theorem waveS {P T d r s : ℝ} (ha : 0 ≤ A) (z : P^2+T^2 ≤ A^2)
    (hr : |r| ≤ m) (hs : |s| ≤ n) : S k (wave P T d r s) A m n := by
  induction k generalizing P T A with
  | zero =>
    intro x y
    let q := d+r*x+s*y
    have e := Real.sin_sq_add_cos_sq q
    change |P*cos q + T*sin q| ≤ A
    have l : (P*cos q + T*sin q)^2 ≤ A^2 := by
      linarith only [z,congrArg (fun t => (P^2+T^2)*t) e,sq_nonneg (P*sin q-T*cos q)]
    exact le_of_sq_le_sq (by simpa only [sq_abs] using l) ha
  | succ k ih =>
    apply build (u:=wave (T*r) (-P*r) d r s) (v:=wave (T*s) (-P*s) d r s)
    · exact (ih ha z).val
    · intro x y
      have h := (((hasDerivAt_id' x).const_mul r).const_add d).add_const (s*y)
      unfold wave
      convert (h.cos.const_mul P).add (h.sin.const_mul T) using 1 <;> first | rfl | ring
    · intro x y
      have h := ((hasDerivAt_id' y).const_mul s).const_add (d+r*x)
      unfold wave
      convert (h.cos.const_mul P).add (h.sin.const_mul T) using 1 <;> first | rfl | ring
    · apply ih (mul_nonneg ha ((abs_nonneg r).trans hr))
      have v := mul_le_mul z (show r^2 ≤ m^2 by
        simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2) (sq_nonneg _) (sq_nonneg _)
      linarith only [v]
    · apply ih (mul_nonneg ha ((abs_nonneg s).trans hs))
      have v := mul_le_mul z (show s^2 ≤ n^2 by
        simpa using pow_le_pow_left₀ (abs_nonneg s) hs 2) (sq_nonneg _) (sq_nonneg _)
      linarith only [v]

theorem constS (c : ℝ) (u : |c| ≤ A) : S k (fun _ _ => c) A 0 0 := by
  have p := (abs_nonneg _).trans u
  have z := waveS (k:=k) (m:=0) (n:=0) (P:=c) (T:=0) (d:=0)
    (r:=0) (s:=0) p (by simpa using pow_le_pow_left₀ (abs_nonneg c) u 2)
    (by simp) (by simp)
  rw [show wave c 0 0 0 0 = fun _ _ => c by ext; simp [wave]] at z
  exact z

theorem S.powOne (u : S k f 1 m n) (i : ℕ) :
    S k (fun x y => f x y ^ i) 1 (i*m) (i*n) := by
  induction i with
  | zero => simpa using constS (k:=k) 1 (A:=1) (by norm_num)
  | succ i ih => simpa [pow_succ,add_mul] using ih.mul u

structure Axis where
  t : ℝ
  h : ℝ

def Axis.atP (u : Axis) (x : ℝ) := u.t+u.h*x

def view (L : ℝ) (u v : Axis) (f : Plane) : Plane :=
  fun x y => L*f (u.atP x) (v.atP y)

variable {u v : Axis} {L r K : ℝ}

theorem Xd.view (z : Xd f g) :
    Xd (Lens.view L u v f) (Lens.view (L*u.h) u v g) := by
  intro x y
  have h : HasDerivAt u.atP u.h x := by
    convert (((hasDerivAt_id' x).const_mul u.h).const_add u.t) using 1 <;> first | rfl | ring
  unfold Lens.view
  convert ((z _ (v.atP y)).comp x h).const_mul L using 1 <;> first | rfl | ring

theorem Yd.view (z : Yd f g) :
    Yd (Lens.view L u v f) (Lens.view (L*v.h) u v g) := by
  intro x y
  have h : HasDerivAt v.atP v.h y := by
    convert (((hasDerivAt_id' y).const_mul v.h).const_add v.t) using 1 <;> first | rfl | ring
  unfold Lens.view
  convert ((z (u.atP x) _).comp y h).const_mul L using 1 <;> first | rfl | ring

theorem S.view (w : S k f A m n) (q : |L| ≤ K) (s : |u.h| ≤ r) (t : |v.h| ≤ r) :
    S k (Lens.view L u v f) (K*A) (r*m) (r*n) := by
  induction k generalizing f A L K with
  | zero =>
    intro x y
    unfold Lens.view
    rw [abs_mul]
    exact mul_le_mul q (w.val _ _) (abs_nonneg _) ((abs_nonneg _).trans q)
  | succ k ih =>
    apply build (ih w.prev q).val w.x.view w.y.view
    · rw [show K*A*(r*m)=K*r*(A*m) by ring]
      apply ih w.left
      rw [abs_mul]
      exact mul_le_mul q s (abs_nonneg _) ((abs_nonneg _).trans q)
    · rw [show K*A*(r*n)=K*r*(A*n) by ring]
      apply ih w.right
      rw [abs_mul]
      exact mul_le_mul q t (abs_nonneg _) ((abs_nonneg _).trans q)

def S.bi (w : S 4 f A m n) :
    Bi f (dx (dx f)) (dy (dy f)) (A*m^3) (A*n^3) (A*m^4) (A*n^4) (A*m^2*n^2) := by
  have e₁ : A*m^3 = A*m*m*m := by ring
  have e₂ : A*n^3 = A*n*n*n := by ring
  have e₃ : A*m^4 = A*m*m*m*m := by ring
  have e₄ : A*n^4 = A*n*n*n*n := by ring
  have e₅ : A*m^2*n^2 = A*m*m*n*n := by ring
  rw [e₁,e₂,e₃,e₄,e₅]
  exact {
    along := fun y => {
      g := fun x => dx f x y
      p := fun x => dx (dx (dx f)) x y
      q := fun x => dx (dx (dx (dx f))) x y
      d1 := fun x => w.x x y
      d2 := fun x => w.left.x x y
      d3 := fun x => w.left.left.x x y
      d4 := fun x => w.left.left.left.x x y
      j0 := w.left.left.left.nn
      k0 := w.left.left.left.left.nn
      third := fun x _ => w.left.left.left.val x y
      fourth := fun x _ => (le_abs_self _).trans (w.left.left.left.left.val x y)
    }
    across := fun x => {
      g := dy f x
      p := dy (dy (dy f)) x
      q := dy (dy (dy (dy f))) x
      d1 := w.y x
      d2 := w.right.y x
      d3 := w.right.right.y x
      d4 := w.right.right.right.y x
      j0 := w.right.right.right.nn
      k0 := w.right.right.right.right.nn
      third := fun y _ => w.right.right.right.val x y
      fourth := fun y _ => (le_abs_self _).trans (w.right.right.right.right.val x y)
    }
    p := dy (dx (dx f))
    q := dy (dy (dx (dx f)))
    dx := w.left.left.y
    dxx := w.left.left.right.y
    nm := w.left.left.right.right.nn
    mixed := fun x y _ => (le_abs_self _).trans (w.left.left.right.right.val x y)
  }

theorem viewXX (w : S 4 f A m n) :
    dx (dx (view L u v f)) = view (L*u.h*u.h) u v (dx (dx f)) := by
  rw [xe w.x.view,xe w.left.x.view]

theorem viewYY (w : S 4 f A m n) :
    dy (dy (view L u v f)) = view (L*v.h*v.h) u v (dy (dy f)) := by
  rw [ye w.y.view,ye w.right.y.view]

end
end Lens
