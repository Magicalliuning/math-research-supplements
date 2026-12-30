import Connect
namespace Lens
open Real Shadow Mesh
noncomputable section

def O : P := ⟨0,0⟩
def rootV : P := ⟨-1,0⟩
def opposite : P := ⟨1/3,0⟩
def atAngle (a r : ℝ) : P := ⟨-r*cos a,r*sin a⟩
def linear (z : ℤ) (p : P) := p.x+tiltR z*p.y

theorem project (z : ℤ) (a r : ℝ) : linear z (atAngle a r) = proj z a r := by
  simp only [linear,atAngle,proj,direction]
  ring

theorem reflect (z : ℤ) (a r : ℝ) : linear z (atAngle (-a) r) = proj (-z) a r := by
  simp only [linear,atAngle,proj,direction,tiltR,Int.cast_neg,sin_neg,cos_neg]
  ring

theorem chord (a b r s : ℝ) :
    Shadow.slope O (atAngle b s) (atAngle a r) = s*(r*cos (b-a)-s) := by
  simp only [Shadow.slope,O,atAngle,cos_sub]
  linarith only [congrArg (fun t => s^2*t) (sin_sq_add_cos_sq b)]

theorem fanArea (a b r s : ℝ) :
    Shadow.turn rootV (atAngle b s) (atAngle a r) = r*s*sin (b-a)+r*sin a-s*sin b := by
  simp only [Shadow.turn,rootV,atAngle,sin_sub]
  ring

theorem determinant (a b r s : ℝ) :
    Shadow.turn O (atAngle b s) (atAngle a r) = cross a b r s false := by
  simp [Shadow.turn,O,atAngle,cross,sine,sin_sub]
  ring

theorem lastDet (a b r s : ℝ) :
    Shadow.turn O (atAngle (-a) r) (atAngle b s) = cross a b r s true := by
  simp [Shadow.turn,O,atAngle,cross,sine,sin_add]
  ring

theorem lastSupport (a b r s : ℝ) :
    3*Shadow.turn opposite (atAngle (-a) r) (atAngle b s) =
       3*(-sin (a+b))*r*s-(r*sin a+s*sin b) := by
  simp [Shadow.turn,opposite,atAngle,sin_add]
  ring

variable {j k : ℕ} {z : ℤ} {X a b r s T Z : ℝ} {f : Bool}

theorem arrow (hh : 0<s) (hr : 0<r) (hb : b-a<π)
    (blocked : 0 ≤ Shadow.slope O (atAngle b s) (atAngle a r)) :
    b-a<π/2 ∧ s ≤ r*cos (b-a) := by
  rw [chord] at blocked
  have h := sub_nonneg.mp (nonneg_of_mul_nonneg_right blocked hh)
  refine ⟨?_,h⟩
  by_contra! bad
  have c := cos_le_cos_of_nonneg_of_le_pi (show 0≤π/2 by positivity) hb.le bad
  rw [cos_pi_div_two] at c
  exact hh.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hr.le c))

theorem closed (lo : π < a+b) (hi : a+b < 2*π)
    (x : 105 ≤ 1000*r) (y : 105 ≤ 1000*s)
    (f : Shadow.slope O (atAngle (-a) r) (atAngle b s) ≤ 0)
    (g : Shadow.slope O (atAngle b s) (atAngle (-a) r) ≤ 0)
    (l : 0 ≤ Shadow.turn opposite (atAngle (-a) r) (atAngle b s)) : Closing a b r s := by
  rw [chord,sub_neg_eq_add,add_comm b] at g
  rw [chord,show -a-b=-(a+b) by ring,cos_neg] at f
  refine ⟨lo,hi,x,y,?_,?_,?_⟩
  · rw [mul_comm]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right f (by linarith only [x]))
  · rw [mul_comm]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g (by linarith only [y]))
  · linarith only [l,lastSupport a b r s]

/-- Each arm is written in its own reflected coordinates. Its root is
(-1,0). A turn at the root and the nonnegative blocking score are inputs. -/
inductive Chain (z : ℤ) (X : ℝ) : ℕ → ℝ → ℝ → Bool → ℝ → ℝ → Prop
  | root : Chain z X 0 0 1 false 0 0
  | append {j : ℕ} {a r T Z : ℝ} (b s : ℝ) (m : Move)
      (old : Chain z X j a r m.src T Z)
      (order : a ≤ b) (half : b-a<π) (p : 0<s)
      (blocked : 0 ≤ Shadow.slope O (atAngle b s) (atAngle a r))
      (oriented : 0 ≤ Shadow.turn rootV (atAngle b s) (atAngle a r))
      (hit : m = .take → X = linear z (atAngle b s)) :
      Chain z X (j+1) b s m.dst (T+Shadow.turn O (atAngle b s) (atAngle a r))
        (Z+Shadow.turn O (atAngle b s) (atAngle a r)*
          (linear z (atAngle a r)+linear z (atAngle b s)))

theorem Chain.route (w : Chain z X j a r f T Z) : 0<r ∧ Route z X j a r f T Z := by
  induction w with
  | root => exact ⟨one_pos,Route.root⟩
  | append b s m _ lo hi p h g hit ih =>
    obtain ⟨q,e⟩ := arrow p ih.1 hi h
    rw [fanArea] at g
    rw [project] at hit
    rw [determinant,project,project]
    exact ⟨p,Route.step b s m ih.2 lo q p.le e g hit⟩

theorem roots (z : ℤ) (X : ℝ) (n : ℕ) : Route z X n 0 1 false 0 0 := by
  induction n with
  | zero => exact Route.root
  | succ n ih =>
    have e := Route.step (z:=z) (X:=X) 0 1 .skip ih le_rfl
      (by simpa using half_pos pi_pos) zero_le_one (by simp) (by simp) (by simp)
    simpa [cross,sine,Move.dst] using e

theorem Route.pad (w : Route z X j a r f T Z) (n : ℕ) :
    Route z X (j+n) a r f T Z := by
  induction w with
  | root => rw [zero_add];exact roots z X n
  | step b s m _ lo hi p h g hit ih =>
    rw [Nat.succ_add]
    exact Route.step b s m ih lo hi p h g hit

/-- The first arm is reflected back at closure. Its slope label changes
sign under that reflection. No angular mesh appears in this data. -/
structure Boundary (j k : ℕ) (z : ℤ) (X T Z : ℝ) where
  a : ℝ
  b : ℝ
  r : ℝ
  s : ℝ
  flag : Bool
  t₁ : ℝ
  t₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ
  left : Chain (-z) X j a r flag t₁ z₁
  right : Chain z X k b s (!flag) t₂ z₂
  low : π < a+b
  high : a+b < 2*π
  diskL : 105 ≤ 1000*r
  diskR : 105 ≤ 1000*s
  footL : Shadow.slope O (atAngle (-a) r) (atAngle b s) ≤ 0
  footR : Shadow.slope O (atAngle b s) (atAngle (-a) r) ≤ 0
  support : 0 ≤ Shadow.turn opposite (atAngle (-a) r) (atAngle b s)
  area : T = t₁+t₂+Shadow.turn O (atAngle (-a) r) (atAngle b s)
  moment : Z = z₁+z₂+Shadow.turn O (atAngle (-a) r) (atAngle b s)*
    (linear z (atAngle (-a) r)+linear z (atAngle b s))

def Boundary.toPair {m : ℕ} (w : Boundary j k z X T Z) (fits : j+k ≤ m) :
    Pair j (m-j) z X T Z := by
  have l := w.right.route.2.pad (m-j-k)
  rw [show k+(m-j-k)=m-j by omega] at l
  refine ⟨w.a,w.b,w.r,w.s,w.flag,w.t₁,w.t₂,w.z₁,w.z₂,w.left.route.2,l,
    closed w.low w.high w.diskL w.diskR w.footL w.footR w.support,?_,?_⟩
  · simpa only [lastDet] using w.area
  · have e := w.moment
    rw [lastDet,reflect,project] at e
    exact e

theorem noBoundary {m : ℕ} {g : ℕ → Plan} {V : Potentials}
    (pass : full m g (bank m g V) = true)
    (ph : 0 < (g j).half) (pr : 0 < (g j).R) (short : j ≤ k) (fits : j+k ≤ m)
    (w : Boundary j k (g j).slope X T Z) (hx : 1/3 ≤ X)
    {q : ℝ} (hs : 0 ≤ 4*X-3*q) (ht : 0<T) (mom : 3*T*q=3*T*X-Z) : False :=
  eliminate pass (by omega : 2*j ≤ m) ph pr (w.toPair fits) hx hs ht mom

/-- The geometry-only link left after analytic discharge. -/
def BoundaryLink {ι κ : Type} {v : ι → Shadow.V}
    (r : Rim v κ) (f : Fan) (L : ℕ → Form) (out : P) :=
  Rooted r f.centroid → ∃ i k n, i ≤ k ∧ i+k ≤ 13 ∧
    ∃ d x y : Fin n → ℝ, 0 < (∑ j, d j) ∧
      1/3 ≤ (L i).eval f.centroid.p ∧
      3*(∑ j, d j)*(L i).eval out = ∑ j, d j*
        ((L i).eval f.centroid.p+((L i).eval f.centroid.p-x j)+((L i).eval f.centroid.p-y j)) ∧
      Nonempty (Boundary i k (plan i).slope ((L i).eval f.centroid.p)
        (∑ j, d j) (∑ j, d j*(x j+y j)))

theorem pyramid {V : Potentials} (pass : test V = true)
    {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → Shadow.V}
    {adj : ι → ι → Prop} (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j)
    (L : ℕ → Form) (out : P)
    (cut : ∀ i, Footprint ((L i).eval f.tip.p) ((L i).eval f.base) ((L i).eval out))
    (link : BoundaryLink r f L out) : False := by
  apply thirteen pass r f proper levels one L out cut
  intro root
  obtain ⟨i,k,n,h,l,d,x,y,hT,hX,mom,⟨w⟩⟩ := link root
  exact ⟨i,n,by omega,d,x,y,hT,hX,mom,⟨w.toPair l⟩⟩

end
end Lens
