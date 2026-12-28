import Route
namespace Lens
open Mesh Remainder Real
abbrev Rows := ℕ → Bool → ℕ → ℕ
abbrev Potentials := ℕ → Bool → Bool → Bool → Rows

def reward (h R : ℕ) (z : ℤ) (p : Params) (j i t : ℕ) :=
  let vx := ceilQ (ax h z j i*node R t) (sqR R)
  ceilQ ((p.eta:ℤ)*(1000*vx-p.beta*Q)) 1000000

def arm (h R : ℕ) (z : ℤ) (p : Params) (V : Rows) : Arm :=
  ⟨ax h z,V,reward h R z p,fun j => edge h j (j+1) z z p.beta false⟩

def table (h R j k : ℕ) (z : ℤ) (p : Params) (U V : Rows) : EndData :=
  ⟨arm h R (-z) p U,arm h R z p V,span h R j,span h R k,gap h,
   edge h j k (-z) z p.beta true⟩

def bank (m : ℕ) (g : ℕ → Plan) (V : Potentials) : Bank :=
  fun k s e => table (g k).half (g k).R k (m-k) (g k).slope ((g k).test s e)
    (V k s e false) (V k s e true)

noncomputable section
variable {h R j k : ℕ} {z w : ℤ} {X a b r s T Z : ℝ} {f : Bool}

def rate (p : Params) (X : ℝ) (f : Bool) (T Z : ℝ) :=
  (Q:ℝ)*(Z+(p.beta:ℝ)/1000*T) + if f then p.gain X else 0

theorem chargeEq (u : Place h R j) (v : Place h R k)
    (z w : ℤ) (d : ℕ) (c f : Bool) :
    (eval j k z w d c f (angle u) (angle v)).charge u.c.val v.c.val =
    (Q:ℝ)*cross (angle u) (angle v) (length u) (length v) c *
      (proj z (angle u) (length u)+proj w (angle v) (length v)+(d:ℝ)/1000) := by
  simp only [Pay.charge,eval,area,cross,proj,direction,length,tiltR,Int.cast_natCast]
  ring

theorem slackOK (u : Place h R j) (v : Place h R k) (z : ℤ) (d : ℕ) (f : Bool)
    (arrow : length v ≤ length u*cos (angle v-angle u))
    (fan : 0 ≤ length u*length v*sin (angle v-angle u)+length u*sin (angle u)-
       length v*sin (angle v)) :
    0 ≤ (eval j k z z d false f (angle u) (angle v)).slack u.c.val v.c.val := by
  unfold length at *
  cases f
  · simp only [Pay.slack,eval,Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_left arrow qp.le]
  · simp only [Pay.slack,eval,area,sine,if_true,Bool.false_eq_true,if_false]
    linarith only [mul_nonneg qp.le fan]

theorem hitOK (p : 0<h) (v : Place h R (j+1)) (z : ℤ) (d : Params) (V : Rows)
    (hit : X=proj z (angle v) (length v)) :
    Hit (arm h R z d V) v X := by
  refine ⟨_,?_,⟨markTicket p v z⟩⟩
  rw [hit]
  change (Q:ℝ)*_ = _
  unfold proj length
  ring

theorem rateEq (p : Params) (m : Move) (X T Z u x y : ℝ) :
    rate p X m.dst (T+u) (Z+u*(x+y)) =
    rate p X m.src T Z + ((Q:ℝ)*u*(x+y+p.beta/1000) +
      if m = .take then p.gain X else 0) := by
  cases m <;> simp [rate,Move.src,Move.dst] <;> ring

set_option maxHeartbeats 500000 in
theorem Route.lift (q : Route z X j a r f T Z) (ph : 0<h) (pr : 0<R)
    (p : Params) (V : Rows) (lim : a<2*π) :
    ∃ u : Place h R j, angle u=a ∧ length u=r ∧
      Trail h R (arm h R z p V) p X u f (rate p X f T Z) := by
  induction q with
  | root =>
    refine ⟨rootPlace h R pr,by simp [angle,rootPlace],rootLength pr h,?_⟩
    rw [show rate p X false 0 0=0 by simp [rate]]
    exact Trail.root _ rfl (rootLast pr h)
  | @step j a r T Z b s m old lo hi nn arrow fan hit ih =>
    obtain ⟨u,ua,ur,w⟩ := ih (lt_of_le_of_lt lo lim)
    obtain ⟨v,vb,vs⟩ := (Route.step b s m old lo hi nn arrow fan hit).locate ph pr lim
    have a₁ := meshStep ph u v ua vb lo hi
    let f' := ((arm h R z p V).dual R j u.i v.i v.c.i m).fan
    let e := eval j (j+1) z z p.beta false f' (angle u) (angle v)
    have ok : 0 ≤ e.slack u.c.val v.c.val :=
      slackOK u v z p.beta f' (by rw [vs,ur,vb,ua];exact arrow) (by rw [ur,vs,vb,ua];exact fan)
    have valid : m = .take → Hit (arm h R z p V) v X := by
      intro eq
      exact hitOK ph v z p V (by rw [vb,vs];exact hit eq)
    refine ⟨v,vb,vs,?_⟩
    have pass := Trail.add u v m w a₁.1 a₁.2 e (envelope ph u v z z p.beta false f') ok valid
    have eq : e.charge u.c.val v.c.val =
        (Q:ℝ)*cross a b r s false*(proj z a r+proj z b s+p.beta/1000) := by
      unfold e
      rw [chargeEq,ua,ur,vb,vs]
    rw [eq] at pass
    rw [rateEq]
    exact pass

end
end Lens
