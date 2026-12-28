import LiftRoute
namespace Lens
open Mesh Remainder Real
noncomputable section

/-- The closing constraints are on physical polar coordinates. No bounding
boxes, interpolation weights or normalized radii are supplied. -/
structure Closing (a b r s : ℝ) : Prop where
  lo : π < a+b
  hi : a+b < 2*π
  left : 105 ≤ 1000*r
  right : 105 ≤ 1000*s
  footA : cos (a+b)*s ≤ r
  footB : cos (a+b)*r ≤ s
  support : r*sin a+s*sin b ≤ 3*(-sin (a+b))*r*s

variable {h R j k : ℕ} {z : ℤ} {X a b r s T Z : ℝ}

def Closing.foot (q : Closing a b r s) : Foot := by
  refine ⟨G*r,G*s,G*(r*sin a),G*(s*sin b),G*(-sin (a+b)),G*cos (a+b),
    ?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left q.left gp.le]
  · linarith only [mul_le_mul_of_nonneg_left q.right gp.le]
  · linarith only [mul_le_mul_of_nonneg_left q.footA (sq_nonneg (G:ℝ))]
  · linarith only [mul_le_mul_of_nonneg_left q.footB (sq_nonneg (G:ℝ))]
  · linarith only [mul_le_mul_of_nonneg_left q.support (pow_nonneg gp.le 3)]

def closeData (ph : 0<h) (u : Place h R j) (v : Place h R k)
    (q : Closing (angle u) (angle v) (length u) (length v)) (p : Params) (z : ℤ) (L M : Rows) :
    Seal (table h R j k z p L M) u v := by
  refine ⟨q.foot,?_,?_,spanH ph u,spanH ph v,gapHolds ph u v⟩
  · apply lt_of_mul_lt_mul_right _ (stepPos ph).le
    have l := q.lo
    unfold angle at l
    linarith only [l,halfTurn ph]
  · apply lt_of_mul_lt_mul_right _ (stepPos ph).le
    have l := q.hi
    unfold angle at l
    linarith only [l,turn ph]

/-- Two physical edge chains. Their area and first moment are the
unscaled geometric sums, shared by every support interval and endpoint. -/
structure Pair (j k : ℕ) (z : ℤ) (X T Z : ℝ) where
  a : ℝ
  b : ℝ
  r : ℝ
  s : ℝ
  f : Bool
  t₁ : ℝ
  t₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ
  A : Route (-z) X j a r f t₁ z₁
  B : Route z X k b s (!f) t₂ z₂
  endEdge : Closing a b r s
  total : T=t₁+t₂+cross a b r s true
  moment : Z=z₁+z₂+cross a b r s true*(proj (-z) a r+proj z b s)

theorem assemble (p : Params) (f : Bool) (x y t₁ t₂ z₁ z₂ u : ℝ) :
    p.fee X (Q*(t₁+t₂+u)) (Q*(z₁+z₂+u*(x+y))) =
    rate p X f t₁ z₁+rate p X (!f) t₂ z₂+(Q:ℝ)*u*(x+y+p.beta/1000) := by
  cases f <;> simp [Params.fee,rate] <;> ring

theorem Pair.certify (w : Pair j k z X T Z) (ph : 0<h) (pr : 0<R) (p : Params) (L M : Rows) :
    Nonempty (Outline (table h R j k z p L M) p h R j k X (Q*T) (Q*Z)) := by
  have l := w.endEdge.hi
  obtain ⟨u,ua,ur,path⟩ := w.A.lift ph pr p L (by linarith only [w.B.bounds.1,l])
  obtain ⟨v,vb,vs,trail⟩ := w.B.lift ph pr p M (by linarith only [w.A.bounds.1,l])
  let vc := eval j k (-z) z p.beta true false (angle u) (angle v)
  have e := closeData ph u v (by rw [ua,vb,ur,vs]; exact w.endEdge) p z L M
  refine ⟨⟨u,v,w.f,_,_,vc,path,trail,e,envelope ph u v (-z) z p.beta true false,?_⟩⟩
  unfold vc
  rw [chargeEq,ua,ur,vb,vs]
  apply (congrArg₂ (fun t z : ℝ => p.fee X (Q*t) (Q*z)) w.total w.moment).trans
  exact assemble p w.f _ _ _ _ _ _ _

theorem profiles {m : ℕ} {g : ℕ → Plan} (V : Potentials)
    (ph : 0 < (g j).half) (pr : 0 < (g j).R)
    (w : Pair j (m-j) (g j).slope X T Z) :
    Nonempty (Profiles m g (bank m g V) j X (Q*T) (Q*Z)) := by
  classical
  exact ⟨fun a b => Classical.choice (w.certify ph pr ((g j).test a b)
    (V j a b false) (V j a b true))⟩

theorem eliminate {m : ℕ} {g : ℕ → Plan} {V : Potentials}
    (pass : full m g (bank m g V) = true) (hj : 2*j ≤ m)
    (ph : 0 < (g j).half) (pr : 0 < (g j).R)
    (w : Pair j (m-j) (g j).slope X T Z) (hx : 1/3 ≤ X)
    {q : ℝ} (support : 0 ≤ 4*X-3*q) (hT : 0<T)
    (moment : 3*T*q=3*T*X-Z) : False := by
  obtain ⟨p⟩ := profiles V ph pr w
  exact impossible pass hj p hx support (mul_pos qp hT)
    (by linarith only [congrArg (fun t => (Q:ℝ)*t) moment])

end
end Lens
