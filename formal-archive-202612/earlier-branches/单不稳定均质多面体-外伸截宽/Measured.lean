import Volume

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory
variable {w : ℕ → P} {n : ℕ} {f : Fan}

def measured (w : ℕ → P) (n : ℕ) (p : V) : V :=
  let d := vol w n p
  ⟨⟨total w n p ⟨1,0,0⟩ 0/d,total w n p ⟨0,1,0⟩ 0/d⟩,total w n p ⟨0,0,0⟩ 1/d⟩

theorem Base.measured (h : Base w n f) (r : Polygon w n) :
    Chord.measured w n f.tip=f.centroid := by
  have x := (h.solid r ⟨1,0,0⟩ 0).2
  have y := (h.solid r ⟨0,1,0⟩ 0).2
  have z := (h.solid r ⟨0,0,0⟩ 1).2
  simp [Chord.measured,x,y,z,Form.eval]

def chartCoord (p A B v : P) : P :=
  ⟨Shadow.turn p v B/Shadow.turn p A B,Shadow.turn p A v/Shadow.turn p A B⟩

theorem recover {p A B : P} (det : 0<Shadow.turn p A B) (v : P) :
    embed p A B (chartCoord p A B v)=v := by
  cases v
  simp only [embed,chartCoord,chart,P.mk.injEq]
  constructor
  all_goals
    field_simp
    unfold Shadow.turn
    ring

theorem unroll {p A B : P} (det : 0<Shadow.turn p A B) (w : ℕ → P) :
    lift p A B (chartCoord p A B ∘ w)=w := by
  funext i
  exact recover det _

theorem Polygon.chart {p A B : P} (r : Polygon w n) (det : 0 < Shadow.turn p A B) :
    Polygon (chartCoord p A B ∘ w) n := by
  let u := chartCoord p A B ∘ w
  have g (i j : ℕ) : D w i (w j)=Shadow.turn p A B*D u i (u j) := by
    have e := scaled p A B (u j) (u i) (u (i+1))
    simp only [u,Function.comp_apply,recover det] at e
    exact e
  refine ⟨by simp [r.last],?_,?_⟩
  · intro i hi j hj
    have e := r.side i hi j hj
    rw [g] at e
    exact nonneg_of_mul_nonneg_right e det
  · intro i hi j hj ne
    have e := r.separate i hi j hj ne
    rw [g,g,← mul_add] at e
    exact pos_of_mul_pos_right e det.le

variable {m k : ℕ} {u : ℕ → P} {p A B : P}

/-- Only two contact conditions and oriented vertex triples
are needed to recover the rear/front signs. -/
structure Tangents (w : ℕ → P) (p A B : P) (m k : ℕ) : Prop where
  polygon : Polygon w (m+k)
  start : w 0=A
  split : w m=B
  orient : 0 < Shadow.turn p A B
  rear : 0<m
  front : 0<k
  left : ∀ i, i≤m+k → 0 ≤ Shadow.turn p (w i) B
  right : ∀ i, i≤m+k → 0 ≤ Shadow.turn p A (w i)
  triple : ∀ i j, 0 < i → i<j → j<m+k → 0 < Shadow.turn A (w i) (w j)

theorem facing (u v : P) (l : 0 ≤ u.x) (h : 0 ≤ u.y)
    (a' : 0 ≤ Shadow.turn a u v) (b' : 0 ≤ Shadow.turn b u v) (g : z u<0) :
    Shadow.turn O u v ≤ 0 := by
  have eq : z u * Shadow.turn O u v =
      u.x * Shadow.turn a u v+u.y * Shadow.turn b u v := by
    simp only [z,Shadow.turn,a,b,O];ring
  exact nonpos_of_mul_nonneg_right (eq.symm ▸ add_nonneg (mul_nonneg l a') (mul_nonneg h b')) g

theorem Tangents.record (t : Tangents w p A B m k) :
    Data (chartCoord p A B ∘ w) m k := by
  let u := chartCoord p A B ∘ w
  have det := t.orient
  have first : u 0=a := by simp [u,t.start,chartCoord,a,det.ne',show Shadow.turn p A A=0 by
    simp [Shadow.turn,mul_comm]]
  have contact : u m=b := by simp [u,t.split,chartCoord,b,det.ne',show Shadow.turn p B B=0 by
    simp [Shadow.turn,mul_comm]]
  have poly := t.polygon.chart det
  have last : u (m+k)=a := poly.last.trans first
  have quad (i : ℕ) (h : i≤m+k) : 0 ≤ (u i).x ∧ 0 ≤ (u i).y :=
    ⟨div_nonneg (t.left i h) det.le,div_nonneg (t.right i h) det.le⟩
  have zeta (i : ℕ) : Shadow.turn A (w i) B=Shadow.turn p A B*z (u i) := by
    have e := scaled p A B (u 0) (u i) (u m)
    have c (j : ℕ) : embed p A B (u j)=w j := recover det _
    rw [c,c,c,first,contact,t.start,t.split] at e
    rw [e,show Shadow.turn a (u i) b=z (u i) by simp only [Shadow.turn,z,a,b];ring]
  have h := t.rear
  have l := t.front
  have after (i : ℕ) (li : m < i) (hi : i<m+k) : z (u i)<0 := by
    have g := t.triple _ _ h li hi
    rw [t.split] at g
    have e : Shadow.turn A (w i) B<0 := by unfold Shadow.turn at g ⊢;linarith only [g]
    rw [zeta] at e
    exact neg_of_mul_neg_right e det.le
  refine ⟨first,contact,last,h,l,quad,poly.side,?_,?_,?_⟩
  · intro i hi
    change 0 ≤ z (u i)
    by_cases e : i=0
    · rw [e,first,za]
    rcases hi.eq_or_lt with g|g
    · rw [g,contact,zb]
    have f := t.triple _ _ (show 0 < i by omega) g (by omega)
    rw [t.split,zeta] at f
    exact (pos_of_mul_pos_right f det.le).le
  · intro i hi li
    change z (u i) ≤ 0
    rcases hi.eq_or_lt with g|g
    · rw [← g,contact,zb]
    rcases li.eq_or_lt with e|e
    · rw [e,last,za]
    exact (after i g e).le
  · intro i hi li
    change Shadow.turn O (u i) (u (i+1)) ≤ 0
    have ca : 0 ≤ Shadow.turn a (u i) (u (i+1)) := by rw [← first];exact poly.side _ li _ (Nat.zero_le _)
    have cb : 0 ≤ Shadow.turn b (u i) (u (i+1)) := by rw [← contact];exact poly.side _ li _ (by omega)
    rcases hi.eq_or_lt with e|e
    · rw [← e,contact]
      have g := (quad (m+1) (by omega)).1
      simp [b,O,Shadow.turn,g]
    exact facing _ _ (quad i li.le).1 (quad i li.le).2 ca cb (after i e li)

end
end Chord
