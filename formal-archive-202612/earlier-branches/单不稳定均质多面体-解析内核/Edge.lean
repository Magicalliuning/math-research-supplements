import Angles
namespace Lens
open Mesh Remainder Real

def edge (h j k : ℕ) (z w : ℤ) (b : ℕ) (c : Bool) (i l : ℕ) : Edge :=
  let t := stride h
  let a := radius h j i
  let e := (radius h k l).flip
  let d := (a.prod e).prod (arc h i l c)
  let r := flat (neg (num 1))
  ⟨fix t ((d.prod a).prod (dir h i z)) 4 2 (normB z),
   fix t ((d.prod e).prod (dir h l w).flip) 2 4 (normB w),
   fix t (d.prod (flat (tilt b))) 2 2 (tilt b),
   fix t (a.prod (dot h i l)) 2 1 (num 1),
   fix t (e.prod r) 0 1 (num 1),
   fix t d 2 2 (num 1),
   fix t (a.prod (rise h i)) 2 0 (num 1),
   fix t ((e.prod (rise h l).flip).prod r) 0 2 (num 1)⟩

def ax (h : ℕ) (z : ℤ) (j i : ℕ) :=
  fix (stride h) ((radius h j i).prod (dir h i z)) 2 0 (normB z)

noncomputable section
def area (j k : ℕ) (c : Bool) : Plane := fun x y => A j x*A k y*sine c x y
def eval (j k : ℕ) (z w : ℤ) (b : ℕ) (c f : Bool) (x y : ℝ) : Pay :=
  let d := area j k c x y
  ⟨Q*(d*A j x*direction (tiltR z) x y),Q*(d*A k y*direction (tiltR w) y x),Q*(d*tiltR b),
   if f then (Q:ℝ)*d else 0,
   if f then (Q:ℝ)*(A j x*sin x) else (Q:ℝ)*(A j x*cos (y-x)),
   if f then (Q:ℝ)*(A k y*sin y*(-1)) else (Q:ℝ)*(A k y*(-1))⟩

variable {h R j k i l : ℕ} {x y : ℝ}

theorem ampH (p : 0 < h) (hi : i ≤ 4*h) (j : ℕ) :
    Valid (amp j) (radius h j i) (theta h i) y 1 1 0 :=
  radiusV j (coordH p i) (coordSize p hi)

theorem dirH (p : 0 < h) (hi : i ≤ 4*h) (z : ℤ) :
    Valid (direction (tiltR z)) (dir h i z) (theta h i) y (bias (tiltR z)) 1 0 :=
  directionV (tiltH z) (snH p hi) (csH p hi)

theorem riseH (p : 0 < h) (hi : i ≤ 4*h) :
    Valid vertical (rise h i) (theta h i) y 1 1 0 :=
  verticalV (snH p hi) (csH p hi)

theorem arcH (p : 0 < h) (hi : i ≤ 4*h) (hl : l ≤ 4*h) (c : Bool) :
    Valid (sine c) (arc h i l c) (theta h i) (theta h l) 1 1 1 := by
  cases c
  · exact sineV false (gapH p hi hl).1 (gapH p hi hl).2
  · exact sineV true (wrapH p i l).1 (wrapH p i l).2

theorem dotH (p : 0 < h) (hi : i ≤ 4*h) (hl : l ≤ 4*h) :
    Valid cosine (dot h i l) (theta h i) (theta h l) 1 1 1 :=
  cosineV (gapH p hi hl).1 (gapH p hi hl).2

theorem negOne : Valid (fun _ _ => -1) (flat (neg (num 1))) x y 1 0 0 :=
  validFlat one.neg (by norm_num)

theorem betaH (b : ℕ) : Valid (fun _ _ => tiltR b) (flat (tilt b)) x y (tiltR b) 0 0 :=
  validFlat (tiltH b) (le_of_eq (abs_of_nonneg (by unfold tiltR; positivity)))

theorem areaH (p : 0 < h) (hi : i ≤ 4*h) (hl : l ≤ 4*h) (j k : ℕ) (c : Bool) :
    Valid (area j k c)
      (((radius h j i).prod (radius h k l).flip).prod (arc h i l c))
      (theta h i) (theta h l) 1 2 2 := by
  have t := ((ampH (y:=theta h l) p hi j).prod (ampH p hl k).flip).prod (arcH p hi hl c)
  norm_num at t
  exact t

def receipt {F : Plane} {js : ℕ → ℕ → J} {m n : ℕ} {mass : B} {L : ℝ}
    (p : 0 < h) (s : Place h R j) (t : Place h R k)
    (r : ∀ i l, i ≤ 4*h → l ≤ 4*h → Valid F (js i l) (theta h i) (theta h l) L m n)
    (v : Has mass L) :
    Ticket s.t t.t ((Q:ℝ)*F (angle s) (angle t))
      (fun i l => fix (stride h) (js (s.ang i) (t.ang l)) m n mass) := by
  rw [← axisAt s,← axisAt t]
  exact ticket (F:=F) (js:=fun i l => js (s.ang i) (t.ang l))
    (fun i l => by rw [axisCorner,axisCorner]; exact r _ _ (small s i) (small t l))
    (strideH p) v (axisH p s) (axisH p t) s.t t.t

def nullTicket (x y : ℝ) : Ticket x y 0 (fun _ _ => 0) := by
  have v := constS (k:=4) 0 (A:=0) (by simp)
  refine ⟨_,_,_,_,_,_,_,_,v.bi,rfl,?_⟩
  intro i l
  simp [adjust,dx,dy]
  change max 0 (-(deriv (fun t => deriv (fun _ : ℝ => (0:ℝ)) t) (bit l))) / 8 ≤ 0
  simp

set_option maxHeartbeats 900000 in
def envelope (p : 0 < h) (s : Place h R j) (t : Place h R k)
    (z w : ℤ) (b : ℕ) (c f : Bool) :
    Envelope s.t t.t (eval j k z w b c f (angle s) (angle t))
      (fun a d => edge h j k z w b c (s.ang a) (t.ang d)) f := by
  let J₀ (i l : ℕ) := ((radius h j i).prod (radius h k l).flip).prod (arc h i l c)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine receipt (F:=fun x y => area j k c x y*A j x*direction (tiltR z) x y)
      (js:=fun i l => ((J₀ i l).prod (radius h j i)).prod (dir h i z))
      (m:=4) (n:=2) p s t ?_ (normH z)
    intro i l hi hl
    have a := ((areaH p hi hl j k c).prod (ampH p hi j)).prod (dirH p hi z)
    norm_num at a ⊢
    exact a
  · refine receipt (F:=fun x y => area j k c x y*A k y*direction (tiltR w) y x)
      (js:=fun i l => ((J₀ i l).prod (radius h k l).flip).prod (dir h l w).flip)
      (m:=2) (n:=4) p s t ?_ (normH w)
    intro i l hi hl
    have a := ((areaH p hi hl j k c).prod (ampH p hl k).flip).prod (dirH p hl w).flip
    norm_num at a ⊢
    exact a
  · refine receipt (F:=fun x y => area j k c x y*tiltR b)
      (js:=fun i l => (J₀ i l).prod (flat (tilt b)))
      (m:=2) (n:=2) p s t ?_ (tiltH b)
    intro i l hi hl
    have a := (areaH p hi hl j k c).prod (betaH b)
    norm_num at a ⊢
    exact a
  · cases f
    · exact nullTicket _ _
    · refine receipt (F:=area j k c) (js:=J₀) (m:=2) (n:=2) p s t ?_ one
      intro i l hi hl
      norm_num
      exact areaH p hi hl j k c
  · cases f
    · refine receipt (F:=fun x y => A j x*cosine x y)
        (js:=fun i l => (radius h j i).prod (dot h i l))
        (m:=2) (n:=1) p s t ?_ one
      intro i l hi hl
      have a := (ampH p hi j).prod (dotH p hi hl)
      norm_num at a ⊢
      exact a
    · refine receipt (F:=fun x _ => A j x*sin x)
        (js:=fun i _ => (radius h j i).prod (rise h i))
        (m:=2) (n:=0) p s t ?_ one
      intro i l hi _
      have a := (ampH (y:=theta h l) p hi j).prod (riseH p hi)
      norm_num at a ⊢
      exact a
  · cases f
    · refine receipt (F:=fun _ y => A k y*(-1))
        (js:=fun _ l => (radius h k l).flip.prod (flat (neg (num 1))))
        (m:=0) (n:=1) p s t ?_ one
      intro i l _ hl
      have a := (ampH (y:=theta h i) p hl k).flip.prod negOne
      norm_num at a ⊢
      exact a
    · refine receipt (F:=fun _ y => A k y*sin y*(-1))
        (js:=fun _ l => ((radius h k l).flip.prod (rise h l).flip).prod (flat (neg (num 1))))
        (m:=0) (n:=2) p s t ?_ one
      intro i l _ hl
      have a := ((ampH (y:=theta h i) p hl k).flip.prod (riseH p hl).flip).prod negOne
      norm_num at a ⊢
      exact a

theorem plusComm (a b : B) : plus a b = plus b a := by
  unfold plus
  rw [add_comm a.l b.l,add_comm a.h b.h]

theorem fixFlip (a : J) (s u : B) : fix s a 2 0 u = fix s a.flip 0 2 u := by
  unfold fix J.flip
  rw [plusComm (pos (neg a.xx)) (pos (neg a.yy))]

def markTicket (p : 0 < h) (t : Place h R j) (z : ℤ) :
    Ticket 0 t.t ((Q:ℝ)*(A j (angle t)*direction (tiltR z) (angle t) 0))
      (fun _ b => ax h z j (t.ang b)) := by
  let u : Axis := ⟨0,0⟩
  have hu : |u.h| ≤ step h := by simpa [u] using (stepPos p).le
  simp only [ax,fixFlip]
  rw [← axisAt t]
  refine ticket (F:=fun x y => A j y*direction (tiltR z) y x)
    (js:=fun _ b => ((radius h j (t.ang b)).prod (dir h (t.ang b) z)).flip)
    (m:=0) (n:=2) ?_ (strideH p) (normH z) hu (axisH p t) 0 t.t
  intro i b
  rw [axisCorner]
  have a := ((ampH (y:=u.atP (bit i)) p (small t b) j).prod (dirH p (small t b) z)).flip
  norm_num at a ⊢
  exact a

end
end Lens
