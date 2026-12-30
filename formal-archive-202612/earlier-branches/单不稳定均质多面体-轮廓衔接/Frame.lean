import Orbit

namespace Border
open Shadow Lens Mesh Real
noncomputable section

def align (c u w : P) : P :=
  ⟨(-((u.x-c.x)*(w.x-c.x)+(u.y-c.y)*(w.y-c.y)))/dist2 c u,
    ((u.y-c.y)*(w.x-c.x)-(u.x-c.x)*(w.y-c.y))/dist2 c u⟩

variable {c u : P}

theorem origin (c u : P) : align c u c=O := by simp [align,O]

theorem unitRoot (h : 0 < dist2 c u) : align c u u=rootV := by
  have e : (u.x-c.x)*(u.x-c.x)+(u.y-c.y)*(u.y-c.y)=dist2 c u := by unfold dist2; ring
  simp [align,rootV,e,h.ne',mul_comm]

theorem alignDet (h : 0 < dist2 c u) (x y w : P) :
    Shadow.turn (align c u x) (align c u y) (align c u w) =
      Shadow.turn x y w / dist2 c u := by
  simp only [Shadow.turn,align]
  field_simp
  unfold dist2
  ring

theorem alignO (h : 0 < dist2 c u) (x y : P) :
    Shadow.turn O (align c u x) (align c u y) = Shadow.turn c x y / dist2 c u := by
  simpa only [origin] using alignDet h c x y

theorem alignScore (h : 0 < dist2 c u) (x y : P) :
    Shadow.slope O (align c u x) (align c u y) = Shadow.slope c x y / dist2 c u := by
  simp only [Shadow.slope,align,O,sub_zero]
  field_simp
  unfold dist2
  ring

def slack (c u : P) (a b H : ℝ) : Form :=
  let α := (a*(u.x-c.x)-b*(u.y-c.y))/dist2 c u
  let β := (a*(u.y-c.y)+b*(u.x-c.x))/dist2 c u
  ⟨α,β,H-α*c.x-β*c.y⟩

theorem evalSlack (c u : P) (a b H : ℝ) (x : P) :
    (slack c u a b H).eval x = H-dot a b (align c u x) := by
  simp only [slack,Form.eval,dot,align]
  ring

theorem evalCenter (c u : P) (a b H : ℝ) : (slack c u a b H).eval c = H := by
  simp [evalSlack,origin,dot,O]

variable {ι κ : Type} {v : ι → V} {r : Rim v κ} {t : κ} {n : ℕ}

def q (r : Rim v κ) (c : P) (t : κ) (i : ℕ) :=
  align c (pt r t) (pt r (r.next^[i] t))

theorem radius (d : Sides r c) (a : κ) : 0 < dist2 c (pt r a) := by
  have f := d.inside a
  by_cases e : (pt r a).x=c.x
  · have h : (pt r a).y≠c.y := by intro b;simp [Shadow.turn,e,b] at f
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)

structure Lap (r : Rim v κ) (c : P) (t : κ) (n : ℕ) : Prop extends Sides r c where
  size : 3≤n
  back : r.next^[n] t=t
  unique : ∀ i j : ℕ, i<n → j<n → r.next^[i] t=r.next^[j] t → i=j

theorem Lap.prev (l : Lap r c t n) (i : ℕ) (h : 0 < i) :
    r.next^[i-1] t=r.prev (r.next^[i] t) := by
  cases i with
  | zero => omega
  | succ i => rw [Function.iterate_succ_apply',l.inverse _];rfl

theorem Lap.loop (l : Lap r c t n) : Loop (q r c t) n := by
  have h := radius l.toSides t
  have id (i : ℕ) : q r c t (i+1) = align c (pt r t) (pt r (r.next (r.next^[i] t))) :=
    by rw [q,Function.iterate_succ_apply']
  refine ⟨l.size,by simp [q,l.back],?_,?_,?_,?_,?_,?_⟩
  · intro i _
    rw [id,q,alignO h]
    exact div_pos (l.inside _) h
  · intro i _ j _
    rw [id,q,q,alignDet h]
    exact div_nonneg (r.right _ _) h.le
  · intro i hi j hj ne
    rw [id,id,q,q,alignDet h,alignDet h,← add_div]
    exact div_pos (l.pair _ _ (fun e => ne (l.unique i j hi hj e))) h
  · intro i hi _
    rw [id,q,q,alignDet h,l.prev i hi]
    exact div_pos (r.ccw _) h
  · have e := l.prev n (by have := l.size; omega)
    rw [l.back] at e
    rw [id,q,q,e,alignDet h]
    exact div_pos (r.ccw t) h
  · intro i hi li e
    have ne : r.next^[i] t ≠ t := fun eq => hi.ne' (l.unique i 0 li (by omega) eq)
    have z : 0 < Shadow.turn (q r c t 0) (q r c t 1) (q r c t i) ∨
        0 < Shadow.turn (q r c t i) (q r c t (i+1)) (q r c t 0) := by
      by_cases k : r.next^[i] t=r.next t
      · right
        rw [id,q,q,alignDet h,k]
        have u := r.ccw (r.next t)
        rw [l.inverse t] at u
        exact div_pos ((rotate _ _ _).symm ▸ u) h
      left
      rw [id,q,q,alignDet h]
      exact div_pos (l.off _ _ ne k) h
    rw [e] at z
    simp [Shadow.turn] at z

theorem Lap.root (l : Lap r c t n)
    (e : ∀ a, a≠t → 0 ≤ Shadow.slope c (pt r a) (pt r (r.prev a)) ∨
                   0 ≤ Shadow.slope c (pt r a) (pt r (r.next a))) : Root (q r c t) n := by
  have h := radius l.toSides t
  refine ⟨l.loop,unitRoot h,?_⟩
  intro i hi li
  have ne : r.next^[i] t ≠ t := fun eq => hi.ne' (l.unique i 0 li (by omega) eq)
  unfold Back Ahead q
  rw [l.prev i hi,Function.iterate_succ_apply',alignScore h,alignScore h]
  exact (e _ ne).imp (fun u => div_nonneg u h.le) (fun u => div_nonneg u h.le)

end
end Border
