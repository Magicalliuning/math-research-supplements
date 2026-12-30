import Integration

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

def spin (p : P) : P := ⟨-p.y,p.x⟩
def rotated (u : ℕ → P) (i : ℕ) := spin (u i)
def xwidth (u : ℕ → P) (n : ℕ) := width (rotated u) n
def inputArea (u : ℕ → P) (n : ℕ) := ∫ t : ℝ, width u n t
def inputMoment (u : ℕ → P) (n : ℕ) (F : Form) :=
  F.a*(∫ t : ℝ, t*xwidth u n t) + F.b*(∫ t : ℝ, t*width u n t) + F.d*inputArea u n

variable {u : ℕ → P} {n : ℕ} {p A B : P}

theorem spinD (u : ℕ → P) (i : ℕ) (c : P) :
    D (rotated u) i (spin c)=D u i c := by
  simp only [rotated,D,Shadow.turn,spin];ring

theorem Polygon.spin (r : Polygon u n) : Polygon (rotated u) n := by
  refine ⟨by simp [rotated,r.last],?_,?_⟩
  · intro i hi j hj
    rw [rotated,spinD];exact r.side i hi j hj
  · intro i hi j hj ne
    rw [rotated,rotated,spinD,spinD];exact r.separate i hi j hj ne

theorem spinBody (u : ℕ → P) (n : ℕ) (p : P) :
    Body (rotated u) n (spin p) ↔ Body u n p := by
  constructor
  · intro h
    let inv (q : P) : P := ⟨q.y,-q.x⟩
    have map (q : P) (x : Body (rotated u) n q) : Body u n (inv q) := by
      induction x with
      | vertex i hi => simpa [inv,spin,rotated] using (Body.vertex (u:=u) i hi)
      | @blend a b _ _ s lo hi x y =>
        have id : inv (mixP a b s)=mixP (inv a) (inv b) s := by
          simp only [inv,mixP,P.mk.injEq]
          constructor <;> first | trivial | ring
        rw [id];exact .blend x y s lo hi
    simpa [inv,spin] using map _ h
  intro h
  induction h with
  | vertex i hi => exact Body.vertex i hi
  | @blend a b _ _ s lo hi x y =>
    have id : spin (mixP a b s)=mixP (spin a) (spin b) s := by
      simp only [spin,mixP,P.mk.injEq];constructor <;> first | trivial | ring
    rw [id];exact .blend x y s lo hi

theorem Polygon.xmoment (r : Polygon u n) :
    6*(∫ t : ℝ, t*xwidth u n t)=mass u n a P.x := by
  unfold xwidth
  rw [r.spin.moment]
  have e := massShift r.spin.last a (Chord.spin a) ⟨0,1,0⟩
  have g : (Form.mk 0 1 0).eval=P.y := by funext x;simp [Form.eval]
  rw [g] at e
  rw [e]
  unfold mass
  simp_rw [spinD]
  rfl

theorem Polygon.moments (r : Polygon u n) (F : Form) :
    6*inputMoment u n F=mass u n a F.eval := by
  have g : mass u n a F.eval =
      F.a*mass u n a P.x+F.b*mass u n a P.y+3*F.d*area u n a := by
    unfold mass area
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _;unfold Form.eval;ring
  unfold inputMoment inputArea
  rw [g,← r.xmoment,← r.moment,← r.volume]
  ring

theorem Polygon.centre (r : Polygon u n) (pos : 0<area u n a) :
    (∫ t : ℝ, t*xwidth u n t)/inputArea u n=mean u n P.x ∧
    (∫ t : ℝ, t*width u n t)/inputArea u n=mean u n P.y := by
  have e : inputArea u n=area u n a/2 := by unfold inputArea;linarith only [r.volume]
  rw [e,mean,mean,← r.moment,← r.xmoment]
  constructor <;> field_simp <;> ring

theorem Polygon.physical (r : Polygon u n) (g : 0 < Shadow.turn p A B) :
    Polygon (lift p A B u) n := by
  have w (i j : ℕ) : D (lift p A B u) i (lift p A B u j)=Shadow.turn p A B*D u i (u j) :=
    scaled _ _ _ _ _ _
  refine ⟨congrArg (embed p A B) r.last,?_,?_⟩
  · intro i hi j hj;rw [w];exact mul_nonneg g.le (r.side _ hi _ hj)
  · intro i hi j hj ne;rw [w,w,← mul_add];exact mul_pos g (r.separate i hi j hj ne)

theorem common (u v : ℕ → P) (m n : ℕ) (t : ℝ)
    (h : ∃ x ∈ levels u m ∪ levels v n, ∃ y ∈ levels u m ∪ levels v n, x<y ∧ x≤t ∧ t≤y) :
    ∃ l ∈ levels u m ∪ levels v n, ∃ h ∈ levels u m ∪ levels v n,
      l<h ∧ (∀ y ∈ levels u m ∪ levels v n, y≤l ∨ h≤y) ∧ t ∈ Set.Icc l h := by
  obtain ⟨x,hx,y,hy,w,d,e⟩ := h
  exact cells _ _ hx hy w d e

end
end Chord
