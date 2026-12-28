import Axes
import WitnessData
namespace Attain
open Shadow Chord
open Pyramid (Point)
noncomputable section

abbrev Model := Pyramid.Data
abbrev size := Pyramid.n
abbrev next := Pyramid.succ
abbrev point := Pyramid.v
def toV (p : Point) : V := ⟨⟨(Pyramid.x p:ℝ),-(Pyramid.y p:ℝ)⟩,Pyramid.z p⟩
def tip (p : Model) := toV p.top
def atBase (p : Model) (i : ℕ) : P := (toV (point p i)).p
def rim (p : Model) (i : ℕ) : P := atBase p (if i = size p then 0 else i)
def centre (g : Point) (d : ℤ) : V :=
  ⟨⟨(Pyramid.x g:ℝ)/d,-(Pyramid.y g:ℝ)/d⟩,(Pyramid.z g:ℝ)/d⟩

structure Data (p : Model) (g : Point) (d : ℤ) (r : ℕ) : Prop where
  polygon : Pyramid.isBase p = true
  centroid : Pyramid.clears p g d = true
  signs : Pyramid.strict p g d r = true

variable {p : Model} {g : Point} {d : ℤ} {r i j : ℕ}

theorem facets (h : Data p g d r) :
    3 ≤ size p ∧ 0 < (tip p).z ∧
    ∀ i < size p, 0 < Pyramid.w p i ∧
      ∀ j < size p, j=i ∨ j=next p i ∨
      0 < Pyramid.across (point p i) (point p (next p i)) (point p j) := by
  have f := h.polygon
  simp only [Pyramid.isBase,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Pyramid.rim,List.mem_range,Bool.or_eq_true,beq_iff_eq] at f
  refine ⟨f.1.1.1,?_,fun i hi => ⟨(f.2 i hi).1,?_⟩⟩
  · change 0 < (Pyramid.z p.top:ℝ)
    exact_mod_cast f.1.2
  intro j hj
  rcases (f.2 i hi).2 j hj with (u|v)|w
  · exact .inl u
  · exact .inr (.inl v)
  exact .inr (.inr w)

theorem validNext (hi : i < size p) : next p i < size p :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt hi)

theorem advance (hi : i < size p) : next p i = i+1 ∨ (i+1=size p ∧ next p i=0) := by
  by_cases l : i+1 < size p
  · exact .inl (Nat.mod_eq_of_lt l)
  have e : i+1=size p := by omega
  exact .inr ⟨e,by rw [next,Pyramid.succ,e,Nat.mod_self]⟩

theorem atVert (hi : i < size p) : rim p i=atBase p i := by rw [rim,if_neg hi.ne]

theorem atNext (hi : i < size p) : rim p (i+1)=atBase p (next p i) := by
  rcases advance hi with h|⟨h,k⟩
  · rw [← h,atVert (validNext hi)]
  rw [rim,h,if_pos rfl,k]

theorem turn (a b c : Point) :
    Shadow.turn (toV c).p (toV a).p (toV b).p = (Pyramid.across a b c:ℝ) := by
  simp only [Shadow.turn,toV,Pyramid.across]
  push_cast;ring

theorem side (hi : i < size p) (j : ℕ) :
    Border.D (rim p) i (atBase p j) =
      (Pyramid.across (point p i) (point p (next p i)) (point p j):ℝ) := by
  rw [Border.D,atVert hi,atNext hi]
  exact turn _ _ _

theorem face (h : Data p g d r) (hi : i<size p) (hj : j<size p) :
    0 ≤ Border.D (rim p) i (atBase p j) ∧
    (j≠i → j≠next p i → 0 < Border.D (rim p) i (atBase p j)) := by
  rw [side hi]
  rcases ((facets h).2.2 i hi).2 j hj with e|e|pos
  · subst j;simp [Pyramid.across]
  · subst j;simp [Pyramid.across,mul_comm]
  have w : 0 < (Pyramid.across (point p i) (point p (next p i)) (point p j):ℝ) := by
    exact_mod_cast pos
  exact ⟨w.le,fun _ _ => w⟩

theorem poly (h : Data p g d r) : Polygon (rim p) (size p) := by
  have n := (facets h).1
  have close : rim p (size p) = rim p 0 := by
    rw [atVert (show 0 < size p by omega),rim,if_pos rfl]
  refine ⟨close,?_,?_⟩
  · intro i hi j hj
    rcases hj.eq_or_lt with e|l
    · rw [e,close,atVert (show 0 < size p by omega)]
      exact (face h hi (by omega : 0 < size p)).1
    rw [atVert l];exact (face h hi l).1
  · intro i hi j hj ne
    rw [atVert hj,atNext hj]
    have a := face h hi hj
    have b := face h hi (validNext hj)
    by_cases no : j=next p i
    · exact add_pos_of_nonneg_of_pos a.1 (b.2
        (by rcases advance hi with _|⟨_,_⟩ <;> rcases advance hj with _|⟨_,_⟩ <;> omega)
        (by rcases advance hj with _|⟨_,_⟩ <;> omega))
    exact add_pos_of_pos_of_nonneg (a.2 ne.symm no) b.1

theorem wedge (hi : i<size p) :
    Border.D (rim p) i Lens.O = (Pyramid.w p i:ℝ) := by
  rw [Border.D,atVert hi,atNext hi]
  simp only [Shadow.turn,Lens.O,atBase,toV,Pyramid.w,Pyramid.across,Pyramid.x,Pyramid.y,next,point]
  push_cast;ring

end
end Attain
