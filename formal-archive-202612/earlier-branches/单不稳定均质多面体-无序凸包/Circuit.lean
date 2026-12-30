import Wheel
import EuclideanBounds

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section


structure Lifts {ι : Type} (S : Set Plane) (v : ι → V) where
  i : sites S → ι
  lift : ∀ x, (v (i x)).p=pp x
  within : ∀ j, xy (v j).p ∈ convexHull ℝ S

variable {S : Set Plane} {ι : Type} {v : ι → V} {n : ℕ}

def Wheel.rim (d : Wheel S) (fin : S.Finite) (dim : full S) (l : Lifts S v) :
    Rim v (sites S) where
  i := l.i
  prev := d.prev
  next := d.next
  different := by
    intro a b e
    apply Subtype.ext
    apply ppInj
    rw [← l.lift,← l.lift,e]
  ccw := by
    obtain ⟨p,h⟩ := d.centre fin dim
    intro a
    rw [l.lift,l.lift,l.lift]
    exact d.positive h a
  left := by
    intro a j
    rw [l.lift,l.lift]
    have e := d.support fin (d.prev a) _ (l.within j)
    rw [d.forth] at e
    exact e
  right := by
    intro a j
    rw [l.lift,l.lift]
    exact d.support fin a _ (l.within j)

theorem Wheel.rimSides (d : Wheel S) (fin : S.Finite) (dim : full S) (l : Lifts S v) :
    ∃ c : P, Sides (d.rim fin dim l) c := by
  have e (a : sites S) : pt (d.rim fin dim l) a=pp a := l.lift a
  obtain ⟨p,h⟩ := d.centre fin dim
  refine ⟨pp p,?_,?_⟩
  · intro a;rw [e,e,← Border.rotate];exact h a
  intro a b ne nc;rw [e,e,e];exact d.edge a b ne nc

structure Circuit (S : Set Plane) (n : ℕ) extends Wheel S where
  fin : S.Finite
  dim : full S
  size : 3≤n
  last : ∀ a, next^[n] a=a
  unique : ∀ a i j, i<n → j < n → next^[i] a=next^[j] a → i=j
  reach : ∀ a b, ∃ i, i<n ∧ next^[i] a=b

theorem circuit [Fintype (sites S)] (fin : S.Finite) (dim : full S) :
    Nonempty (Circuit S (Fintype.card (sites S))) := by
  obtain ⟨d⟩ := buildWheel fin dim
  let v (x : sites S) : V := ⟨pp x,0⟩
  let l : Lifts S v := ⟨id,fun _ => rfl,fun j => subset_convexHull ℝ S (sitesSub j.property)⟩
  obtain ⟨c,h⟩ := d.rimSides fin dim l
  exact ⟨d,fin,dim,large fin dim,fun a => (h.lap a).back,fun a => (h.lap a).unique,
    fun a b => (h.lap a).reach b⟩

def Circuit.walk (d : Circuit S n) (a : sites S) (i : ℕ) : P := pp (d.next^[i] a)

theorem Circuit.corner (d : Circuit S n) (a : sites S) (i j : ℕ)
    (hi : 0 < i) (hij : i < j) (hj : j<n) :
    0<det a (d.next^[i] a) (d.next^[j] a) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step : 0<det a (d.next^[j] a) (d.next^[j+1] a) := by
      rw [cycle,Function.iterate_succ_apply']
      apply d.edge
      · intro h
        have e := d.unique a 0 j (by omega) (by omega) h
        omega
      intro h
      rw [← Function.iterate_succ_apply' d.next] at h
      have e := d.unique a 0 (j+1) (by omega) hj h
      omega
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with h|h
    · rw [h];exact step
    exact Unordered.advance d.fin a _ _ _ (ih h (by omega)) step

theorem Circuit.poly (d : Circuit S n) (a : sites S) : Polygon (d.walk a) n := by
  refine ⟨by simp [walk,d.last],?_,?_⟩
  · intro i _ j _
    rw [D,← Border.rotate,walk,walk,Function.iterate_succ_apply']
    exact d.side _ _
  let v (x : sites S) : V := ⟨pp x,0⟩
  let l : Lifts S v := ⟨id,fun _ => rfl,fun j => subset_convexHull ℝ S (sitesSub j.property)⟩
  obtain ⟨c,h⟩ := d.rimSides d.fin d.dim l
  intro i hi j hj ne
  rw [D,D,← Border.rotate,← Border.rotate (d.walk a i) (d.walk a (i+1)) (d.walk a (j+1))]
  simp only [walk,Function.iterate_succ_apply']
  exact h.pair (d.next^[i] a) (d.next^[j] a) (fun e => ne (d.unique a _ _ hi hj e))

def Circuit.fan (d : Circuit S n) (a : sites S) (t : V) (high : 0<t.z) : Fan where
  n := n-2
  a := fun _ => pp a
  b := fun i => d.walk a (i.val+1)
  d := fun i => d.walk a (i.val+2)
  tip := t
  high := high
  oriented := by
    intro i
    exact d.corner a (i.val+1) (i.val+2) (by omega) (by omega) (by omega)
  nonempty := ⟨⟨0,by have := d.size;omega⟩⟩

theorem Circuit.base (d : Circuit S n) (a : sites S) (t : V) (high : 0<t.z) :
    Base (d.walk a) n (d.fan a t high) :=
  ⟨by change n=n-2+2;have := d.size;omega,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Circuit.pointsEq (d : Circuit S n) (a : sites S) :
    points (d.walk a) n = sites S := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact (d.next^[i.val] a).property
  intro hp
  obtain ⟨i,hi,e⟩ := d.reach a ⟨p,hp⟩
  exact ⟨⟨i,by omega⟩,congrArg Subtype.val e⟩

end
end Unordered
