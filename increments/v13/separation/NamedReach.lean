import SupportCover
import ListedTrees

/-!
The same named four-step centers work for every root placement on a
path. The analogous formula applies to every one-leaf extension tested
here, in particular to all eleven fixed parent strings.
-/
open V13.Orbit V13.FanCover V13.Separation Set
noncomputable section
namespace V13.LongAxis
variable {p : Parent} {r : Node} {X : Node → E}

def threeScales (X : Node → E) (r : Node) (long : Bool) :=
  ∀ u x : E, x ∈ hull X → ∃ i : Node, inner ℝ u x ≤ inner ℝ u (X i) ∧
    ∀ s ∈ markSets r long, ∃ a ∈ s.2, walk X a i s.1 ∧
      envelope s.1 u (X a) (inner ℝ u x)

theorem markedCovers (ok : V13.Separation.allowed X r p) {long : Bool}
    (check : ∀ i, (markSets r long).all (fun s => hits p s.2 s.1 i) = true) :
    threeScales X r long := by
  intro u x hx
  obtain ⟨i,h⟩ := viaCorner r hx u
  refine ⟨i,h,fun s hs => ?_⟩
  obtain ⟨m,mk,memM⟩ := hitsIndex (List.all_eq_true.mp (check i) s hs)
  have mr : r ∈ s.2 := by
    simp only [markSets,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> simp
  have v : p^[m] i ∈ segment p s.1 i := mem.mpr ⟨m,mk,rfl⟩
  rcases fromSegment ok v with w|w
  · exact ⟨r,mr,w,(walkEnvelope w u).mono h⟩
  exact ⟨_,memM,w,(walkEnvelope w u).mono h⟩

theorem paths (k : Fin 7) (ok : V13.Separation.allowed X (pathRoot k) (toward k)) :
    threeScales X (pathRoot k) true := markedCovers ok (pathMarks k)

theorem forks (a : Attach) (r : Node) (ok : V13.Separation.allowed X r (twig a r)) :
    threeScales X r false := markedCovers ok (forkMarks a r)

theorem listMove (t : Case) (ok : V13.Separation.allowed X 0 (listed t)) :
    V13.Separation.allowed (X ∘ iso t) (origin t) (twig (attachment t) (origin t)) := by
  intro i n
  have h : iso t i ≠ 0 := by
    rw [← show iso t (origin t)=0 from (relabel t).1]
    exact (iso t).injective.ne n
  rw [Function.comp_apply,Function.comp_apply,iso_eq]
  exact ok _ h

theorem listedScales (t : Case) (ok : V13.Separation.allowed X 0 (listed t)) :
    threeScales (X ∘ iso t) (origin t) false :=
  forks (attachment t) (origin t) (listMove t ok)

theorem namedFour {long : Bool} (h : threeScales X r long) (u x : E) (hx : x ∈ hull X) :
    ∃ i ∈ ([r,4,if long then 8 else 7] : List Node),
      envelope 4 u (X i) (inner ℝ u x) := by
  obtain ⟨j,_,all⟩ := h u x hx
  obtain ⟨i,hi,_,w⟩ := all (4,[r,4,if long then 8 else 7]) (by simp [markSets])
  exact ⟨i,hi,w⟩

theorem namedSix {long : Bool} (h : threeScales X r long) (u x : E) (hx : x ∈ hull X) :
    envelope 6 u (X r) (inner ℝ u x) ∨ envelope 6 u (X 6) (inner ℝ u x) := by
  obtain ⟨j,_,all⟩ := h u x hx
  obtain ⟨i,hi,_,w⟩ := all (6,[r,6]) (by simp [markSets])
  change i ∈ ([r,6]:List Node) at hi
  rcases List.mem_cons.mp hi with e|e
  · subst i;exact Or.inl w
  have eq : i=6 := List.mem_singleton.mp e
  subst i;exact Or.inr w

end V13.LongAxis
#print axioms V13.LongAxis.paths
#print axioms V13.LongAxis.forks
#print axioms V13.LongAxis.listedScales
#print axioms V13.LongAxis.namedFour
#print axioms V13.LongAxis.namedSix
