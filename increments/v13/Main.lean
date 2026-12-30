import Simultaneous

open MeasureTheory Set
noncomputable section
namespace V13

/-- Exact n-vertex problem. Vertices are the extreme points of the convex
hull and density is uniform with respect to Euclidean volume. -/
def attainable (n : ℕ) :=
  ∃ v : Fin n → E, Shape v ∧ centroid (hull v) ∈ interior (hull v) ∧
    ∃! x, unstable (hull v) (centroid (hull v)) x

/-- There is at most one vertex for which all potential parents have
been eliminated. Both the exception and the parents may depend on s. -/
def passes {ι : Type} (v : ι → E) (s : Finset Tile) :=
  ∃ r, ∀ i, i ≠ r → ∃ j, j ≠ i ∧ survives v s i j

theorem criterion {ι : Type} [Fintype ι] {v : ι → E} (h : Shape v) :
    (∃! x, unstable (hull v) (centroid (hull v)) x) ↔
      ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) → passes v s := by
  constructor
  · rintro ⟨x,hu,unique⟩ s ps _
    obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hu).1
    have m : monoAt (hull v) (v r) := fun y => ⟨unique y, by rintro rfl; exact hu⟩
    obtain ⟨p,hp⟩ := works_of_mono h m
    exact ⟨r,fun i hi => ⟨p i,(hp i hi).1,(hp i hi).2.survivesPack ps⟩⟩
  · intro all
    obtain ⟨s,ps,small,graph⟩ := exactGraph h
    obtain ⟨r,hr⟩ := all s ps small
    have w (i) : ∃ j, i ≠ r → j ≠ i ∧ arrow v i j := by
      by_cases ne : i = r
      · exact ⟨i,fun no => (no ne).elim⟩
      obtain ⟨j,d,surv⟩ := hr i ne
      exact ⟨j,fun _ => ⟨d,(arrow_iff h i j).mpr ((graph i j).mp surv)⟩⟩
    choose p hp using w
    have m := mono_of_works h (p := p) (r := r) hp
    exact ⟨v r,(m _).mpr rfl,fun y hy => (m y).mp hy⟩

/-- No integrals, faces, roots, or tree list are supplied to the right side. -/
theorem reduction (n : ℕ) : attainable n ↔
    ∃ v : Fin n → E, Shape v ∧
      ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) → passes v s := by
  constructor
  · rintro ⟨v,h,_,m⟩
    exact ⟨v,h,(criterion h).mp m⟩
  · rintro ⟨v,h,p⟩
    exact ⟨v,h,h.body.inside,(criterion h).mpr p⟩

/-- A fixed family of arrows, on a path or a branching tree. -/
theorem fixedMap {ι : Type} [Fintype ι] {v : ι → E} (h : Shape v) (r : ι) (p : ι → ι) :
    (monoAt (hull v) (v r) ∧ ∀ i, i ≠ r →
      p i ≠ i ∧ blocked (centroid (hull v)) (v i) (v (p i))) ↔
    ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) →
      ∀ i, i ≠ r → p i ≠ i ∧ survives v s i (p i) := by
  constructor
  · rintro ⟨_,par⟩ s ps _ i ne
    exact ⟨(par i ne).1,((arrow_iff h _ _).mpr (par i ne).2).survivesPack ps⟩
  · intro all
    obtain ⟨s,ps,small,graph⟩ := exactGraph h
    have par := all s ps small
    have good (i) (ne : i ≠ r) := (graph i (p i)).mp (par i ne).2
    exact ⟨mono_of_works h (p := p) (r := r)
      (fun i ne => ⟨(par i ne).1,(arrow_iff h _ _).mpr (good i ne)⟩),
      fun i ne => ⟨(par i ne).1,good i ne⟩⟩

end V13
