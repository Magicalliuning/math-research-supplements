import FlatPivot

/-!
An exact extremal test for each rooted map in the normalized cube.
The planar branch retains the lift inequalities. No tree list, supporting
combinatorics or asserted numerical lower bound enters the equivalence.
-/

noncomputable section
namespace V13.Orbit.Extreme
variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

def spatial (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ z ∈ positiveMetrics, tr z = 1 ∧ valid v r p z ∧ pinned v r p z

def planar (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ a b c : E, a ≠ 0 ∧ b ≠ 0 ∧ inner ℝ a b = 0 ∧ generates a b c ∧
    tr (shadow a b) = 1 ∧ flatSteps v r p a b ∧ fixedPlane v r p a b ∧ heightLP v r p a b c

def possible (v : ι → E) (r : ι) (p : ι → ι) :=
  spatial v r p ∨ planar v r p

theorem allowedMetric {z : Six} (pos : z ∈ positiveMetrics) (ok : valid v r p z) :
    ¬excludes v r p := by
  rintro ⟨s,q,_,nn,t,ray⟩
  apply (rayToTest t ray z pos).not_ge
  apply Finset.sum_nonpos
  exact fun i h => mul_nonpos_of_nonneg_of_nonpos (nn i h).2 (ok i (nn i h).1)

variable [Fintype ι]

theorem byTree (bx : box v r) (tree : rooted r p) :
    ¬excludes v r p ↔ possible v r p := by
  constructor
  · intro good
    obtain ⟨z,pos,ok⟩ := failMetric good
    obtain ⟨y,m⟩ := maximize pos (show valid v r p z from ok)
    by_cases full : y ∈ positiveMetrics
    · exact Or.inl ⟨y,full,m.1.1,m.1.2.2,fiveTight m full⟩
    obtain ⟨a,b,c,na,nb,ab,span,rfl⟩ := twoAxes bx tree m.1 full
    have sat : flatSteps v r p a b := by
      intro i n
      have h := m.1.2.2 i n
      rw [testRow,shadowEval] at h
      exact h
    exact Or.inr ⟨a,b,c,na,nb,ab,span,m.1.1,sat,twoTight m na nb ab,
      (linearLift span na sat).mp good⟩
  rintro (⟨z,h,_,w,_⟩|⟨a,b,c,na,_,_,span,_,sat,_,lift⟩)
  · exact allowedMetric h w
  exact (linearLift span na sat).mpr lift

theorem returnToSolid (bx : box v r) (tree : rooted r p) (yes : possible v r p) :
    ∃ m ≤ Fintype.card ι, attainable m :=
  recover bx tree ((byTree bx tree).mpr yes)

def witness (n : ℕ) :=
  ∃ (r : Fin n) (p : Fin n → Fin n) (v : Fin n → E),
    rooted r p ∧ box v r ∧ possible v r p

theorem atMost (n : ℕ) : minimum ≤ n ↔ witness n := by
  rw [← not_lt,through]
  constructor
  · intro h
    unfold cleared at h
    push Not at h
    obtain ⟨r,p,t,v,b,no⟩ := h
    exact ⟨r,p,v,t,b,(byTree b t).mp no⟩
  rintro ⟨r,p,v,t,b,yes⟩ all
  exact (byTree b t).mpr yes (all r p t v b)

theorem exactly13 : minimum = 13 ↔ witness 13 ∧ ¬witness 12 := by
  rw [← atMost,← atMost];omega

theorem exactly14 : minimum = 14 ↔ ¬witness 13 := by
  rw [← atMost]
  have h := interval.2
  omega

theorem path (k : Fin 7) {v : Fin 13 → E} (b : box v (pathRoot k)) :
    ¬excludes v (pathRoot k) (toward k) ↔ possible v (pathRoot k) (toward k) :=
  byTree b ⟨depth k,fun i n => by rw [closer k i n];omega⟩

theorem pathSolid (k : Fin 7) {v : Fin 13 → E} (b : box v (pathRoot k))
    (h : possible v (pathRoot k) (toward k)) : minimum ≤ 13 :=
  fromPathFailure k b ((path k b).mpr h)

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.byTree
#print axioms V13.Orbit.Extreme.returnToSolid
#print axioms V13.Orbit.Extreme.atMost
#print axioms V13.Orbit.Extreme.exactly13
#print axioms V13.Orbit.Extreme.exactly14
#print axioms V13.Orbit.Extreme.path
#print axioms V13.Orbit.Extreme.pathSolid
