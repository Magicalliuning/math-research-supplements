import TenReduction
import Through
open Set
noncomputable section
namespace V13.BranchTen

theorem noLoops : ∀ j, ∀ i : Fin 10, i ≠ 0 → (residual j i).val < i.val := by
  decide +kernel

theorem tree (j : Fin 124) : Orbit.rooted 0 (residual j) :=
  ⟨Fin.val,noLoops j⟩

def realizations (j : Fin 124) :=
  ∃ v : Fin 10 → E, Shape v ∧ ∀ i, i ≠ 0 → blocked (centroid (hull v))
    (v i) (v (residual j i))

theorem concrete (j : Fin 124) :
    Family.reject 9 (residual j) ↔ ¬realizations j := by
  constructor
  · rintro fail ⟨v,h,steps⟩
    have w : works v 0 (residual j) := by
      intro i n
      have ne : residual j i ≠ i := by
        intro e; have lt := noLoops j i n; rw [e] at lt; exact lt_irrefl _ lt
      exact ⟨ne,(arrow_iff h _ _).mpr (steps i n)⟩
    apply fail v h id Function.injective_id (mono_of_works h w)
    intro i
    by_cases n : i=0
    · have zero : ∀ k, residual k 0 = 0 := by decide +kernel
      subst i;rw [zero];exact edge_self _ _
    exact (step_iff _ _ _).mp (steps i n)
  intro no v h l inj _ edges
  let u := v ∘ l
  have eq : range u = range v := by
    rw [show range u = _ from range_comp _ _,(Finite.surjective_of_injective inj).range_eq,
      image_univ]
  have same : hull u = hull v := congrArg (convexHull ℝ) eq
  have shape : Shape u := by
    refine ⟨h.inj.comp inj,?_,?_⟩
    · rw [same,eq];exact h.exactVertices
    rw [same];exact h.full
  apply no
  refine ⟨u,shape,fun i _ => ?_⟩
  rw [same]
  exact (step_iff _ _ _).mpr (edges i)

theorem tenLists : attainable 10 ↔ ∃ j, realizations j := by
  have e := not_congr ten_iff
  rw [not_not,pending,not_forall] at e
  exact e.trans (exists_congr fun j => (not_congr (concrete j)).trans not_not)

theorem compact124 : 11 ≤ minimum ↔
    ∀ (j : Fin 124) (v : Fin 10 → E), Orbit.box v 0 → Orbit.excludes v 0 (residual j) := by
  constructor
  · intro le j v b
    exact (Orbit.through 10).mp le 0 _ (tree j) v b
  intro all
  rw [lower_iff]
  intro j
  rw [concrete]
  rintro ⟨v,h,steps⟩
  have w : works v 0 (residual j) := by
    intro i n
    have ne : residual j i ≠ i := by
      intro e;have lt := noLoops j i n;rw [e] at lt;exact lt_irrefl _ lt
    exact ⟨ne,(arrow_iff h _ _).mpr (steps i n)⟩
  obtain ⟨u,_,b,no⟩ := Orbit.transport h w
  exact no (all j u b)

end V13.BranchTen
#print V13.BranchTen.realizations
#check V13.BranchTen.tenLists
#check V13.BranchTen.compact124
#print axioms V13.BranchTen.tree
#print axioms V13.BranchTen.concrete
#print axioms V13.BranchTen.tenLists
#print axioms V13.BranchTen.compact124
