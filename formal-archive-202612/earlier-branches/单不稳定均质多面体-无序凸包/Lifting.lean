import Circuit

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section


variable {S : Set Plane} {p : Plane} {t : V} {n : ℕ}

theorem oldSite {x : Plane} (h : x ∈ sites (insert p S)) (ne : x≠p) :
    x ∈ sites S := by
  have g := (mem_extremePoints_iff_forall_segment.mp h).2
  have m := convexHull_mono (𝕜:=ℝ) (Set.subset_insert p S)
  exact mem_extremePoints_iff_forall_segment.mpr
    ⟨subset_convexHull ℝ _ ((Set.mem_insert_iff.mp (sitesSub h)).resolve_left ne),
     fun a ha b hb => g a (m ha) b (m hb)⟩

theorem newSite (fin : S.Finite) (out : p ∉ convexHull ℝ S) :
    p ∈ sites (insert p S) := by
  by_contra h
  have m : sites (insert p S) ⊆ S := by
    intro z hz
    exact sitesSub (oldSite hz (fun e => h (e ▸ hz)))
  have a : p ∈ convexHull ℝ (insert p S) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  rw [← rebuild (fin.insert p)] at a
  exact out (convexHull_mono m a)

def labels (S : Set Plane) (t : V) : Option (sites S) → V
  | none => t
  | some a => ⟨pp a,0⟩

theorem labelInj (S : Set Plane) (high : 0<t.z) : Function.Injective (labels S t) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact False.elim (high.ne (congrArg V.z h.symm))
  · exact False.elim (high.ne (congrArg V.z h))
  exact congrArg some (Subtype.ext (ppInj (congrArg V.p h)))

def floorPoint (p : Plane) : E := vec ⟨pp p,0⟩
def cloud (S : Set Plane) (t : V) : Set E := insert (vec t) (floorPoint '' S)
def body (S : Set Plane) (t : V) : Set E := convexHull ℝ (cloud S t)

theorem rangeLabels (S : Set Plane) (t : V) :
    Set.range (vec ∘ labels S t)=cloud (sites S) t := by
  ext x
  constructor
  · rintro ⟨(_|a),rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨a,a.property,rfl⟩
  rintro (rfl|⟨a,h,rfl⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some ⟨a,h⟩,rfl⟩

theorem listed (d : Circuit S n) (a : sites S) (high : 0<t.z) :
    enumerates (labels S t) (d.walk a) n t := by
  refine ⟨labelInj _ high,?_⟩
  rw [rangeLabels,cloud,← d.pointsEq a,points,← Set.range_comp,vertices3]
  rfl

def closedLift (inside : xy t.p ∈ convexHull ℝ S) : Lifts S (labels S t) where
  i := some
  lift _ := rfl
  within := by
    rintro (_|a)
    · exact inside
    exact subset_convexHull ℝ _ (sitesSub a.property)

def pick (t : V) (a : sites (insert (xy t.p) S)) : Option (sites S) := by
  classical
  exact if e : a.val=xy t.p then none else some ⟨_,oldSite a.property e⟩

theorem pickPoint (a : sites (insert (xy t.p) S)) :
    (labels S t (pick t a)).p=pp a := by
  unfold pick
  split
  · rename_i e
    rw [e];rfl
  rfl

def openLift (S : Set Plane) (t : V) : Lifts (insert (xy t.p) S) (labels S t) where
  i := pick t
  lift := pickPoint
  within := by
    rintro (_|a)
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (sitesSub a.property))

theorem Lifts.oneToOne {ι : Type} {v : ι → V} (l : Lifts S v) :
    Function.Injective l.i := by
  intro a b h
  apply Subtype.ext
  apply ppInj
  rw [← l.lift,← l.lift,h]

theorem extra [Fintype (sites S)] [Fintype (sites (insert (xy t.p) S))] :
    Fintype.card (sites (insert (xy t.p) S)) ≤ Fintype.card (sites S)+1 := by
  simpa using Fintype.card_le_of_injective _ (openLift S t).oneToOne

end
end Unordered
