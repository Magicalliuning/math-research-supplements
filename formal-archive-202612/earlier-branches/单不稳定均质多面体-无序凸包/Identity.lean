import Survival

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

variable {S : Set Plane} {t : V} {n : ℕ}

def floorLinear : Plane →ₗ[ℝ] E where
  toFun := floorPoint
  map_add' x y := by
    ext i
    fin_cases i <;> simp [floorPoint,vec,pp]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [floorPoint,vec,pp]

theorem thinCloud (fin : S.Finite) (t : V) : body S t=body (sites S) t := by
  have m : cloud (sites S) t ⊆ cloud S t := Set.insert_subset_insert (Set.image_mono sitesSub)
  apply Set.Subset.antisymm _ (convexHull_mono m)
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ (rfl|⟨q,h,rfl⟩)
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  have a : q ∈ convexHull ℝ (sites S) := by
    rw [rebuild fin];exact subset_convexHull ℝ _ h
  have b : floorPoint q ∈ convexHull ℝ (floorLinear '' sites S) := by
    rw [← floorLinear.image_convexHull]
    exact ⟨q,a,rfl⟩
  exact convexHull_mono (Set.subset_insert (vec t) _) b

theorem original (d : Circuit S n) (a : sites S) (high : 0<t.z) :
    Ambient.pyramid (d.walk a) n t = body S t := by
  rw [Ambient.pyramid,← (listed d a high).2,rangeLabels,thinCloud d.fin]
  rfl

theorem nonemptySites (fin : S.Finite) (dim : full S) : Nonempty (sites S) := by
  obtain ⟨a,A,_⟩ := triple fin dim
  exact ⟨⟨a,A⟩⟩

theorem Wheel.rimInject {ι : Type} {v : ι → V} (d : Wheel S)
    (fin : S.Finite) (dim : full S) (l : Lifts S v) :
    Function.Injective (pt (d.rim fin dim l)) := by
  intro a b e
  change (v (l.i a)).p=(v (l.i b)).p at e
  rw [l.lift,l.lift] at e
  exact Subtype.ext (ppInj e)

variable [Fintype (sites S)] (T : E ≃ᵃⁱ[ℝ] E) {U : Lens.Potentials}

theorem closedList (pass : Lens.test U=true) (fin : S.Finite) (dim : full S)
    (high : 0<t.z) (inside : xy t.p ∈ convexHull ℝ S)
    (one : mono (T '' body S t)) :
    16 ≤ Fintype.card (Option (sites S)) := by
  let _ := nonemptySites fin dim
  obtain ⟨a⟩ := nonemptySites fin dim
  obtain ⟨d⟩ := circuit fin dim
  let r := d.rim fin dim (closedLift inside)
  let f := d.fan a t high
  have s : Star r f a :=
    ⟨⟨none,rfl⟩,(d.base a t high).length,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  rw [← original d a high] at one
  exact closedBound T pass s (d.rimInject fin dim (closedLift inside))
    (fun _ => rfl) (listed d a high) one

end
end Unordered
