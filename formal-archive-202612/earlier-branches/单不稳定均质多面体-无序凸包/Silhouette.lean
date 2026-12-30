import Adapted

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

open EuclideanGeometry

theorem floorSites (K : Set Plane) :
    (floorLinear '' K).extremePoints ℝ = floorLinear '' (K.extremePoints ℝ) := by
  have seg (a b : Plane) : floorLinear '' segment ℝ a b=segment ℝ (floorLinear a) (floorLinear b) :=
    image_segment ℝ floorLinear.toAffineMap a b
  ext x
  constructor
  · intro h
    obtain ⟨⟨y,hy,rfl⟩,g⟩ := mem_extremePoints_iff_forall_segment.mp h
    refine ⟨y,mem_extremePoints_iff_forall_segment.mpr ⟨hy,?_⟩,rfl⟩
    intro a ha b hb m
    exact (g _ (Set.mem_image_of_mem _ ha) _ (Set.mem_image_of_mem _ hb)
      (by rw [← seg];exact Set.mem_image_of_mem _ m)).imp (fun e => floorInject e) (fun e => floorInject e)
  rintro ⟨y,h,rfl⟩
  obtain ⟨hy,g⟩ := mem_extremePoints_iff_forall_segment.mp h
  refine mem_extremePoints_iff_forall_segment.mpr ⟨Set.mem_image_of_mem _ hy,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ m
  rw [← seg,floorInject.mem_set_image] at m
  exact (g a ha b hb m).imp (congrArg floorLinear) (congrArg floorLinear)


def number (K : Set E) := (K.extremePoints ℝ).ncard
def outline (A : Set E) (nc : ¬Collinear ℝ A) (q : E) :=
  foot A nc '' convexHull ℝ (insert q A)

variable {A : Set E} {q : E} {nc : ¬Collinear ℝ A}

theorem projectedHull (A : Set E) (nc : ¬Collinear ℝ A) (q : E) :
    outline A nc q = convexHull ℝ (insert (foot A nc q) A) := by
  let _ := occupied nc
  let L := affineSpan ℝ A
  let f := L.subtype.comp (orthogonalProjection L).toAffineMap
  have e : f '' A=A := by
    apply (Set.image_congr (g:=id) _).trans (Set.image_id _)
    intro a ha
    exact orthogonalProjection_eq_self_iff.mpr (subset_affineSpan ℝ A ha)
  change f '' (convexHull ℝ (insert q A))=_
  rw [f.image_convexHull,Set.image_insert_eq,e]
  rfl

theorem sameCount {C : Set E} {K : Set Plane} (T : E ≃ᵃⁱ[ℝ] E)
    (h : T '' C=floorLinear '' K) :
    number C=(K.extremePoints ℝ).ncard := by
  rw [number,← Set.ncard_image_of_injective _ T.injective,← movedSites,h,
    floorSites,Set.ncard_image_of_injective _ floorInject]

variable (d : Adapted A nc q)

theorem Adapted.baseCount : number (convexHull ℝ A)=Nat.card (sites d.S) := by
  rw [Nat.card_coe_set_eq]
  exact sameCount _ d.hull

theorem Adapted.outlineCount :
    number (outline A nc q) = Nat.card (sites (insert (xy d.t.p) d.S)) := by
  rw [Nat.card_coe_set_eq]
  apply sameCount d.T
  rw [projectedHull,rigidHull,Set.image_insert_eq,d.proj,d.base,
    floorLinear.image_convexHull,Set.image_insert_eq]

theorem Adapted.bodyCount (fin : A.Finite) :
    number (convexHull ℝ (insert q A))=Nat.card (Option (sites d.S)) := by
  rw [d.solid]
  exact spatialCount d.T.symm (d.finite fin) d.high

theorem basePlusOne (fin : A.Finite) (nc : ¬Collinear ℝ A)
    (off : q ∉ affineSpan ℝ A) :
    number (convexHull ℝ (insert q A)) = number (convexHull ℝ A)+1 := by
  obtain ⟨u⟩ := adapt nc off
  let _ := (finiteSites (u.finite fin)).fintype
  rw [u.bodyCount fin,u.baseCount,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_option]

end
end Unordered
