import ExteriorData

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section


theorem strictMin {C : Set E} {a : E} (ha : a ∈ C) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ b ∈ C, b≠a → f a < f b) :
    a ∈ (convexHull ℝ C).extremePoints ℝ := by
  let D := {b | b=a ∨ f a < f b}
  have cv : Convex ℝ D := by
    intro x hx y hy u v hu hv e
    rcases hu.eq_or_lt with j|j
    · rw [← j,zero_add] at e
      simpa [← j,e] using hy
    rcases hv.eq_or_lt with k|k
    · rw [← k,add_zero] at e
      simpa [← k,e] using hx
    have eq : f (u • x + v • y) = u*f x+v*f y := by rw [map_add,map_smul,map_smul];rfl
    change _=a ∨ f a<f _
    rcases hx with rfl|hx
    · rcases hy with rfl|hy
      · exact Or.inl (by rw [← add_smul,e,one_smul])
      right
      rw [eq]
      linarith only [mul_lt_mul_of_pos_left hy k,congrArg (fun z => z * f x) e]
    have l : f a ≤ f y := Or.elim hy (fun z => (congrArg f z).ge) (fun z => z.le)
    right;rw [eq]
    linarith only [mul_lt_mul_of_pos_left hx j,mul_le_mul_of_nonneg_left l hv,
      congrArg (fun z => z * f a) e]
  have sub : C ⊆ D := fun b hb => or_iff_not_imp_left.mpr (h b hb)
  have eq : (convexHull ℝ C) \ {a} = (convexHull ℝ C) ∩ {b | f a < f b} := by
    ext b
    exact ⟨fun m => ⟨m.1,Or.resolve_left (convexHull_min sub cv m.1) m.2⟩,
      fun m => ⟨m.1,fun z => (show f a < f b from m.2).ne (congrArg f (Eq.symm z))⟩⟩
  rw [(convex_convexHull ℝ C).mem_extremePoints_iff_convex_sdiff,eq]
  exact ⟨subset_convexHull ℝ _ ha,
    (convex_convexHull ℝ C).inter (convex_halfSpace_gt f.isLinear _)⟩

def functional (f : Plane →ₗ[ℝ] ℝ) (h k : ℝ) : E →ₗ[ℝ] ℝ :=
  h • (f.comp ((LinearMap.snd ℝ ℝ Plane).comp chartLinear)) +
    k • ((LinearMap.fst ℝ ℝ Plane).comp chartLinear)

theorem functionalAt (f : Plane →ₗ[ℝ] ℝ) (h k : ℝ) (t : V) :
    functional f h k (vec t) = h * f (xy t.p) + k*t.z := rfl

variable {S : Set Plane} {t : V}

theorem exactSites (fin : S.Finite) (high : 0<t.z) :
    (body S t).extremePoints ℝ = Set.range (vec ∘ labels S t) := by
  rw [rangeLabels,thinCloud fin]
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ (rfl|⟨a,ha,rfl⟩)
  · apply strictMin (Set.mem_insert _ _) (functional 0 0 (-1))
    rintro _ (rfl|⟨b,_,rfl⟩) ne
    · exact False.elim (ne rfl)
    rw [floorPoint,functionalAt,functionalAt]
    simp [high]
  obtain ⟨f,h⟩ := expose fin ha
  let k := f a + 1 - f (xy t.p)
  have A : floorPoint a ∈ cloud (sites S) t := Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩
  apply strictMin A (functional f t.z k)
  rintro _ (rfl|⟨b,hb,rfl⟩) ne
  · rw [floorPoint,functionalAt,functionalAt]
    change t.z*f a+k*0 < _
    unfold k;linarith
  have v := h b hb (fun e => ne (congrArg floorPoint e))
  rw [floorPoint,floorPoint,functionalAt,functionalAt]
  exact add_lt_add_left (mul_lt_mul_of_pos_left v high) _

theorem movedSites (T : E ≃ᵃⁱ[ℝ] E) (K : Set E) :
    (T '' K).extremePoints ℝ = T '' (K.extremePoints ℝ) := by
  have seg (a b : E) : T '' segment ℝ a b=segment ℝ (T a) (T b) :=
    image_segment ℝ T.toAffineEquiv.toAffineMap a b
  ext x
  constructor
  · intro h
    obtain ⟨⟨y,hy,rfl⟩,g⟩ := mem_extremePoints_iff_forall_segment.mp h
    refine ⟨y,mem_extremePoints_iff_forall_segment.mpr ⟨hy,?_⟩,rfl⟩
    intro a ha b hb m
    exact (g _ (Set.mem_image_of_mem _ ha) _ (Set.mem_image_of_mem _ hb)
      (by rw [← seg];exact Set.mem_image_of_mem _ m)).imp (fun e => T.injective e) (fun e => T.injective e)
  rintro ⟨y,h,rfl⟩
  obtain ⟨hy,g⟩ := mem_extremePoints_iff_forall_segment.mp h
  refine mem_extremePoints_iff_forall_segment.mpr ⟨Set.mem_image_of_mem _ hy,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ m
  rw [← seg,T.injective.mem_set_image] at m
  exact (g a ha b hb m).imp (congrArg T) (congrArg T)

theorem spatialCount (T : E ≃ᵃⁱ[ℝ] E) (fin : S.Finite) (high : 0<t.z) :
    ((T '' body S t).extremePoints ℝ).ncard = Nat.card (Option (sites S)) := by
  rw [movedSites,Set.ncard_image_of_injective _ T.injective,exactSites fin high]
  exact Set.ncard_range_of_injective (vecInj.comp (labelInj _ high))

end
end Unordered
