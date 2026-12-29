import SixAudit

open Set MeasureTheory
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {K : Set E}

omit [Fintype ι] in
theorem shiftHull (v : ι → E) (y : E) :
    hull (fun i => y + v i) = (fun x => y+x) '' hull v := by
  let f := (AffineEquiv.constVAdd ℝ E y).toAffineMap
  change convexHull ℝ (range (f ∘ v)) = f '' convexHull ℝ (range v)
  rw [Set.range_comp,AffineMap.image_convexHull]

theorem shiftExtreme (K : Set E) (y : E) :
    (fun x => y+x) '' K.extremePoints ℝ = ((fun x => y+x) '' K).extremePoints ℝ := by
  let f := AffineEquiv.constVAdd ℝ E y
  change f '' K.extremePoints ℝ = (f '' K).extremePoints ℝ
  ext b
  obtain ⟨a,rfl⟩ := f.surjective b
  have e (x z : E) : f '' openSegment ℝ x z = openSegment ℝ (f x) (f z) :=
    image_openSegment _ f.toAffineMap _ _
  rw [f.injective.mem_set_image,mem_extremePoints,mem_extremePoints,f.injective.mem_set_image]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro test _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ seg
    rw [← e,f.injective.mem_set_image] at seg
    obtain ⟨l,r⟩ := test x hx z hz seg
    exact ⟨congrArg f l,congrArg f r⟩
  intro test x hx z hz seg
  have q := test _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hz)
    ((e x z) ▸ mem_image_of_mem f seg)
  exact ⟨f.injective q.1,f.injective q.2⟩

omit [Fintype ι] in
theorem shiftShape (h : Shape v) (y : E) : Shape (fun i => y + v i) := by
  refine ⟨fun _ _ e => h.inj (add_left_cancel e),?_,?_⟩
  · rw [shiftHull,← shiftExtreme,h.exactVertices,← range_comp];rfl
  · rw [shiftHull]
    change (interior ((Homeomorph.addLeft y) '' hull v)).Nonempty
    rw [← Homeomorph.image_interior]
    exact h.full.image _

theorem shiftCenter (h : Body K) (y : E) :
    centroid ((fun x => y+x) '' K) = y + centroid K := by
  have m := (measurePreserving_add_left volume y).setIntegral_image_emb
    (Homeomorph.addLeft y).measurableEmbedding (fun _ => (1:ℝ)) K
  simp only [setIntegral_const,smul_eq_mul,mul_one] at m
  have e := (measurePreserving_add_left volume y).setIntegral_image_emb
    (Homeomorph.addLeft y).measurableEmbedding (fun x : E => x) K
  have idint : IntegrableOn (fun x : E => x) K volume :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have const : IntegrableOn (fun _ : E => y) K volume :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  rw [integral_add const idint,setIntegral_const] at e
  rw [centroid,centroid,e,show mass ((fun x => y+x) '' K) = mass K from m,smul_add]
  change (mass K)⁻¹ • mass K • y + _ = _
  rw [inv_smul_smul₀ h.pos.ne']

theorem zeroAnchor (h : Shape v) (r : ι) :
    ∃ w : ι → E, Shape w ∧ w r = 0 ∧ (∀ i, spoke w i = spoke v i) ∧
      ∀ i j, w i-w j = v i-v j := by
  refine ⟨_,shiftShape h (-v r),neg_add_cancel _,fun i => ?_,fun i j => ?_⟩
  · rw [spoke,shiftHull,shiftCenter h.body,spoke];abel
  abel

end V13.Orbit
