import SectionVolume

noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E} {A : Set G}

def Body (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma Body.prod (h : Body K) (g : Body A) : Body (K ×ˢ A) := by
  refine ⟨h.1.prod g.1,h.2.1.prod g.2.1,?_⟩
  rw [interior_prod_eq]
  exact h.2.2.prod g.2.2

lemma Body.image (h : Body K) (e : E ≃L[ℝ] G) : Body (e '' K) := by
  refine ⟨h.1.image e.continuous,h.2.1.linear_image e.toLinearEquiv.toLinearMap,?_⟩
  change (interior (e.toHomeomorph '' K)).Nonempty
  rw [← e.toHomeomorph.image_interior]
  exact h.2.2.image _

def pyramid (K : Set E) : Set (ℝ × E) :=
  band (Icc 0 1) K (fun t : ℝ => 1-t) (fun _ => 0)

lemma mem_pyramid {t : ℝ} {y : E} :
    (t,y) ∈ pyramid K ↔ t ∈ Icc (0:ℝ) 1 ∧ ∃ x ∈ K, (1-t) • x = y := by
  constructor
  · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,h⟩
    change (s,(0:E) + (1-s) • x) = (t,y) at h
    rw [zero_add] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨hs,x,hx,rfl⟩
  · rintro ⟨ht,x,hx,rfl⟩
    refine ⟨(t,x),⟨ht,hx⟩,?_⟩
    simp [stretch]

private lemma combine (h : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ z ∈ K, (a+b) • z = a • x + b • y := by
  rcases (add_nonneg ha hb).eq_or_lt with h0|hp
  · have he : a = 0 := by linarith
    have hf : b = 0 := by linarith
    exact ⟨x,hx,by simp [he,hf]⟩
  refine ⟨(a/(a+b)) • x + (b/(a+b)) • y, h hx hy (div_nonneg ha hp.le)
    (div_nonneg hb hp.le) (by rw [← add_div, div_self hp.ne']), ?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

lemma pyramid_convex (h : Convex ℝ K) : Convex ℝ (pyramid K) := by
  rintro ⟨s,x⟩ hx ⟨t,y⟩ hy a b ha hb hab
  obtain ⟨hs,u,hu,rfl⟩ := mem_pyramid.mp hx
  obtain ⟨ht,v,hv,rfl⟩ := mem_pyramid.mp hy
  obtain ⟨z,hz,he⟩ := combine h (mul_nonneg ha (sub_nonneg.mpr hs.2))
    (mul_nonneg hb (sub_nonneg.mpr ht.2)) hu hv
  refine mem_pyramid.mpr ⟨convex_Icc (0:ℝ) 1 hs ht ha hb hab,z,hz,?_⟩
  change (1 - (a*s+b*t)) • z = a • (1-s) • u + b • (1-t) • v
  rw [smul_smul,smul_smul,show 1 - (a*s+b*t) = a*(1-s)+b*(1-t) by linarith]
  exact he

lemma pyramid_interior {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {x : E} (hx : x ∈ interior K) :
    (t,(1-t) • x) ∈ interior (pyramid K) := by
  let p := (t,(1-t) • x)
  let f := fun q : ℝ × E => (1-q.1)⁻¹ • q.2
  have hn := (sub_pos.mpr ht.2).ne'
  have hf : ContinuousAt f p :=
    ((continuousAt_const.sub continuousAt_fst).inv₀ hn).smul continuousAt_snd
  have hf' : f p = x := inv_smul_smul₀ hn x
  have h1 : ∀ᶠ q : ℝ × E in 𝓝 p, q.1 ∈ Ioo (0:ℝ) 1 :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have h2 : ∀ᶠ q in 𝓝 p, f q ∈ K :=
    hf.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hf'.symm ▸ hx : f p ∈ interior K))
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (h1.and h2)
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  exact mem_pyramid.mpr ⟨Ioo_subset_Icc_self hs,_,hy,smul_inv_smul₀ (sub_pos.mpr hs.2).ne' y⟩

lemma Body.pyramid_body (h : Body K) : Body (pyramid K) := by
  obtain ⟨x,hx⟩ := h.2.2
  exact ⟨(isCompact_Icc.prod h.1).image
    (stretch_cont (continuous_const.sub continuous_id) continuous_const),
    pyramid_convex h.2.1,_,pyramid_interior (t := 1/2) (by constructor <;> norm_num) hx⟩

/-- Even the one-sided inclusion under point reflection is impossible. -/
def Asymmetric (K : Set E) : Prop := ∀ c : E, ¬ ∀ x ∈ K, c+c-x ∈ K

lemma Asymmetric.image (h : Asymmetric K) (e : E ≃L[ℝ] G) : Asymmetric (e '' K) := by
  intro c hc
  apply h (e.symm c)
  intro x hx
  obtain ⟨y,hy,he⟩ := hc _ (mem_image_of_mem e hx)
  suffices e.symm c + e.symm c - x = y by rwa [this]
  apply e.injective
  rw [map_sub,map_add,e.apply_symm_apply,he]

lemma pyramid_asymmetric (hk : K.Nontrivial) : Asymmetric (pyramid K) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hk
  rintro ⟨a,b⟩ hc
  have h0 (z : E) (hz : z ∈ K) : (0,z) ∈ pyramid K :=
    mem_pyramid.mpr ⟨⟨le_rfl,zero_le_one⟩,z,hz,by simp⟩
  have h1 : (1,(0:E)) ∈ pyramid K :=
    mem_pyramid.mpr ⟨⟨zero_le_one,le_rfl⟩,x,hx,by simp⟩
  have hu : a+a-0 ≤ 1 := (mem_pyramid.mp (hc _ (h0 x hx))).1.2
  have hl : 0 ≤ a+a-1 := (mem_pyramid.mp (hc _ h1)).1.1
  have ha : a+a-0 = 1 := by linarith
  have he (z : E) (hz : z ∈ K) : b+b-z = 0 := by
    obtain ⟨v,_,hv⟩ := (mem_pyramid.mp (hc _ (h0 z hz))).2
    change (1-(a+a-0)) • v = b+b-z at hv
    simpa [ha] using hv.symm
  exact hxy ((sub_eq_zero.mp (he x hx)).symm.trans (sub_eq_zero.mp (he y hy)))

end Wang
