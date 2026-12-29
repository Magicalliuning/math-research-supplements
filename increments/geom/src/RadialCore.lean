import TripleSupport

/-! The radial ends of the body must be in the intersection with
its reflection about half the prescribed total. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {d : ℕ} {K : Set (Vec d)} {b : Vec d}

def core (K : Set (Vec d)) (b : Vec d) := K ∩ (fun x => b-x) ⁻¹' K

lemma core_compact (hk : IsCompact K) (b : Vec d) : IsCompact (core K b) :=
  hk.inter_right (hk.isClosed.preimage (continuous_const.sub continuous_id))

lemma RadialTriple.ray (h : RadialTriple K b) (hk : Body K) (h0 : (0:Vec d) ∈ K)
    {x : Vec d} (hx : x ∈ K) (hx' : x ≠ 0) :
    ∃ r ∈ Icc (0:ℝ) 1, ∃ u ∈ core K b, x = r • u := by
  let A : Set (ℝ × Vec d) := (Icc (0:ℝ) 1 ×ˢ K) ∩ {p | x = p.1 • p.2}
  have hA : IsCompact A := (isCompact_Icc.prod hk.1).inter_right
    (isClosed_eq continuous_const (continuous_fst.smul continuous_snd))
  have ha : A.Nonempty := ⟨(1,x),⟨⟨zero_le_one,le_rfl⟩,hx⟩,(one_smul ℝ x).symm⟩
  obtain ⟨⟨r,u⟩,⟨⟨hr,hu⟩,he⟩,hmin⟩ := hA.exists_isMinOn ha continuous_fst.continuousOn
  change x = r • u at he
  have hr' : 0 < r := lt_of_le_of_ne hr.1 fun hr0 =>
    hx' (by rw [he,← hr0,zero_smul])
  obtain ⟨s,hs,v,hv,w,hw,he',he''⟩ := h.partners hk h0 u hu
  have hl : (r*s,v) ∈ A := by
    refine ⟨⟨⟨mul_nonneg hr'.le hs.1,
      (mul_le_of_le_one_right hr'.le hs.2).trans hr.2⟩,hv⟩,?_⟩
    change x = (r*s) • v
    rw [he,he',smul_smul]
  have hlo : r ≤ r*s := hmin hl
  have hs1 : s = 1 := hs.2.antisymm (by nlinarith)
  rw [hs1,show (2:ℝ)-1 = 1 by norm_num,one_smul] at he''
  exact ⟨r,hr,u,⟨hu,by rwa [mem_preimage,he'']⟩,he⟩

lemma body_span (hk : Body K) : Submodule.span ℝ K = ⊤ :=
  Submodule.eq_top_of_nonempty_interior' _
    (hk.2.2.mono (interior_mono (show K ⊆ (Submodule.span ℝ K : Set (Vec d)) from
      Submodule.subset_span)))

lemma RadialTriple.core_ne (h : RadialTriple K b) (hk : Body K) (h0 : (0:Vec d) ∈ K)
    (hd : 0 < d) : (core K b).Nonempty := by
  have hx : ∃ x ∈ K, x ≠ 0 := by
    by_contra! hn
    have hle : Submodule.span ℝ K ≤ ⊥ := Submodule.span_le.mpr fun x hx =>
      by simp [hn x hx]
    let i : Fin d := ⟨0,hd⟩
    have he : (Pi.single i 1 : Vec d) ∈ (⊥ : Submodule ℝ (Vec d)) :=
      hle (by rw [body_span hk]; exact Submodule.mem_top)
    simp at he
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨_,_,u,hu,_⟩ := h.ray hk h0 hx hx'
  exact ⟨u,hu⟩

lemma RadialTriple.central (h : RadialTriple K b) (hk : Body K) (h0 : (0:Vec d) ∈ K)
    (hb : b ∈ K) : b = 0 ∧ ∀ x ∈ K, -x ∈ K := by
  have hs (x : Vec d) (hx : x ∈ K) : b-x ∈ K := by
    by_cases hx' : x = 0
    · simpa [hx'] using hb
    obtain ⟨r,hr,u,hu,he⟩ := h.ray hk h0 hx hx'
    have hc := hk.2.1 hb (show b-u ∈ K from hu.2)
      (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    rw [sub_smul,one_smul,smul_sub,← he,sub_add_sub_cancel] at hc
    exact hc
  let f := MeasurableEquiv.subLeft b
  have hp : MeasurePreserving f volume volume := Measure.measurePreserving_sub_left _ _
  have he : f ⁻¹' K = K := by
    ext x
    change b-x ∈ K ↔ x ∈ K
    exact ⟨fun h => by simpa using hs _ h,hs _⟩
  have hmap : (uniform volume K).map f = uniform volume K := by
    have h' := Measure.restrict_map (μ := volume) f.measurable hk.1.measurableSet
    rw [he,hp.map_eq] at h'
    rw [uniform,Measure.map_smul,← h']
  have := hk.prob volume
  let m := ∫ x, x ∂uniform volume K
  have hh : b-m = m := by
    have ht := integral_map (μ := uniform volume K) (f := fun x : Vec d => x)
      f.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hmap] at ht
    change _ = ∫ x, b-x ∂uniform volume K at ht
    rw [integral_sub (integrable_const _) (body_int hk),integral_const,probReal_univ,one_smul] at ht
    exact ht.symm
  have ht : (3:ℝ) • m = b := h.mean_eq hk
  have hz : b = 0 := by
    funext i
    have h1 := congrFun hh i
    have h2 := congrFun ht i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1 h2 ⊢
    linarith
  exact ⟨hz,fun x hx => by simpa [hz] using hs x hx⟩

end Wang.Radial
