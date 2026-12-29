import OrderTransport

/-! Simultaneous simplex comparison in the positive orthant.
The spare barycentric coordinate fits a translated copy of the entire
body. No coordinatewise downward-closure condition is imposed. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

variable {d : ℕ} {K : Set (Vec d)}

/-- The inner simplex is normalized to the coordinate simplex. -/
structure Orthant (K : Set (Vec d)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  positive : ∀ x ∈ K, 0 ≤ x
  contains : base d ⊆ K

lemma Orthant.prob (h : Orthant K) : IsProbabilityMeasure (uniform volume K) :=
  uniform_prob h.compact h.contains

lemma Orthant.polar (h : Orthant K) (hd : 0 < d) :
    ∃ ν, Polar d K (uniform volume K) ν := by
  have := h.prob
  exact polar_exists volume h.compact h.convex (h.contains (base_zero _))
    (by rw [Module.finrank_pi,Fintype.card_fin]) hd

theorem angular_coupling (h : Orthant K) (hd : 0 < d)
    {ν ρ : Measure (Vec d)} (hp : Polar d K (uniform volume K) ν) (hρ : Law ρ) :
    ∃ π : Measure (Vec d × Vec d), IsProbabilityMeasure π ∧ π.map Prod.fst = ρ ∧
      π.map Prod.snd = ν ∧ ∀ᵐ p ∂π, p.1 ∈ Δ d ∧ p.2 ∈ K ∧ p.1 ≤ p.2 := by
  cases d with
  | zero => omega
  | succ k =>
    have := hp.prob
    have := hρ.prob
    apply ordered_coupling (isCompact_stdSimplex _ _) h.compact ρ ν hρ.support hp.inside
    intro f L hm hl hf
    exact angular_order h.compact h.convex h.positive h.contains hp hρ f hm hl hf

def Linked (K : Set (Vec d)) (i : Fin (d+1)) (p : Vec (d+1) × Vec d) : Prop :=
  p.1 ∈ Δ (d+1) ∧ p.2 ∈ K ∧ omitCoord i p.1 ≤ p.2 ∧
    (∃ u ∈ K, p.2 = (1 - p.1 i) • u) ∧ ∀ v ∈ K, p.2 + p.1 i • v ∈ K

lemma linked_compact (h : Orthant K) (i : Fin (d+1)) :
    IsCompact {p | Linked K i p} := by
  let A := (Δ (d+1)) ×ˢ K
  let B := A ∩ {p | omitCoord i p.1 ≤ p.2}
  have hb : IsCompact B :=
    ((isCompact_stdSimplex _ _).prod h.compact).inter_right
      (isClosed_le ((omit_cont i).comp continuous_fst) continuous_snd)
  let C := (B ×ˢ K) ∩ {q | q.1.2 = (1 - q.1.1 i) • q.2}
  have hc : IsCompact C := (hb.prod h.compact).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  have he : {p | Linked K i p} =
      (Prod.fst '' C) ∩ ⋂ v ∈ K, {p | p.2 + p.1 i • v ∈ K} := by
    ext p
    simp only [Linked,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨ha,hb',hx,⟨u,hu,hx'⟩,hv⟩
      exact ⟨⟨(p,u),⟨⟨⟨⟨ha,hb'⟩,hx⟩,hu⟩,hx'⟩,rfl⟩,hv⟩
    · rintro ⟨⟨⟨q,u⟩,⟨⟨⟨⟨ha,hb'⟩,hx⟩,hu⟩,hx'⟩,rfl⟩,hv⟩
      exact ⟨ha,hb',hx,⟨u,hu,hx'⟩,hv⟩
  rw [he]
  apply (hc.image continuous_fst).inter_right
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    h.compact.isClosed.preimage (by fun_prop)

def assemble (i : Fin (d+1)) (q : ℝ × Vec d × Vec d) :=
  (SimplexCone.insert i q.1 q.2.1, (1-q.1) • q.2.2)

lemma assemble_cont (i : Fin (d+1)) : Continuous (assemble i) :=
  ((insert_cont i).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    ((continuous_const.sub continuous_fst).smul continuous_snd.snd)

lemma assemble_linked (h : Orthant K) (i : Fin (d+1))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {x u : Vec d} (hx : x ∈ Δ d)
    (hu : u ∈ K) (hle : x ≤ u) : Linked K i (assemble i (s,x,u)) := by
  have hr := sub_nonneg.mpr hs.2
  have hh (v : Vec d) (hv : v ∈ K) :=
    h.convex hu hv hr hs.1 (sub_add_cancel 1 s)
  unfold Linked assemble
  simp only [insert_same]
  refine ⟨insert_mem i hs hx,by simpa using hh 0 (h.contains (base_zero _)),?_,
    ⟨u,hu,rfl⟩,hh⟩
  intro j
  rw [omitCoord,insert_rest]
  exact mul_le_mul_of_nonneg_left (hle j) hr

/-- A uniform vector in the body simultaneously dominates the d
non-spare coordinates of a uniform barycentric vector. -/
theorem simplex_domination (h : Orthant K) (hd : 0 < d) (i : Fin (d+1))
    {η : Measure (Vec (d+1))} (hη : Law η) :
    ∃ π : Measure (Vec (d+1) × Vec d), IsProbabilityMeasure π ∧ π.map Prod.fst = η ∧
      π.map Prod.snd = uniform volume K ∧ ∀ᵐ p ∂π, Linked K i p := by
  obtain ⟨ν,hν⟩ := h.polar hd
  obtain ⟨m,hm⟩ : ∃ m : ℕ, d = m+1 := ⟨d-1,by omega⟩
  subst d
  have hρ := base_law (0 : Fin (m+1))
  obtain ⟨σ,hσ,hx,hu,hs⟩ := angular_coupling h hd hν hρ
  have := hν.prob
  have := hρ.prob
  have := beta_prob hd
  have hc := (assemble_cont i).measurable
  refine ⟨((beta (m+1)).prod σ).map (assemble i),Measure.isProbabilityMeasure_map
    hc.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hc, hη.ext (insert_law hρ hd i)]
    have he := Measure.map_prod_map (beta (m+1)) σ measurable_id measurable_fst
    rw [Measure.map_id,hx] at he
    rw [he,Measure.map_map (insert_cont i).measurable (by fun_prop)]
    rfl
  · rw [Measure.map_map measurable_snd hc,← hν.law,radius]
    have he := Measure.map_prod_map (beta (m+1)) σ
      (f := fun s => 1-s) (by fun_prop) measurable_snd
    rw [hu] at he
    rw [he,Measure.map_map mulRay_cont.measurable (by fun_prop)]
    rfl
  · apply (ae_map_iff hc.aemeasurable (linked_compact h i).measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta_ae (m+1)),
      Measure.quasiMeasurePreserving_snd.ae hs] with q hq hh
    exact assemble_linked h i (Ioo_subset_Icc_self hq) hh.1 hh.2.1 hh.2.2

end Wang.Radial
