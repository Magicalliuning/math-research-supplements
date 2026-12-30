import LargeSet

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

theorem PairFree.thicken {P B : Set (V d)} (h : PairFree k K P B)
    (hp : IsCompact P) (hb : IsCompact B) :
    ∃ ε : ℝ, 0 < ε ∧ PairFree k K (Metric.thickening ε P) (Metric.thickening ε B) := by
  let D := {p : Fin k → V d | ∀ i, p i ∈ P} ×ˢ B ×ˢ B
  let S := {q : (Fin k → V d) × V d × V d | remainder K q.1 - q.2.1 ≠ q.2.2}
  have hs : IsOpen S := isOpen_ne_fun (by unfold remainder; fun_prop) continuous_snd.snd
  have hd : IsCompact D := (isCompact_pi_infinite fun _ => hp).prod (hb.prod hb)
  have hsub : D ⊆ S := by
    intro q hq he
    apply h q.1 hq.1 q.2.1 hq.2.1
    rw [he]
    exact hq.2.2
  obtain ⟨ε,hε,ht⟩ := hd.exists_thickening_subset_open hs hsub
  refine ⟨ε,hε,?_⟩
  intro p hP x hx hy
  choose q hq hdist using fun i => Metric.mem_thickening_iff.mp (hP i)
  obtain ⟨a,ha,hax⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨b,hb',hby⟩ := Metric.mem_thickening_iff.mp hy
  have he : (p,x,remainder K p - x) ∈ Metric.thickening ε D := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(q,a,b),⟨hq,ha,hb'⟩,?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hε).mpr hdist,by rw [Prod.dist_eq]; exact max_lt hax hby⟩
  exact (ht he) rfl

/-- One open set B of relative volume greater than 1-1/n excludes
all two-entry completions of all prefixes near the simplex. -/
def LargeHole (k : ℕ) (K : Set (V d)) (A : Finset (V d)) : Prop :=
  ∃ U B : Set (V d), IsOpen U ∧ IsOpen B ∧ (A : Set (V d)) ⊆ U ∧ U ⊆ B ∧
    1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real B ∧ PairFree k K U B

theorem Gap.large_hole (hk : IsConvexBody K) (hd : 0 < d) (hA : InteriorSimplex K A)
    (h : Gap (k+2) K A g) : LargeHole k K A := by
  have := uniformOn_probability hk
  obtain ⟨B,hB,hAB,_,hvol,hfree⟩ := h.round hk hd hA
  obtain ⟨ε,hε,ht⟩ := hfree.thicken A.finite_toSet.isCompact hB
  refine ⟨Metric.thickening ε A,Metric.thickening ε B,
    Metric.isOpen_thickening,Metric.isOpen_thickening,Metric.self_subset_thickening hε _,
    ?_,hvol.trans_le (measureReal_mono (Metric.self_subset_thickening hε B)),ht⟩
  intro x hx
  obtain ⟨z,hz,hzx⟩ := Metric.mem_thickening_iff.mp hx
  exact Metric.mem_thickening_iff.mpr ⟨z,hAB hz,hzx⟩

/-- A single compact cover, disjoint from an open neighbourhood of A,
meets every eligible pair, including those from perturbed prefixes. -/
def SmallCover (k : ℕ) (K : Set (V d)) (A : Finset (V d)) : Prop :=
  ∃ U C : Set (V d), IsOpen U ∧ (A : Set (V d)) ⊆ U ∧ IsCompact C ∧ C ⊆ K ∧
    Disjoint U C ∧ (uniformOn K).real C < 1 / ((k+2:ℕ):ℝ) ∧
    ∀ p : Fin k → V d, (∀ i, p i ∈ U) →
      ∀ x ∈ lens K (remainder K p), x ∈ C ∨ remainder K p - x ∈ C

theorem cover_iff (hk : IsConvexBody K) (hA : (A : Set (V d)) ⊆ K) : LargeHole k K A ↔ SmallCover k K A := by
  have := uniformOn_probability hk
  constructor
  · rintro ⟨U,B,hu,hb,ha,hus,hv,hf⟩
    have hv' : (uniformOn K).real Bᶜ < 1 / ((k+2:ℕ):ℝ) := by
      rw [measureReal_compl hb.measurableSet,probReal_univ]; linarith
    refine ⟨U,K ∩ Bᶜ,hu,ha,hk.1.inter_right hb.isClosed_compl,inter_subset_left,
      disjoint_left.mpr (fun _ hx hy => hy.2 (hus hx)),
      lt_of_le_of_lt (measureReal_mono inter_subset_right) hv',?_⟩
    intro p hp x hx
    by_cases hy : x ∈ B
    · exact Or.inr ⟨hx.2,hf p hp x hy⟩
    · exact Or.inl ⟨hx.1,hy⟩
  · rintro ⟨U,C,_,ha,hc,_,hd,hv,hf⟩
    let S := K \ C
    have hv' : 1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real Cᶜ := by
      rw [measureReal_compl hc.measurableSet,probReal_univ]; linarith
    have hin : (A : Set (V d)) ⊆ Cᶜ := fun _ hx => disjoint_left.mp hd (ha hx)
    have hrel : PairFree k K A S := by
      intro p hp x hx hy
      rcases hf p (fun i => ha (hp i)) x ⟨hx.1,hy.1⟩ with h|h
      · exact hx.2 h
      · exact hy.2 h
    have he : (uniformOn K).real S = (uniformOn K).real Cᶜ := by
      apply measureReal_congr
      filter_upwards [uniformOn_ae hk.1] with x hx
      exact propext (show x ∈ K \ C ↔ x ∈ Cᶜ by simp [hx])
    rw [← he] at hv'
    have hpos : (0:ℝ) ≤ 1 - 1 / ((k+2:ℕ):ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity : 0 < ((k+2:ℕ):ℝ))).mpr
        (by exact_mod_cast (by omega : 1 ≤ k+2)))
    obtain ⟨D,hD,hDc,hvD⟩ := (hk.1.measurableSet.diff hc.measurableSet).exists_lt_isCompact
      ((ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top (uniformOn K) S)).mpr hv')
    let E := D ∪ (A : Set (V d))
    have hs : E ⊆ S := union_subset hD (fun _ hx => ⟨hA hx,hin hx⟩)
    have hh : PairFree k K A E := fun p hp x hx hy => hrel p hp x (hs hx) (hs hy)
    obtain ⟨ε,hε,ht⟩ := hh.thicken A.finite_toSet.isCompact (hDc.union A.finite_toSet.isCompact)
    refine ⟨Metric.thickening ε A,Metric.thickening ε E,Metric.isOpen_thickening,
      Metric.isOpen_thickening,Metric.self_subset_thickening hε _,?_,?_,ht⟩
    · intro x hx
      obtain ⟨z,hz,hzx⟩ := Metric.mem_thickening_iff.mp hx
      exact Metric.mem_thickening_iff.mpr ⟨z,Or.inr hz,hzx⟩
    · exact ((ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top _ _)).mp hvD).trans_le
        (measureReal_mono (subset_union_left.trans (Metric.self_subset_thickening hε E)))

/-- This residual problem asks for relaxed laws only on full-dimensional
interior contact configurations with a common cover of mass below 1/n. -/
def CoverResidual (k : ℕ) (K : Set (V d)) : Prop :=
  ∀ A, InteriorSimplex K A → SmallCover k K A →
    ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧ ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K ∧
      Joint (fixedSum (k+2) K ((k+2) • center K)) (fun _ => ν)

theorem cover_residual_iff (hk : IsConvexBody K) (hd : 0 < d) :
    CoverResidual k K ↔ CompletelyMixable (k+2) (uniformOn K) := by
  constructor
  · intro hr
    by_contra hf
    obtain ⟨_,_,h⟩ := gap_of_failure hk (by omega) hf
    obtain ⟨A,hA,hg⟩ := h.full hk
    have hc := (cover_iff hk hA.contact.inside).mp (hg.large_hole hk hd hA)
    obtain ⟨ν,hν,hdom,hj⟩ := hr A hA hc
    exact hg.no_relaxed hk hdom hj
  · exact fun hm A hA _ => (free_vertices_iff hk (by omega)).mpr hm A hA.contact

theorem cover_reduction :
    WangProblem ↔ ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → CoverResidual (d-1) K := by
  rw [reduction]
  exact ⟨fun h d K hd hk => (cover_residual_iff hk (by omega)).mpr
      ((residual_iff hk).mp (h d K hd hk)),
    fun h d K hd hk => (residual_iff hk).mpr
      ((cover_residual_iff hk (by omega)).mp (h d K hd hk))⟩

end Wang
