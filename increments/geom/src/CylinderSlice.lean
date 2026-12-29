import SumIntervals

/-! A dense subset of a cylinder is tested through the exact one-dimensional
sumsets of its vertical fibres. No convexity of the subset is needed. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n k : ℕ} {K A : Set (V d)} {B : Set (V d × ℝ)}

def mass (K : Set (V d)) (B : Set (V d × ℝ)) :=
  ((uniformOn K).prod unitLaw).real B

def deficit (B : Set (V d × ℝ)) (x : V d) :=
  loss (Prod.mk x ⁻¹' B)

def HasSum (n : ℕ) (B : Set (V d × ℝ)) (z : V d) (t : ℝ) : Prop :=
  ∃ p : Fin n → V d × ℝ, (∀ i, p i ∈ B) ∧ ∑ i, p i = (z,t)

def Filled (K A : Set (V d)) (B : Set (V d × ℝ)) :=
  ((K ∩ A) ×ˢ interval) ⊆ B ∧ B ⊆ (K ×ˢ interval)

def TopPoint (n : ℕ) (K A : Set (V d)) : Prop :=
  ∀ B, IsCompact B → Filled K A B → 1-1/(n:ℝ) < mass K B →
    HasSum n B (n • center K) ((n:ℝ)-1)

def Middle (n : ℕ) (K A : Set (V d)) : Prop :=
  ∀ B, MeasurableSet B → Filled K A B → 1-1/(n:ℝ) < mass K B →
    ∀ t ∈ Icc (1:ℝ) ((n:ℝ)-1), HasSum n B (n • center K) t

lemma deficit_meas (hb : MeasurableSet B) : Measurable (deficit B) := by
  have := unit_prob
  change Measurable (fun x => (unitLaw (Prod.mk x ⁻¹' Bᶜ)).toReal)
  exact (measurable_measure_prodMk_left hb.compl).ennreal_toReal

lemma deficit_bounds (B : Set (V d × ℝ)) (x : V d) : deficit B x ∈ Icc (0:ℝ) 1 := by
  have := unit_prob
  exact ⟨loss_nn _,measureReal_le_one⟩

lemma deficit_int (hb : MeasurableSet B) {μ : Measure (V d)} [IsProbabilityMeasure μ] :
    Integrable (deficit B) μ := by
  apply Integrable.of_bound (deficit_meas hb).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (deficit_bounds B x).1]
    exact (deficit_bounds B x).2

lemma deficit_avg (hk : IsConvexBody K) (hb : MeasurableSet B) :
    (∫ x, deficit B x ∂uniformOn K) = 1 - mass K B := by
  have := unit_prob
  have := uniformOn_probability hk
  rw [mass,← probReal_univ (μ := (uniformOn K).prod unitLaw),
    ← measureReal_compl hb,SimplexCone.prod_real hb.compl]
  rfl

lemma deficit_null (h : Filled K A B) {x : V d} (hx : x ∈ K ∩ A) :
    deficit B x = 0 := by
  have hs : interval ⊆ Prod.mk x ⁻¹' B := fun _ ht => h.1 ⟨hx,ht⟩
  rw [deficit,← missing,sdiff_eq_empty.mpr hs,measureReal_empty]

lemma deficit_mono (hk : IsConvexBody K) (ha : IsClosed A) {ν : Measure (V d)}
    (hd : ν.restrict Aᶜ ≤ uniformOn K) (hs : ∀ᵐ x ∂ν, x ∈ K)
    (hb : MeasurableSet B) (hf : Filled K A B) :
    (∫ x, deficit B x ∂ν) ≤ ∫ x, deficit B x ∂uniformOn K := by
  have := uniformOn_probability hk
  have hl : (∫ x in Aᶜ, deficit B x ∂ν) ≤ ∫ x, deficit B x ∂uniformOn K :=
    integral_mono_measure hd (Eventually.of_forall fun x => (deficit_bounds B x).1)
      (deficit_int hb)
  refine le_trans (le_of_eq ?_) hl
  rw [← integral_indicator ha.measurableSet.compl]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases hm : x ∈ A
  · rw [indicator_of_notMem (show x ∉ Aᶜ from not_not.mpr hm),deficit_null hf ⟨hx,hm⟩]
  · rw [indicator_of_mem (show x ∈ Aᶜ from hm)]

lemma observe {C : Set (Fin n → V d)} {π : Measure (Fin n → V d)} [IsProbabilityMeasure π]
    {ν : Measure (V d)} (hx : ∀ᵐ x ∂π, x ∈ C)
    (hm : ∀ i, π.map (fun x => x i) = ν) {f : V d → ℝ} (hf : Integrable f ν) :
    ∃ x ∈ C, ∑ i, f (x i) ≤ (n:ℝ) * ∫ z, f z ∂ν := by
  have hi (i : Fin n) : Integrable (fun x => f (x i)) π := by
    have he : Integrable f (π.map (fun x => x i)) := by rw [hm]; exact hf
    exact he.comp_measurable (measurable_pi_apply i)
  have he' (i : Fin n) : (∫ x, f (x i) ∂π) = ∫ y, f y ∂ν := by
    have hg : Integrable f (π.map (fun x => x i)) := by rw [hm]; exact hf
    rw [← hm i]
    exact (integral_map (μ := π) (φ := fun x => x i) (measurable_pi_apply i).aemeasurable
      hg.aestronglyMeasurable).symm
  obtain ⟨x,hx',hl⟩ := sample_le hx (integrable_finsetSum (s := Finset.univ)
    (f := fun i x => f (x i)) (fun i _ => hi i))
  rw [integral_finsetSum _ (fun i _ => hi i)] at hl
  simp only [he',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  exact ⟨x,hx',hl⟩

lemma low_loss (hk : IsConvexBody K) (ha : IsClosed A) (hn : 0 < n)
    (h : Free n K A) (hb : MeasurableSet B) (hf : Filled K A B)
    (hh : 1-1/(n:ℝ) < mass K B) :
    ∃ x ∈ fixedSum n K (n • center K), ∑ i, deficit B (x i) < 1 := by
  obtain ⟨ν,hν,hd,π,hπ,hx,hm⟩ := h
  change ∀ i, π.map (fun x => x i) = ν at hm
  have := uniformOn_probability hk
  have hne : 0 < (n:ℝ) := by exact_mod_cast hn
  let j : Fin n := ⟨0,hn⟩
  have hs : ∀ᵐ y ∂ν, y ∈ K := by
    rw [← hm j]
    apply (ae_map_iff (μ := π) (f := fun x => x j) (p := fun y => y ∈ K)
      (measurable_pi_apply j).aemeasurable hk.1.measurableSet).mpr
    exact hx.mono fun _ hh => hh.1 j
  have he := deficit_mono hk ha hd hs hb hf
  obtain ⟨x,hx',hl⟩ := observe hx hm (deficit_int hb)
  rw [deficit_avg hk hb] at he
  refine ⟨x,hx',hl.trans_lt ?_⟩
  rw [mul_comm,← lt_div_iff₀ hne]
  exact he.trans_lt (sub_lt_comm.mp hh)

lemma sums_over (hb : MeasurableSet B) {x : Fin (k+2) → V d} {z : V d}
    (hx : ∑ i, x i = z) (hl : ∑ i, deficit B (x i) < 1)
    (t : ℝ) (ht : ∑ i, deficit B (x i) < t)
    (hu : t < ((k+2:ℕ):ℝ) - ∑ i, deficit B (x i)) :
    HasSum (k+2) B z t := by
  let S (i) := Prod.mk (x i) ⁻¹' B
  have hs (i) : MeasurableSet (S i) := hb.preimage (measurable_const.prodMk measurable_id)
  obtain ⟨u,hm,he⟩ := interval_sums k S hs hl t ht hu
  refine ⟨fun i => (x i,u i),hm,Prod.ext ?_ ?_⟩
  · rw [Prod.fst_sum]; exact hx
  · rw [Prod.snd_sum]; exact he

theorem free_middle (hk : IsConvexBody K) (ha : IsClosed A) (h : Free (k+2) K A) :
    Middle (k+2) K A := by
  intro B hb hf hv t ht
  obtain ⟨x,hx,hl⟩ := low_loss hk ha (by omega) h hb hf hv
  exact sums_over hb hx.2 hl t (hl.trans_le ht.1)
    (ht.2.trans_lt (sub_lt_sub_left hl _))

lemma middle_top (hn : 2 ≤ n) (h : Middle n K A) : TopPoint n K A := by
  intro B hb hf hv
  exact h B hb.measurableSet hf hv _ ⟨by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith,le_rfl⟩

end Wang.Layer
