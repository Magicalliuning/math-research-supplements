import RadialFlux

/-! The solid simplex and its polar law in ordinary coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open Wang.Steiner
open scoped ENNReal
namespace Wang.Radial

def base (d : ℕ) : Set (Vec d) := {x | 0 ≤ x ∧ ∑ i, x i ≤ 1}

variable {d : ℕ} {K : Set (Vec d)}

lemma base_zero (d : ℕ) : (0 : Vec d) ∈ base d :=
  ⟨le_rfl,by simp⟩

lemma base_unit (i : Fin d) : Pi.single i (1:ℝ) ∈ base d := by
  constructor
  · intro j
    simp only [Pi.zero_apply,Pi.single_apply]
    split <;> simp
  · simp [Pi.single_apply]

lemma base_compact (d : ℕ) : IsCompact (base d) := by
  have hc : IsClosed (base d) := isClosed_Ici.inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (show IsCompact (Icc (0:Vec d) 1) from isCompact_Icc).of_isClosed_subset hc ?_
  exact fun x hx => ⟨hx.1,fun i => (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

lemma base_convex (d : ℕ) : Convex ℝ (base d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  nlinarith [hx.2,hy.2]

lemma base_pos (d : ℕ) : 0 < volume (base d) := by
  let U : Set (Vec d) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have ho : IsOpen U := by
    have he : U = (⋂ i : Fin d, {x : Vec d | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
      ext x
      simp [U]
    rw [he]
    exact (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hn : U.Nonempty := by
    refine ⟨fun _ => 1/((d:ℝ)+1),fun _ => by dsimp; positivity,?_⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : 0 < (d:ℝ)+1 := by positivity
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hp]
    linarith
  exact (ho.measure_pos volume hn).trans_le (measure_mono fun _ hx =>
    ⟨fun i => (hx.1 i).le,hx.2.le⟩)

lemma uniform_prob (hk : IsCompact K) (hb : base d ⊆ K) :
    IsProbabilityMeasure (uniform volume K) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel ((base_pos d).trans_le (measure_mono hb)).ne'
    hk.measure_lt_top.ne

lemma uniform_inside (hk : IsCompact K) : ∀ᵐ x ∂uniform volume K, x ∈ K := by
  rw [ae_iff,uniform,Measure.smul_apply,smul_eq_mul]
  rw [ae_iff.mp (ae_restrict_mem (μ := volume) hk.measurableSet),mul_zero]

def attach (i : Fin (d+1)) (x : Vec d) := line i x (1 - ∑ j, x j)

lemma attach_cont (i : Fin (d+1)) : Continuous (attach i) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp only [attach,same]; fun_prop
  · simp only [attach,other]; exact continuous_apply _

lemma attach_mem (i : Fin (d+1)) {x : Vec d} (hx : x ∈ base d) :
    attach i x ∈ Δ (d+1) := by
  constructor
  · intro j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · rw [attach,same]; exact sub_nonneg.mpr hx.2
    · rw [attach,other]; exact hx.1 l
  · rw [Fin.sum_univ_succAbove _ i]
    simp only [attach,same,other,sub_add_cancel]

lemma cut_base (i : Fin (d+1)) (a : Vec (d+1)) (ha : 0 ≤ a) (hs : ∑ j, a j ≤ 1) :
    attach i ⁻¹' Ici a ∩ base d =
      (fun x : Vec d => omitCoord i a + (1 - ∑ j, a j) • x) '' base d := by
  let b := omitCoord i a
  let t := 1 - ∑ j, a j
  have ht : 0 ≤ t := sub_nonneg.mpr hs
  have he : a i + ∑ j, b j + t = 1 := by
    unfold t
    rw [Fin.sum_univ_succAbove _ i]
    unfold b omitCoord
    ring
  have hb : 0 ≤ b := fun j => ha _
  have hiff (x : Vec d) : x ∈ attach i ⁻¹' Ici a ∩ base d ↔
      b ≤ x ∧ (∑ j, x j) ≤ (∑ j, b j) + t := by
    constructor
    · rintro ⟨h,_⟩
      change ∀ j, a j ≤ attach i x j at h
      refine ⟨fun j => ?_,?_⟩
      · simpa only [attach,other,b,omitCoord] using h (i.succAbove j)
      · have hh := h i
        rw [attach,same] at hh
        linarith
    · rintro ⟨h,hx⟩
      refine ⟨?_,hb.trans h,by linarith [show 0 ≤ a i from ha i]⟩
      change ∀ j, a j ≤ attach i x j
      intro j
      refine i.succAboveCases ?_ (fun l => ?_) j
      · rw [attach,same]; linarith
      · rw [attach,other]; exact h l
  ext x
  rw [hiff]
  change _ ↔ x ∈ (fun z : Vec d => b + t • z) '' base d
  constructor
  · rintro ⟨h,hx⟩
    rcases ht.eq_or_lt with ht0|ht0
    · have heq : b = x := by
        funext j
        exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := b) (g := x)
          (fun l _ => h l)).mp (le_antisymm (Finset.sum_le_sum fun l _ => h l)
            (by linarith)) j (Finset.mem_univ j)
      exact ⟨0,base_zero _,by simp [heq]⟩
    let z := fun j => (x j - b j)/t
    refine ⟨z,⟨fun j => div_nonneg (sub_nonneg.mpr (h j)) ht,?_⟩,?_⟩
    · unfold z
      rw [← Finset.sum_div,Finset.sum_sub_distrib,div_le_iff₀ ht0]
      linarith
    · funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,z,mul_div_cancel₀ _ ht0.ne']
      ring
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fun j => le_add_of_nonneg_right (mul_nonneg ht (hz.1 j)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right ht hz.2)

theorem base_law (i : Fin (d+1)) : Law ((uniform volume (base d)).map (attach i)) := by
  have hμ := uniform_prob (base_compact d) Subset.rfl
  have hc := (attach_cont i).measurable
  refine ⟨Measure.isProbabilityMeasure_map hc.aemeasurable,?_,?_⟩
  · apply (ae_map_iff hc.aemeasurable (isCompact_stdSimplex ℝ (Fin (d+1))).measurableSet).mpr
    exact (uniform_inside (base_compact d)).mono fun _ hx => attach_mem i hx
  intro a ha hs
  have hnorm : (volume (base d))⁻¹ * volume (base d) = 1 :=
    ENNReal.inv_mul_cancel (base_pos d).ne' (base_compact d).measure_lt_top.ne
  rw [Measure.real,Measure.map_apply hc measurableSet_Ici,uniform,Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply' (base_compact d).measurableSet,cut_base i a ha hs,
    slice_volume volume _ _ (sub_nonneg.mpr hs),Module.finrank_pi,Fintype.card_fin,
    mul_left_comm,hnorm,mul_one,ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs) _),
    Nat.add_sub_cancel]

theorem base_polar {ν : Measure (Vec d)} (h : Law ν) (hd : 0 < d) :
    Polar d (base d) (uniform volume (base d)) ν := by
  have := h.prob
  have := beta_prob hd
  refine ⟨h.prob,h.support.mono fun _ hx => ⟨hx.1,hx.2.le⟩,?_⟩
  let i : Fin (d+1) := 0
  have he := congrArg (fun μ => μ.map (omitCoord i)) ((insert_law h hd i).ext (base_law i))
  rw [Measure.map_map (omit_cont _).measurable (insert_cont _).measurable,
    Measure.map_map (omit_cont _).measurable (attach_cont _).measurable,
    show omitCoord i ∘ attach i = id from funext (fun x => omit_line i x _),Measure.map_id] at he
  have hp := Measure.map_prod_map (beta d) ν (f := fun s => 1-s) (g := id)
    (by fun_prop) measurable_id
  rw [Measure.map_id] at hp
  rw [radius,hp,Measure.map_map mulRay_cont.measurable (by fun_prop)]
  refine Eq.trans ?_ he
  congr 1

end Wang.Radial
