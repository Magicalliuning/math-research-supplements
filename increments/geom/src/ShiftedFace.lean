import FaceMoment

/-! How far can all the coordinate vertices be translated together?
A strict geometric inequality follows from the first moment in the cap. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Radial

variable {d : ℕ} {K : Set (Vec d)}

lemma base_interior (d : ℕ) : (interior (base d)).Nonempty := by
  let U : Set (Vec d) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have ho : IsOpen U := by
    have he : U = (⋂ i : Fin d, {x : Vec d | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
      ext x
      simp [U]
    rw [he]
    exact (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hh : U ⊆ base d := fun _ hx => ⟨fun i => (hx.1 i).le,hx.2.le⟩
  refine ⟨fun _ => 1/((d:ℝ)+1),interior_maximal hh ho ⟨fun _ => by dsimp; positivity,?_⟩⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : 0 < (d:ℝ)+1 := by positivity
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ hp]
  linarith

lemma Orthant.body (h : Orthant K) : Body K :=
  ⟨h.compact,h.convex,(base_interior d).mono (interior_mono h.contains)⟩

lemma base_subset (hv : Convex ℝ K) (hz : (0:Vec d) ∈ K)
    (he : ∀ j, (Pi.single j 1 : Vec d) ∈ K) : base d ⊆ K := by
  intro x hx
  let z : Fin (d+1) → Vec d := Fin.cons 0 (fun j => Pi.single j (1:ℝ))
  let a : Vec (d+1) := Fin.cons (1 - total d x) x
  have hn (i : Fin (d+1)) : 0 ≤ a i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [a,total_apply] using hx.2
    · exact hx.1 j
  have hs : ∑ i, a i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [a,total_apply]
  have hz' (i : Fin (d+1)) : z i ∈ K := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz
    · exact he j
  have heq : ∑ i, a i • z i = x := by
    rw [Fin.sum_univ_succ]
    simp only [a,z,Fin.cons_zero,Fin.cons_succ,smul_zero,zero_add,← Pi.single_smul,
      smul_eq_mul,mul_one,Finset.univ_sum_single]
  exact heq ▸ hv.sum_mem (fun i _ => hn i) hs (fun i _ => hz' i)

lemma closed_support (h : Body K) {C : Set (Vec d)} (hc : IsClosed C)
    (hz : volume (K \ C) = 0) : K ⊆ C := by
  have hi : interior K ⊆ C := by
    intro x hx
    by_contra hn
    have hp := (isOpen_interior.inter hc.isOpen_compl).measure_pos volume
      (show (interior K ∩ Cᶜ).Nonempty from ⟨x,hx,hn⟩)
    exact (hp.trans_le (measure_mono (show interior K ∩ Cᶜ ⊆ K \ C from
      fun _ hy => ⟨interior_subset hy.1,hy.2⟩))).ne hz.symm
  have he := closure_minimal hi hc
  rwa [h.2.1.closure_interior_eq_closure_of_nonempty_interior h.2.2,
    h.1.isClosed.closure_eq] at he

lemma strict_volume (h : Body K) {A : Set (Vec d)} (ha : IsClosed A) (hs : A ⊆ K)
    (hn : ¬ K ⊆ A) : volume.real A < volume.real K := by
  have hne : volume (K \ A) ≠ 0 := fun he => hn (closed_support h ha he)
  have hp : 0 < volume.real (K \ A) :=
    ENNReal.toReal_pos hne (ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset)
      h.1.measure_lt_top))
  rwa [measureReal_sdiff hs ha.measurableSet h.1.measure_lt_top.ne,sub_pos] at hp

lemma unit_total (i : Fin d) : total d (Pi.single i 1) = 1 := by
  simp [total_apply,Pi.single_apply]

lemma shifted_volume (hd : 2 ≤ d) (h : Orthant K) (w : Vec d) (hw : 0 < total d w)
    (he : ∀ i, (Pi.single i 1 : Vec d) + w ∈ K) :
    (1 + total d w) * volume.real (base d) < volume.real K := by
  let L := shear (-w) (total d)
  have hl (x : Vec d) : L x = x + total d x • w := by
    rw [show L = shear (-w) (total d) from rfl,shear_apply,smul_neg,sub_neg_eq_add]
  have hs : L '' base d ⊆ K := by
    apply image_subset_iff.mpr
    apply base_subset (h.convex.linear_preimage L)
    · rw [mem_preimage,map_zero]
      exact h.contains (base_zero _)
    · intro i
      rw [mem_preimage,hl,unit_total,one_smul]
      exact he i
  have hn : ¬ K ⊆ L '' base d := by
    have hi : ∃ i : Fin d, 0 < w i := by
      by_contra! h0
      rw [total_apply] at hw
      exact hw.not_ge (Finset.sum_nonpos fun i _ => h0 i)
    obtain ⟨i,hi⟩ := hi
    have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_fin]; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    intro hsub
    obtain ⟨x,hx,heq⟩ := hsub (h.contains (base_unit j))
    rw [hl] at heq
    have hpos : 0 < total d x := by
      have ht := congrArg (total d) heq
      rw [map_add,map_smul,smul_eq_mul,unit_total] at ht
      by_contra! ht'
      nlinarith
    have hf := congrFun heq i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne hj.symm] at hf
    exact (add_pos_of_nonneg_of_pos (show 0 ≤ x i from hx.1 i) (mul_pos hpos hi)).ne hf.symm
  have ht := strict_volume h.body
    ((base_compact d).image L.continuous_of_finiteDimensional).isClosed hs hn
  have hdet : LinearMap.det L = 1 + total d w := by
    unfold L
    rw [shear_det,map_neg,sub_neg_eq_add]
  rwa [measureReal_def,Measure.addHaar_image_linearMap,hdet,abs_of_pos (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ht

lemma cap_bound (h : Orthant K) {v : Vec d} (hv : v ∈ K) (ht : 1 < total d v) :
    (d:ℝ) * volume.real K + total d v * (volume.real K - volume.real (base d)) ≤
      ((d:ℝ)+1) * ∫ x in K, total d x := by
  have hk := (total d).continuous_of_finiteDimensional.continuousOn.integrableOn_compact
    (μ := volume) h.compact
  have hp := cap_moment h hv ht
  rw [setIntegral_sdiff (base_compact d).measurableSet hk h.contains,
    measureReal_sdiff h.contains (base_compact d).measurableSet h.compact.measure_lt_top.ne] at hp
  linarith [base_moment d]

theorem strict_offset (hd : 2 ≤ d) (h : Orthant K) (hne : K ≠ base d) (w : Vec d)
    (he : ∀ i, (Pi.single i 1 : Vec d) + w ∈ K) :
    (d:ℝ) + total d w < ((d:ℝ)+1) * ∫ x, total d x ∂uniform volume K := by
  have hb : ¬ K ⊆ base d := fun hs => hne (subset_antisymm hs h.contains)
  have hlt := strict_volume h.body (base_compact _).isClosed h.contains hb
  have hp : 0 < volume.real K := (measureReal_nonneg).trans_lt hlt
  rw [uniform,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,← measureReal_def,
    ← div_eq_inv_mul,← mul_div_assoc,lt_div_iff₀ hp]
  rcases le_or_gt (total d w) 0 with hw|hw
  · obtain ⟨v,hv,hn⟩ := not_subset.mp hb
    have ht : 1 < total d v := (show v ∈ K ∩ {x | 1 < total d x} by
      rw [← cap_identity h]; exact ⟨hv,hn⟩).2
    have hc := cap_bound h hv ht
    linarith [mul_nonpos_of_nonpos_of_nonneg hw hp.le,
      mul_pos (zero_lt_one.trans ht) (sub_pos.mpr hlt)]
  · let i : Fin d := ⟨0,by omega⟩
    have ht : 1 < total d ((Pi.single i 1 : Vec d) + w) := by
      rw [map_add,unit_total]; linarith
    have hc := cap_bound h (he i) ht
    rw [map_add,unit_total] at hc
    linarith [shifted_volume hd h w hw he]

end Wang.Radial
