import Steiner
import Mathlib.Topology.Algebra.Group.Pointwise

noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Wang.Steiner

lemma half_interval {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S) :
    volume {t | ∃ x ∈ S, ∃ y ∈ S, (x-y)/2 = t} = volume S := by
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  let a := sInf S
  let b := sSup S
  have ha : a ∈ S := hc.sInf_mem hn
  have hb : b ∈ S := hc.sSup_mem hn
  have he : S = Icc a b := subset_antisymm
    (fun _ hx => ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩)
    (hv.ordConnected.out ha hb)
  have he' : {t | ∃ x ∈ S, ∃ y ∈ S, (x-y)/2 = t} = Icc ((a-b)/2) ((b-a)/2) := by
    ext t
    rw [he]
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
      constructor <;> linarith
    · rintro ⟨ht,ht'⟩
      exact ⟨(a+b)/2+t,⟨by linarith,by linarith⟩,
        (a+b)/2-t,⟨by linarith,by linarith⟩,by ring⟩
  rw [he',he,Real.volume_Icc,Real.volume_Icc]
  congr 1
  ring

variable {d : ℕ}
lemma by_lines (i : Fin (d+1)) {K : Set (Space (d+1))} (h : MeasurableSet K) :
    volume K = ∫⁻ u : Space d, volume (line i u ⁻¹' K) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).symm
  rw [← hm.measure_preimage h.nullMeasurableSet,MeasurableEquiv.piFinSuccAbove_symm_apply]
  let T (p : ℝ × Space d) := line i p.2 p.1
  have ht : Measurable T := hm.measurable
  change ((volume : Measure ℝ).prod (volume : Measure (Space d))) (T ⁻¹' K) = _
  rw [Measure.prod_apply_symm (ht h)]
  rfl

theorem preserve {K : Set (Space (d+1))} (hc : IsCompact K) (hv : Convex ℝ K)
    (i : Fin (d+1)) : volume (symm i K) = volume K := by
  rw [by_lines i (compact hc i).measurableSet,by_lines i hc.measurableSet]
  apply lintegral_congr
  intro u
  rw [slice_symm]
  exact half_interval (slice_compact hc i u) (slice_convex hv i u)

lemma diff_compact {K : Set (Space d)} (hc : IsCompact K) : IsCompact (K-K) := by
  have he : K-K = (fun p : Space d × Space d => p.1-p.2) '' (K ×ˢ K) := by
    rw [image_prod (fun x y : Space d => x-y),image2_sub]
  rw [he]
  exact (hc.prod hc).image (continuous_fst.sub continuous_snd)

lemma diff_sub (i : Fin d) (K : Set (Space d)) : symm i K - symm i K ⊆ symm i (K-K) := by
  intro x hx
  obtain ⟨_,⟨p,⟨hp,he⟩,rfl⟩,_,⟨q,⟨hq,hf⟩,rfl⟩,rfl⟩ := mem_sub.mp hx
  refine ⟨p-q,⟨⟨sub_mem_sub hp.1 hq.1,sub_mem_sub hp.2 hq.2⟩,?_⟩,?_⟩
  · intro j hj
    change p.1 j - q.1 j = p.2 j - q.2 j
    rw [he j hj,hf j hj]
  · funext j
    simp only [mid,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]
    split <;> ring

theorem contract_diff {K : Set (Space (d+1))} (hc : IsCompact K)
    (hv : Convex ℝ K) (i : Fin (d+1)) :
    volume (symm i K - symm i K) ≤ volume (K-K) :=
  (measure_mono (diff_sub i K)).trans_eq (preserve (diff_compact hc) (hv.sub hv) i)

end Wang.Steiner
