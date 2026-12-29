import SteinerMeasure
import Original

/-! The special Brunn-Minkowski inequality |K-K| ≥ 2^d |K| by
d coordinate Steiner symmetrizations. -/

noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Wang.Steiner
variable {d : ℕ}

def flip (J : Finset (Fin d)) (x : Space d) (i : Fin d) :=
  if i ∈ J then -x i else x i

lemma next_flip {i : Fin d} {J : Finset (Fin d)} (hi : i ∉ J)
    {K : Set (Space d)} (h : ∀ x ∈ K, flip J x ∈ K) :
    ∀ x ∈ symm i K, flip (insert i J) x ∈ symm i K := by
  rintro _ ⟨⟨x,y⟩,⟨⟨hx,hy⟩,he⟩,rfl⟩
  refine ⟨(flip J y,flip J x),⟨⟨h y hy,h x hx⟩,?_⟩,?_⟩
  · intro j hj
    change flip J y j = flip J x j
    simp only [flip,show x j = y j from he j hj]
  · funext j
    by_cases hji : j = i
    · subst j; simp [flip,mid,hi]; ring
    · simp [flip,mid,hji,show x j = y j from he j hji]

lemma symmetric_replacement {K : Set (Space (d+1))} (hc : IsCompact K) (hv : Convex ℝ K)
    (J : Finset (Fin (d+1))) :
    ∃ L : Set (Space (d+1)), IsCompact L ∧ Convex ℝ L ∧
      volume L = volume K ∧ volume (L-L) ≤ volume (K-K) ∧ ∀ x ∈ L, flip J x ∈ L := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨K,hc,hv,rfl,le_rfl,fun x hx => ?_⟩
    rwa [show flip ∅ x = x from funext fun i => by simp [flip]]
  | @insert i J hi ih =>
    obtain ⟨L,hL,hvL,he,hl,h⟩ := ih
    exact ⟨symm i L,compact hL i,convex hvL i,(preserve hL hvL i).trans he,
      (contract_diff hL hvL i).trans hl,next_flip hi h⟩

theorem difference_volume_pi {K : Set (Space (d+1))} (hc : IsCompact K) (hv : Convex ℝ K) :
    ENNReal.ofReal ((2:ℝ)^(d+1)) * volume K ≤ volume (K-K) := by
  obtain ⟨L,_,_,he,hl,h⟩ := symmetric_replacement hc hv Finset.univ
  have hsub : (2:ℝ) • L ⊆ L-L := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    have hn : -y ∈ L := by
      rw [← show flip Finset.univ y = -y from funext fun j => by simp [flip]]
      exact h _ hy
    exact mem_sub.mpr ⟨y,hy,-y,hn,by rw [sub_neg_eq_add,two_smul]⟩
  have hm := (measure_mono (μ := volume) hsub).trans hl
  rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0:ℝ) ≤ 2),
    Module.finrank_pi,Fintype.card_fin,he] at hm
  exact hm

end Wang.Steiner

open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d : ℕ} {K : Set (V d)}

lemma euclidean_diff_compact (hc : IsCompact K) : IsCompact (K-K) := by
  have he : K-K = (fun p : V d × V d => p.1-p.2) '' (K ×ˢ K) := by
    rw [image_prod (fun x y : V d => x-y),image2_sub]
  rw [he]
  exact (hc.prod hc).image (continuous_fst.sub continuous_snd)

theorem difference_volume (hd : 0 < d) (hc : IsCompact K) (hv : Convex ℝ K) :
    (2:ℝ)^d * volume.real K ≤ volume.real (K-K) := by
  cases d with
  | zero => omega
  | succ d =>
    let e : V (d+1) ≃L[ℝ] (Fin (d+1) → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
    have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
    have he (S : Set (V (d+1))) (hs : IsCompact S) : volume (e '' S) = volume S := by
      rw [← hp.measure_preimage (hs.image e.continuous).measurableSet.nullMeasurableSet,
        preimage_image_eq S e.injective]
    have h := Steiner.difference_volume_pi (hc.image e.continuous)
      (hv.linear_image e.toLinearEquiv.toLinearMap)
    have hdif : (e '' K) - (e '' K) = e '' (K-K) := by
      ext x
      constructor
      · intro hx
        obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := mem_sub.mp hx
        exact ⟨a-b,sub_mem_sub ha hb,map_sub e a b⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
        rw [map_sub]
        exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    have hk' := euclidean_diff_compact hc
    rw [hdif,he _ hc,he _ hk'] at h
    have hh := ENNReal.toReal_mono hk'.measure_lt_top.ne h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh

end Wang
