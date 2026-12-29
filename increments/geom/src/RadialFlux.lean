import EndpointFlux

/-! Telescoping the coordinate changes recovers a one-sided flux
inequality for the cone distribution. A vanishing lower endpoint
in each coordinate gives the reverse bound as well. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open Wang.Steiner
namespace Wang.Radial

variable {d k : ℕ}

def shrink (j : ℕ) (s : ℝ) (x : Vec d) (i : Fin d) := if i.val < j then s*x i else x i

lemma shrink_cont (j : ℕ) (s : ℝ) : Continuous (shrink (d := d) j s) := by
  apply continuous_pi
  intro i
  unfold shrink
  split <;> fun_prop

lemma shrink_mono (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : Monotone (shrink (d := d) j s) := by
  intro x y h i
  unfold shrink
  split
  · exact mul_le_mul_of_nonneg_left (h i) hs
  · exact h i

lemma shrink_one (j : ℕ) (x : Vec d) : shrink j 1 x = x := by
  funext i
  simp [shrink]

lemma shrink_step (i : Fin (k+1)) (s : ℝ) (x : Vec (k+1)) :
    shrink i.val s (step i s x) = shrink (i.val+1) s x := by
  funext j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp [shrink,step,same]
  · have hn := i.succAbove_ne l
    have he : (i.succAbove l).val < i.val + 1 ↔ (i.succAbove l).val < i.val := by omega
    simp only [shrink,step,other,omitCoord,he]

def boundary (μ : Measure (Vec d)) (f : Test (Vec d)) (j : ℕ) (s : ℝ) :=
  s^j * ∫ x, f (shrink j s x) ∂μ

def flow (K : Set (Vec (k+1))) (f : Test (Vec (k+1))) (i : Fin (k+1)) (j : ℕ) (s : ℝ) :=
  s^i.val * ∫ x, f (shrink j s (roof K i x)) ∂uniform volume K

lemma telescope (μ : Measure (Vec d)) (f : Test (Vec d)) (s : ℝ) :
    (∑ i : Fin d, (boundary μ f i.val s - boundary μ f (i.val+1) s)) =
      (∫ x, f x ∂μ) - s^d * ∫ x, f (s • x) ∂μ := by
  have h := Finset.sum_range_sub' (fun j => boundary μ f j s) d
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine h.trans ?_
  have h0 (x : Vec d) : shrink 0 s x = x := by funext i; simp [shrink]
  have hd (x : Vec d) : shrink d s x = s • x := by
    funext i
    simp [shrink,i.isLt]
  simp only [boundary,h0,hd,pow_zero,one_mul]

variable {K : Set (Vec (k+1))} {ν : Measure (Vec (k+1))}

lemma flow_bounds (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    (f : Test (Vec (k+1))) (hm : Monotone f) (i : Fin (k+1))
    {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    flow K f i (i.val+1) s ≤
      (boundary (uniform volume K) f i.val s - boundary (uniform volume K) f (i.val+1) s) /
        (1-s) ∧
    (Grounded K →
      (boundary (uniform volume K) f i.val s - boundary (uniform volume K) f (i.val+1) s) /
        (1-s) ≤ flow K f i i.val s) := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (shrink i.val s x)) (f.continuous.comp (shrink_cont i.val s))
    ‖f‖ (fun _ => f.norm_coe_le_norm _)
  have h := flux hk hv hn i (s := s) ⟨hs.1,hs.2.le⟩ g (hm.comp (shrink_mono _ hs.1))
  have he (x : Vec (k+1)) : g x = f (shrink i.val s x) := rfl
  simp only [he,shrink_step] at h
  unfold flow boundary
  rw [pow_succ, mul_assoc, ← mul_sub, le_div_iff₀ (sub_pos.mpr hs.2),
    div_le_iff₀ (sub_pos.mpr hs.2)]
  constructor
  · exact (mul_right_comm _ _ _).le.trans ((mul_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_left h.1 (pow_nonneg hs.1 _)))
  · intro hg
    exact (mul_le_mul_of_nonneg_left (h.2 hg) (pow_nonneg hs.1 _)).trans_eq
      ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))

lemma flow_limit (hk : IsCompact K) [IsProbabilityMeasure (uniform volume K)]
    (f : Test (Vec (k+1))) (j : Fin (k+1) → ℕ) :
    Tendsto (fun s : ℝ => ∑ i : Fin (k+1), flow K f i (j i) s) (𝓝[<] 1)
      (𝓝 (∑ i : Fin (k+1), ∫ x, f (roof K i x) ∂uniform volume K)) := by
  apply tendsto_finsetSum
  intro i _
  have hc : Continuous fun s : ℝ => flow K f i (j i) s := by
    unfold flow
    apply Continuous.mul (by fun_prop)
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · intro s
      exact (f.continuous.measurable.comp
        ((shrink_cont (j i) s).measurable.comp (roof_meas hk i))).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
    · exact integrable_const _
    · apply Eventually.of_forall
      intro x
      apply f.continuous.comp
      apply continuous_pi
      intro l
      unfold shrink
      split <;> fun_prop
  have ht := hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1))
  rw [show flow K f i (j i) 1 =
    ∫ x, f (roof K i x) ∂uniform volume K by simp [flow,shrink_one]] at ht
  exact ht

theorem roof_sum (hk : IsCompact K) (hv : Convex ℝ K) (hn : ∀ x ∈ K, 0 ≤ x)
    [IsProbabilityMeasure (uniform volume K)] (hp : Polar (k+1) K (uniform volume K) ν)
    (f : Test (Vec (k+1))) (hm : Monotone f) :
    (∑ i, ∫ x, f (roof K i x) ∂uniform volume K) ≤
      ((k+1:ℕ):ℝ) * (∫ x, f x ∂ν) ∧
    (Grounded K → ((k+1:ℕ):ℝ) * (∫ x, f x ∂ν) ≤
      ∑ i, ∫ x, f (roof K i x) ∂uniform volume K) := by
  have hp' := hp.limit (by omega) f
  have ht : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ico (0:ℝ) 1 :=
    (show ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).mono
      fun _ hs => ⟨hs.1.le,hs.2⟩
  constructor
  · apply le_of_tendsto_of_tendsto (flow_limit hk f (fun i => i.val+1)) hp'
    filter_upwards [ht] with s hs
    rw [← telescope,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (flow_bounds hk hv hn f hm i hs).1
  · intro hg
    apply le_of_tendsto_of_tendsto hp' (flow_limit hk f Fin.val)
    filter_upwards [ht] with s hs
    rw [← telescope,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (flow_bounds hk hv hn f hm i hs).2 hg

end Wang.Radial
