import CylinderSlice
import Cover

/-! A single-point sumset criterion in one extra dimension. The set
whose volume is tested may be arbitrary compact, with no convexity
or downward-closure assumption. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n k : ℕ} {K A : Set (V d)} {g : V d → ℝ} {m : ℝ}

def under (K : Set (V d)) (g : V d → ℝ) (m : ℝ) :=
  (K ×ˢ interval) ∩ {p | g p.1 ≤ (1-p.2)*m}

lemma under_compact (hk : IsCompact K) (hg : Continuous g) (m : ℝ) :
    IsCompact (under K g m) :=
  (hk.prod isCompact_Icc).inter_right (isClosed_le (hg.comp continuous_fst) (by fun_prop))

lemma under_filled (h0 : ∀ x ∈ A, g x = 0) (hm : 0 ≤ m) : Filled K A (under K g m) := by
  refine ⟨fun p hp => ⟨⟨hp.1.1,hp.2⟩,?_⟩,inter_subset_left⟩
  change g p.1 ≤ (1-p.2)*m
  rw [h0 _ hp.1.2]
  exact mul_nonneg (sub_nonneg.mpr hp.2.2) hm

lemma under_slice (hm : 0 < m) (hn : ∀ x, 0 ≤ g x) {x : V d} (hx : x ∈ K) :
    deficit (under K g m) x ≤ g x / m := by
  by_cases hl : 1 ≤ g x / m
  · exact (deficit_bounds _ _).2.trans hl
  have hle : 0 ≤ 1-g x/m := sub_nonneg.mpr (le_of_not_ge hl)
  have hsub : Icc 0 (1-g x/m) ⊆ Prod.mk x ⁻¹' under K g m := by
    intro t ht
    have ht' : t ≤ 1 := ht.2.trans (sub_le_self _ (div_nonneg (hn x) hm.le))
    refine ⟨⟨hx,ht.1,ht'⟩,?_⟩
    change g x ≤ (1-t)*m
    exact (div_le_iff₀ hm).mp (by linarith [ht.2])
  have hi : Icc 0 (1-g x/m) ⊆ interval :=
    Icc_subset_Icc_right (sub_le_self _ (div_nonneg (hn x) hm.le))
  have := unit_prob
  have hvol : unitLaw.real (Icc 0 (1-g x/m)) = 1-g x/m := by
    rw [unitLaw,measureReal_def,Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left hi,← measureReal_def,Real.volume_real_Icc,sub_zero,
      max_eq_left hle]
  have hq := measureReal_mono (μ := unitLaw) (compl_subset_compl.mpr hsub)
  rw [measureReal_compl measurableSet_Icc,probReal_univ,hvol,sub_sub_cancel] at hq
  exact hq

lemma under_mass (hk : IsConvexBody K) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ g x) (hm : 0 < m) (hp : 0 < n)
    (hsmall : (n:ℝ)*(∫ x, g x ∂uniformOn K) < m) :
    1-1/(n:ℝ) < mass K (under K g m) := by
  have := uniformOn_probability hk
  have hb := (under_compact hk.1 hg m).measurableSet
  have hi := int_on_body hk hg
  have hq := integral_mono_ae (deficit_int (μ := uniformOn K) hb) (hi.div_const m)
    ((uniformOn_ae hk.1).mono fun _ hx => under_slice hm hn hx)
  rw [deficit_avg hk hb,integral_div] at hq
  apply sub_lt_comm.mp
  refine hq.trans_lt ?_
  rw [div_lt_div_iff₀ hm (show (0:ℝ) < n by positivity),one_mul,mul_comm]
  exact hsmall

lemma under_sum {z : V d} (h : HasSum n (under K g m) z ((n:ℝ)-1)) :
    ∃ x ∈ fixedSum n K z, ∑ i, g (x i) ≤ m := by
  obtain ⟨p,hp,he⟩ := h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  rw [Prod.fst_sum] at h₁
  rw [Prod.snd_sum] at h₂
  refine ⟨fun i => (p i).1,⟨fun i => (hp i).1.1,h₁⟩,?_⟩
  have hle (i) : g (p i).1 ≤ (1-(p i).2)*m := (hp i).2
  refine (Finset.sum_le_sum (fun i _ => hle i)).trans_eq ?_
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,h₂]
  dsimp only
  ring

theorem top_test (hk : IsConvexBody K) (hn : 0 < n) (h : TopPoint n K A) :
    Test n K A := by
  have := uniformOn_probability hk
  intro g hg hg0 ha
  by_contra! hbad
  have hne : (fixedSum n K (n • center K)).Nonempty :=
    ⟨fun _ => center K,fun _ => center_mem hk,by simp⟩
  obtain ⟨x,hx,hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin n → V d => ∑ i, g (x i)) from
      continuous_finsetSum _ fun i _ => hg.comp (continuous_apply i)).continuousOn
  obtain ⟨a,hl,hu⟩ := exists_between (hbad x hx)
  have hp : 0 < a := (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg hg0)).trans_lt hl
  have hb := h (under K g a) (under_compact hk.1 hg a) (under_filled ha hp.le)
    (under_mass hk hg hg0 hp hn hl)
  obtain ⟨y,hy,he⟩ := under_sum hb
  exact hu.not_ge ((hmin hy).trans he)

theorem free_top_iff (hk : IsConvexBody K) (ha : IsClosed A) (hn : 2 ≤ n) :
    Free n K A ↔ TopPoint n K A := by
  refine ⟨fun h => ?_,fun h => (free_iff hk ha (by omega)).mpr (top_test hk (by omega) h)⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  exact middle_top hn (free_middle hk ha h)

theorem middle_iff (hk : IsConvexBody K) (ha : IsClosed A) (hn : 2 ≤ n) :
    Middle n K A ↔ TopPoint n K A := by
  refine ⟨middle_top hn,fun h => ?_⟩
  have hf := (free_top_iff hk ha hn).mpr h
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  exact free_middle hk ha hf

theorem cylinder_iff (hk : IsConvexBody K) (hn : 2 ≤ n) :
    TopPoint n K ∅ ↔ Exact n K := by
  constructor
  · intro h
    apply scalar_exact hk (by omega)
    intro f hf
    obtain ⟨a,ha,hmin⟩ := hk.1.exists_isMinOn (hk.2.2.mono interior_subset) hf.continuousOn
    let g (x : V d) := max (f x - f a) 0
    have hg : Continuous g := (hf.sub continuous_const).max continuous_const
    obtain ⟨x,hx,he⟩ := top_test hk (by omega) h g hg (fun _ => le_max_right _ _)
      (fun _ h => False.elim h)
    have h' (z) (hz : z ∈ K) : g z = f z - f a :=
      max_eq_left (sub_nonneg.mpr (hmin hz))
    have := uniformOn_probability hk
    have hi : (∫ z, g z ∂uniformOn K) = (∫ z, f z ∂uniformOn K) - f a := by
      have he' : (∫ z, g z ∂uniformOn K) = ∫ z, f z - f a ∂uniformOn K :=
        integral_congr_ae ((uniformOn_ae hk.1).mono h')
      rw [he',integral_sub (int_on_body hk hf) (integrable_const (f a)),
        integral_const,probReal_univ,one_smul]
    have hx' (i) : g (x i) = f (x i)-f a := h' _ (hx.1 i)
    simp only [hx',Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,hi,mul_sub] at he
    exact ⟨x,hx,by linarith only [he]⟩
  · rintro ⟨π,hπ,hm,hs⟩
    have := uniformOn_probability hk
    have ht (i : Fin n) : ∀ᵐ x ∂π, x i ∈ K := by
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hm]
      exact uniformOn_ae hk.1
    apply (free_top_iff hk isClosed_empty hn).mp
    refine ⟨uniformOn K,inferInstance,Measure.restrict_le_self,π,hπ,?_,hm⟩
    exact ((ae_all_iff.mpr ht).and hs).mono fun _ hh => ⟨hh.1,hh.2⟩

theorem cylinder_reduction : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → TopPoint (d+1) K ∅ := by
  rw [reduction]
  refine forall_congr' fun d => forall_congr' fun K =>
    forall_congr' fun hd => forall_congr' fun hk => ?_
  rw [residual_iff hk,cylinder_iff hk (by omega),exact_iff _ hk,show d-1+2=d+1 by omega]

end Wang.Layer
