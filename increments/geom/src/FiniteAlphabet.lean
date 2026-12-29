import BallWords
import FiniteReduction

/-! Approximate sum inequalities over finite alphabets give back an
exact common law. The error is determined by the common covering radius. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n : ℕ} {K A : Set (V d)} {B : Set (V d × ℝ)}

theorem word_limit (hk : IsConvexBody K) (hn : 0 < n)
    (h : Letters n K A) (hb : IsCompact B)
    (hf : Filled K A B) (hl : ((n:ℝ)-1)*volume.real K < (n:ℝ)*volume.real B) :
    ∃ p : Fin n → V d × ℝ, (∀ i, p i ∈ B) ∧
      (∑ i, (p i).1) = n • center K ∧ (n:ℝ)-1 ≤ ∑ i, (p i).2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hwords (m : ℕ) : ∃ w : Fin n → V d × ℝ, (∀ i, w i ∈ B) ∧
      dist (∑ i, (w i).1) (n • center K) ≤ (n:ℝ)*Width.eps m ∧
      (n:ℝ)-1 ≤ (∑ i, (w i).2) + n*Width.eps m := by
    obtain ⟨S,r,hr,hr',hs,hs',hv⟩ := finite_cover hk hn hb hf.2 hl (Width.eps_pos m)
    obtain ⟨w,hw,hw₁,hw₂⟩ := h S r hr hs' hv
    have he := mul_le_mul_of_nonneg_left hr' hp.le
    refine ⟨w,fun i => ?_,hw₁.trans he,hw₂.trans (add_le_add le_rfl he)⟩
    rcases hw i with ha|ha
    · exact hs ha
    exact hf.1 ⟨ha.1,show (w i).2 ∈ interval by rw [ha.2]; exact ⟨zero_le_one,le_rfl⟩⟩
  choose w hw h₁ h₂ using hwords
  obtain ⟨p,hp',φ,hφ,ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hb)).isSeqCompact
    (x := w) hw
  have hlim := (Width.eps_zero.comp hφ.tendsto_atTop).const_mul (n:ℝ)
  rw [mul_zero] at hlim
  refine ⟨p,hp',?_,?_⟩
  · have hc : Continuous (fun q : Fin n → V d × ℝ =>
        dist (∑ i, (q i).1) (n • center K)) := by fun_prop
    have he := le_of_tendsto_of_tendsto ((hc.tendsto p).comp ht) hlim
      (Eventually.of_forall fun m => h₁ (φ m))
    exact dist_eq_zero.mp (he.antisymm dist_nonneg)
  · have hc : Continuous (fun q : Fin n → V d × ℝ => ∑ i, (q i).2) := by fun_prop
    have he := ((hc.tendsto p).comp ht).add hlim
    rw [add_zero] at he
    exact ge_of_tendsto he (Eventually.of_forall fun m => h₂ (φ m))

theorem letters_test (hk : IsConvexBody K) (hn : 0 < n) (h : Letters n K A) :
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
  have hf : Filled K A (under K g a) := under_filled ha hp.le
  have hm := (threshold_volume hk hn hf.2).mp (under_mass hk hg hg0 hp hn hl)
  obtain ⟨p,hp',hs,ht⟩ := word_limit hk hn h (under_compact hk.1 hg a) hf hm
  have he (i) : g (p i).1 ≤ (1-(p i).2)*a := (hp' i).2
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle
  have hv : ∑ i, g (p i).1 ≤ a :=
    hle.trans (mul_le_of_le_one_left hp.le (by linarith only [ht]))
  exact hu.not_ge ((hmin (show (fun i => (p i).1) ∈ fixedSum n K (n • center K) from
    ⟨fun i => (hp' i).1.1,hs⟩)).trans hv)

theorem letters_iff (hk : IsConvexBody K) (ha : IsClosed A) (hn : 2 ≤ n) :
    Letters n K A ↔ Free n K A :=
  ⟨fun h => (free_iff hk ha (by omega)).mpr (letters_test hk (by omega) h),
    fun h => hit_letters hk ha ((hit_free hk ha hn).mpr h)⟩

theorem alphabet_reduction : WangProblem ↔
    ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → Letters (d+1) K ∅ := by
  rw [additive_reduction]
  constructor
  · exact fun h d K hd hk => hit_letters hk isClosed_empty (h d K hd hk)
  intro h d K hd hk
  exact (hit_free hk isClosed_empty (by omega)).mpr
    ((letters_iff hk isClosed_empty (by omega)).mp (h d K hd hk))

end Wang.Layer
