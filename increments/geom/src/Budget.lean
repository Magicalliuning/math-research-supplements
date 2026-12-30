import Contact
import Examples

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n : ℕ} {K : Set (V d)}

def center (K : Set (V d)) := ∫ x, x ∂uniformOn K

lemma id_int (hk : IsConvexBody K) : Integrable (fun x => x) (uniformOn K) := by
  have := uniformOn_probability hk
  have hi : Integrable (fun y => y) ((uniformOn K).restrict K) :=
    ContinuousOn.integrableOn_compact hk.1 continuous_id.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae hk.1)] at hi

lemma center_mem (hk : IsConvexBody K) : center K ∈ K := by
  have := uniformOn_probability hk
  exact hk.2.1.integral_mem hk.1.isClosed (uniformOn_ae hk.1) (id_int hk)

lemma int_on_body (hk : IsConvexBody K) {f : V d → ℝ} (hf : Continuous f) :
    Integrable f (uniformOn K) := by
  have := uniformOn_probability hk
  have hi : Integrable f ((uniformOn K).restrict K) :=
    ContinuousOn.integrableOn_compact hk.1 hf.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem (uniformOn_ae hk.1)] at hi

lemma scalar_exact (hk : IsConvexBody K) (hn : 0 < n)
    (h : ∀ f : V d → ℝ, Continuous f →
      ∃ x ∈ fixedSum n K (n • center K),
        ∑ i, f (x i) ≤ (n:ℝ) * ∫ y, f y ∂uniformOn K) : Exact n K := by
  have := uniformOn_probability hk
  have : NeZero n := ⟨hn.ne'⟩
  suffices H : Joint (fixedSum n K (n • center K)) (fun _ => uniformOn K) by
    obtain ⟨π,hπ,hx,hm⟩ := H
    exact ⟨π,hπ,hm,hx.mono fun _ hg => hg.2⟩
  apply JointMoment.joint (fixedSum_compact hk.1 _)
  intro f
  obtain ⟨x,hx,hl⟩ := h (fun y => ∑ i, f i y) (continuous_finsetSum _ fun i _ => (f i).continuous)
  let S (j : Fin n) := ∑ i, f i (x (i+j))
  let b := ∑ i, ∫ y, f i y ∂uniformOn K
  have he : (∑ j, S j) ≤ ∑ _ : Fin n, b := by
    unfold S b
    rw [Finset.sum_comm, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_comm,integral_finsetSum _ (fun i _ => (f i).integrable _)] at hl
    refine le_trans (le_of_eq ?_) hl
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j))
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨fun i => x (i+j),⟨fun i => hx.1 _,(Equiv.sum_comp (Equiv.addRight j) x).trans hx.2⟩,hj⟩

/-- A finite atomic allowance in each nonnegative test. Its location and
weights are quantified universally, subject only to the barycentre. -/
def AtomBudget (n : ℕ) (K : Set (V d)) : Prop :=
  ∀ (z : Fin (d+2) → V d) (w : Fin (d+2) → ℝ), (∀ i, z i ∈ K) →
    w ∈ stdSimplex ℝ (Fin (d+2)) → (∑ i, w i • z i) = center K →
    ∀ g : V d → ℝ, Continuous g → (∀ x ∈ K, 0 ≤ g x) →
    ∃ x ∈ fixedSum n K (n • center K),
      ∑ i, g (x i) ≤ (n:ℝ) * ((∫ y, g y ∂uniformOn K) + ∑ j, w j * g (z j))

theorem exact_of_budget (hk : IsConvexBody K) (hn : 0 < n) (h : AtomBudget n K) :
    Exact n K := by
  have hp := uniformOn_probability hk
  apply scalar_exact hk hn
  intro f hf
  have hc := center_mem hk
  have hne : (fixedSum n K (n • center K)).Nonempty :=
    ⟨fun _ => center K, fun _ => hc,by simp⟩
  obtain ⟨x,hx,hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin n → V d => ∑ i, f (x i)) from
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).continuousOn
  refine ⟨x,hx,?_⟩
  by_contra! hbad
  have hn' : (0:ℝ) < n := by positivity
  let ε := ((∑ i, f (x i)) - n * ∫ y, f y ∂uniformOn K) / n
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) hn'
  obtain ⟨L,b,z,w,hg,hz,hw,hc',hε⟩ := near_contacts hk.1 hc hf he
  let g := fun x => f x + L x - b
  obtain ⟨y,hy,hl⟩ := h z w hz hw hc' g ((hf.add L.continuous).sub continuous_const) hg
  have hL : ∑ i, L (y i) = (n:ℝ) * L (center K) := by
    rw [← map_sum,hy.2,map_nsmul,nsmul_eq_mul]
  have hi := L.integrable_comp (id_int hk)
  have hg' : (∫ x, g x ∂uniformOn K) = (∫ x, f x ∂uniformOn K) + L (center K) - b := by
    have hsum : Integrable (fun x => f x + L x) (uniformOn K) := (int_on_body hk hf).add hi
    unfold g
    rw [integral_sub hsum (integrable_const b),
      integral_add (int_on_body hk hf) hi, L.integral_comp_comm (id_int hk),
      integral_const,probReal_univ,one_smul]
    rfl
  rw [hg'] at hl
  simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,hL,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hmin' : ∑ i, f (x i) ≤ ∑ i, f (y i) := hmin hy
  have hε' := (lt_div_iff₀ hn').mp hε
  linarith only [hl,hmin',hε']

theorem budget_iff (hk : IsConvexBody K) (hn : 0 < n) :
    AtomBudget n K ↔ CompletelyMixable n (uniformOn K) := by
  rw [← exact_iff K hk n]
  refine ⟨exact_of_budget hk hn,?_⟩
  rintro ⟨π,hπ,hm,hs⟩ z w hz hw _ g hg hpos
  have hx : ∀ᵐ x ∂π, x ∈ fixedSum n K (n • center K) := by
    have ha : ∀ᵐ x ∂π, ∀ i, x i ∈ K := by
      apply ae_all_iff.mpr
      intro i
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hm]
      exact uniformOn_ae hk.1
    exact ha.and hs
  have hi (i : Fin n) : Integrable g (π.map (fun x => x i)) := by
    rw [hm]; exact int_on_body hk hg
  have hj (i) : Integrable (fun x => g (x i)) π :=
    (hi i).comp_measurable (measurable_pi_apply i)
  have he (i) : (∫ x, g (x i) ∂π) = ∫ y, g y ∂uniformOn K := by
    rw [← hm i,integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  obtain ⟨x,hx',hle⟩ := sample_le hx (integrable_finsetSum _ fun i _ => hj i)
  refine ⟨x,hx',hle.trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hpos _ (hz i)))) (by positivity)

end Wang
