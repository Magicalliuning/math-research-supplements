import TurnMotion
import Closure

/-! A volume-preserving period-three extension gives both constant
vector sum and constant perimeter for a polygonal support function. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter

def Balanced (P : Plane → ℝ) : Set (Fin 3 → Plane) :=
  {x | ∑ i, x i = 0} ∩ {x | ∑ i, P (x i) = 2}

lemma balanced_closed {P : Plane → ℝ} (hc : Continuous P) : IsClosed (Balanced P) :=
  (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => hc.comp (continuous_apply i))
        continuous_const)

namespace Fan

variable {F : Fan}

lemma region_body (hK : IsCompact F.region) : Body F.region :=
  ⟨hK,F.region_convex,0,F.origin⟩

lemma domain_body (hK : IsCompact F.region) : Body F.domain := by
  have hI : Body (Icc (0:ℝ) 2) := by
    refine ⟨isCompact_Icc,convex_Icc _ _,?_⟩
    rw [interior_Icc]
    exact nonempty_Ioo.mpr (by norm_num)
  exact (region_body hK).prod hI

lemma domain_prob (hK : IsCompact F.region) :
    IsProbabilityMeasure (uniform volume F.domain) := by
  rw [Measure.volume_eq_prod]
  exact (domain_body hK).prob _

lemma first_marginal (hK : IsCompact F.region) :
    (uniform volume F.domain).map Prod.fst = uniform volume F.region := by
  have := domain_prob hK
  have : IsProbabilityMeasure ((uniform volume F.domain).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  apply uniform_unique (a := (volume F.domain)⁻¹ * (volume (Icc (0:ℝ) 2)))
  rw [uniform,Measure.map_smul,domain,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.map_fst_prod,Measure.restrict_apply_univ,smul_smul]

lemma three_cycle {p q r s : State}
    (hp : p ∈ F.good) (hq : q ∈ F.good) (hr : r ∈ F.good)
    (he : F.Edge p q) (he' : F.Edge q r) (he'' : F.Edge r s) :
    s = p ∧ ![p.1,q.1,r.1] ∈ Balanced F.p := by
  have h₀ := he.close he' hq
  have h₁ := he'.close he'' hr
  have ht : s.1 = p.1 := by rw [← h₁,← h₀]; abel
  have heq : -r.1-s.1 = q.1 := by rw [ht,← h₀]; abel
  obtain ⟨a,ha,hu⟩ := he''.2
  obtain ⟨b,hb,hv⟩ := he.1.label
  rw [ht] at ha
  rw [heq,(F.regular hp).single a b ha hb] at hu
  refine ⟨Prod.ext ht (hu.symm.trans hv),?_⟩
  constructor
  · rw [mem_ofPred_eq,Fin.sum_univ_three]
    change p.1 + q.1 + r.1 = 0
    rw [← h₀]
    abel
  · rw [mem_ofPred_eq,Fin.sum_univ_three]
    change F.p p.1 + F.p q.1 + F.p r.1 = 2
    rw [← h₀]
    exact he.1.perimeter

theorem period_three (hK : IsCompact F.region) :
    ∃ T : State → State, MeasurePreserving T (uniform volume F.domain)
      (uniform volume F.domain) ∧
      ∀ᵐ p ∂uniform volume F.domain, T (T (T p)) = p ∧
        ![p.1,(T p).1,(T (T p)).1] ∈ Balanced F.p := by
  obtain ⟨T,hT,he⟩ := F.motion hK
  refine ⟨T,hT.smul_measure _,?_⟩
  apply Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le
  have hg := F.good_ae.and he
  have ht := hT.quasiMeasurePreserving.ae hg
  filter_upwards [hg,ht,hT.quasiMeasurePreserving.ae ht] with p hp hq hr
  exact three_cycle hp.1 hq.1 hr.1 hp.2 hq.2 hr.2

theorem polygon_perimeter (hK : IsCompact F.region) :
    Joint (Balanced F.p) (fun _ => uniform volume F.region) := by
  obtain ⟨T,ht,hb⟩ := period_three hK
  have := domain_prob hK
  let G : Fin 3 → State → Plane := ![Prod.fst,Prod.fst ∘ T,Prod.fst ∘ T ∘ T]
  have hg (i : Fin 3) : Measurable (G i) := by
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp ht.measurable
    · exact measurable_fst.comp (ht.measurable.comp ht.measurable)
  have he (i : Fin 3) : (uniform volume F.domain).map (G i) = uniform volume F.region := by
    fin_cases i
    · exact first_marginal hK
    · change (uniform volume F.domain).map (Prod.fst ∘ T) = _
      rw [← Measure.map_map measurable_fst ht.measurable,ht.map_eq,first_marginal hK]
    · change (uniform volume F.domain).map (Prod.fst ∘ T ∘ T) = _
      rw [← Measure.map_map measurable_fst (ht.measurable.comp ht.measurable),
        ← Measure.map_map ht.measurable ht.measurable,ht.map_eq,ht.map_eq,first_marginal hK]
  have hm : ∀ᵐ p ∂uniform volume F.domain, (fun i => G i p) ∈ Balanced F.p := by
    filter_upwards [hb] with p hp
    have h : (fun i => G i p) = ![p.1,(T p).1,(T (T p)).1] := by
      funext i; fin_cases i <;> rfl
    rw [h]
    exact hp.2
  rw [← show (fun i => (uniform volume F.domain).map (G i)) =
    fun _ => uniform volume F.region from funext he]
  exact push_joint G hg (balanced_closed F.p_cont).measurableSet hm

end Fan
end Wang.Perimeter
