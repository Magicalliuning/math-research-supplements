import ReserveDual
import ScalarDual

/-! The uniform-reserve theorem using the problem's own coupling predicate. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace CentralInterval

def blend (R c : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal c • volume.restrict (Ioc (-R) R) + μ

private lemma nonnegative {R c : ℝ} (hR : 0 < R)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) (hc : 4 * μ.real univ ≤ c * R)
    (f : ℝ → ℝ) (hf : Continuous f) (h : Triple R f) :
    0 ≤ ∫ x, f x ∂blend R c μ := by
  have hr : -R ≤ R := by linarith
  have hpos : 0 ≤ c := nonneg_of_mul_nonneg_left ((show 0 ≤ 4 * μ.real univ by
    positivity).trans hc) hR
  have hf₁ : Integrable f (volume.restrict (Ioc (-R) R)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp (hf.intervalIntegrable _ _)
  have hf₂ : Integrable f μ := by
    have hi := hf.continuousOn.integrableOn_compact (isCompact_Icc (a := -R) (b := R)) (μ := μ)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  rw [blend,integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top) hf₂,
    integral_smul_measure,ENNReal.toReal_ofReal hpos,smul_eq_mul,
    ← intervalIntegral.integral_of_le hr]
  exact reserve hR hf h μ hs hm c hc

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The probability distribution of a uniform interval part plus a small
arbitrary centred remainder on the same interval admits three copies with
constant sum, including after any affine embedding in Euclidean space. -/
theorem reserve_mix {R c : ℝ} (hR : 0 < R)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hm : (∫ x, x ∂μ) = 0) (hc : 4 * μ.real univ ≤ c * R)
    [IsProbabilityMeasure (blend R c μ)] {d : ℕ} (z v : E d) :
    CompletelyMixable 3 ((blend R c μ).map (fun t => z + t • v)) := by
  let g := fun t : ℝ => z + t • v
  have hg : Continuous g := by unfold g; fun_prop
  let K := g '' Icc (-R) R
  let ν := (blend R c μ).map g
  have hp : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hg.measurable.aemeasurable
  let s := z + z + z
  have ht (x y w : ℝ) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R)
      (hw : w ∈ Icc (-R) R) (he : x+y+w=0) :
      ![g x,g y,g w] ∈ fixedSum 3 K s := by
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨x,hx,rfl⟩
      · exact ⟨y,hy,rfl⟩
      · exact ⟨w,hw,rfl⟩
    · rw [Fin.sum_univ_three]
      change z+x • v+(z+y • v)+(z+w • v) = s
      calc
        _ = z+z+z+(x+y+w) • v := by rw [add_smul,add_smul]; abel
        _ = s := by rw [he,zero_smul,add_zero]
  have h0 : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
  have hK : IsCompact K := isCompact_Icc.image hg
  apply mix_of_scalar (by decide : 0 < 3) hK ν s
  intro f
  let F := fun X : Fin 3 → E d => ∑ i, f (X i)
  have hF : Continuous F := by unfold F; fun_prop
  have hne : (fixedSum 3 K s).Nonempty := ⟨_,ht 0 0 0 h0 h0 h0 (by ring)⟩
  obtain ⟨Y,hY,hmin⟩ := (fixedSum_compact hK s).exists_isMinOn hne hF.continuousOn
  let b := F Y / 3
  have htr : Triple R (fun t => f (g t) - b) := by
    intro x hx y hy w hw he
    have h := hmin (ht x y w hx hy hw he)
    change F Y ≤ ∑ i, f (![g x,g y,g w] i) at h
    rw [Fin.sum_univ_three] at h
    change F Y ≤ f (g x) + f (g y) + f (g w) at h
    unfold b
    linarith
  have ht' := nonnegative hR μ hs hm hc _ ((f.continuous.comp hg).sub continuous_const) htr
  have hfg : Integrable (fun x => f (g x)) (blend R c μ) :=
    (f.compContinuous ⟨g,hg⟩).integrable _
  change 0 ≤ ∫ t, f (g t) - b ∂blend R c μ at ht'
  rw [integral_sub hfg (integrable_const _),integral_const,probReal_univ,one_smul] at ht'
  refine ⟨Y,hY,?_⟩
  change F Y ≤ (↑(3:ℕ):ℝ) * ∫ x, f x ∂(blend R c μ).map g
  rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  unfold b at ht'
  norm_num
  linarith

#print axioms reserve_mix
end CentralInterval
