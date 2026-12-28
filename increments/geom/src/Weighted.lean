import FiberLift

noncomputable section
open MeasureTheory Set Filter
namespace Wang

section Transport
variable {I X Y Ω : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y]

lemma push_joint {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (F : I → Ω → X) (hF : ∀ i, Measurable (F i))
    {C : Set (I → X)} (hc : MeasurableSet C)
    (h : ∀ᵐ t ∂ρ, (fun i => F i t) ∈ C) :
    Joint C (fun i => ρ.map (F i)) := by
  let G (t : Ω) (i : I) := F i t
  have hg : Measurable G := measurable_pi_lambda _ hF
  refine ⟨ρ.map G, Measure.isProbabilityMeasure_map hg.aemeasurable,
    (ae_map_iff hg.aemeasurable hc).mpr h, fun i => ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) hg]
  rfl

lemma Joint.push {C : Set (I → X)} {ν : I → Measure X}
    (h : Joint C ν) (F : I → X → Y) (hF : ∀ i, Measurable (F i))
    {D : Set (I → Y)} (hd : MeasurableSet D)
    (hsub : ∀ x ∈ C, (fun i => F i (x i)) ∈ D) :
    Joint D (fun i => (ν i).map (F i)) := by
  obtain ⟨ρ,hρ,hs,hm⟩ := h
  have he (i : I) : (ν i).map (F i) = ρ.map (F i ∘ (fun x => x i)) := by
    rw [← hm i, Measure.map_map (hF i) (measurable_pi_apply i)]
  simp_rw [he]
  exact push_joint _ (fun i => (hF i).comp (measurable_pi_apply i)) hd (hs.mono hsub)

end Transport

section Linear
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {m n : ℕ}

def level (w : Fin n → ℝ) (s : E) := {x : Fin n → E | ∑ i, w i • x i = s}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma level_closed (w : Fin n → ℝ) (s : E) : IsClosed (level w s) :=
  isClosed_eq (continuous_finsetSum _ fun i _ =>
    continuous_const.smul (continuous_apply i)) continuous_const

/-- Allow zero row weights. The second argument is a lower bound on total
weight divided by the largest weight. -/
def Weighted (μ : Measure E) (m : ℕ) (c : E) : Prop :=
  ∀ {n : ℕ} (w : Fin n → ℝ) (T : ℝ), 0 < T → (∀ i, w i ∈ Icc 0 T) →
    ∑ i, w i = (m : ℝ) * T →
    Joint (level w ((∑ i, w i) • c)) (fun _ => μ)

variable {μ : Measure E} {ν : Measure G} {c : E} {b : G}

omit [BorelSpace E] [SecondCountableTopology E] in
lemma Weighted.weaken (h : Weighted μ m c) {k : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    Weighted μ k c := by
  intro n w T ht hw hs
  have hm' : (0:ℝ) < m := by positivity
  have hk' : (m:ℝ) ≤ k := by exact_mod_cast hk
  have hh : T ≤ (k:ℝ) * T / m :=
    (le_div_iff₀ hm').mpr (by rw [mul_comm T]; exact mul_le_mul_of_nonneg_right hk' ht.le)
  exact h w _ (ht.trans_le hh) (fun i => ⟨(hw i).1, (hw i).2.trans hh⟩)
    (hs.trans (mul_div_cancel₀ _ hm'.ne').symm)

omit [SecondCountableTopology E] in
lemma Weighted.linear (h : Weighted μ m c) (L : E →L[ℝ] G) :
    Weighted (μ.map L) m (L c) := by
  intro n w T ht hw hs
  apply (h w T ht hw hs).push (fun _ => L) (fun _ => L.continuous.measurable)
    (level_closed _ _).measurableSet
  intro x hx
  change (∑ i, w i • L (x i)) = (∑ i, w i) • L c
  simpa only [map_sum,map_smul] using congrArg L
    (show ∑ i, w i • x i = (∑ i, w i) • c from hx)

lemma Weighted.prod (h : Weighted μ m c) (g : Weighted ν m b)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Weighted (μ.prod ν) m (c,b) := by
  intro n w T ht hw hs
  obtain ⟨π,hπ,hx,hπm⟩ := h w T ht hw hs
  obtain ⟨σ,hσ,hy,hσm⟩ := g w T ht hw hs
  let F (i : Fin n) : (Fin n → E) × (Fin n → G) → E × G :=
    Prod.map (fun x => x i) (fun y => y i)
  have he (i : Fin n) : μ.prod ν = (π.prod σ).map (F i) := by
    unfold F
    rw [← Measure.map_prod_map π σ (measurable_pi_apply i) (measurable_pi_apply i), hπm, hσm]
  have he' : (fun _ : Fin n => μ.prod ν) = (fun i => (π.prod σ).map (F i)) :=
    funext he
  rw [he']
  apply push_joint _ (fun i => (measurable_pi_apply i).prodMap (measurable_pi_apply i))
    (level_closed _ _).measurableSet
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hy] with p hp hq
  change (∑ i, w i • (p.1 i, p.2 i)) = (∑ i, w i) • (c,b)
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact hp
  · rw [Prod.snd_sum]
    exact hq

end Linear
end Wang
