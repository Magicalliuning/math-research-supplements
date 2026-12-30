import SignedFrames

/-! Domination and even tests. Empty space outside the compact support
does not have to satisfy the pair lower bound. -/
noncomputable section
open Set MeasureTheory ConeRows
open OMA.S_finance_convex_body_complete_mixability
namespace SymmetricReserve

variable {d n k j : ℕ} {K : Set (E d)} {μ ν σ : Measure (E d)}
    {f : Test d} {c t : ℝ}

def reflect (μ : Measure (E d)) := μ.map (fun x => -x)

def negTest (f : Test d) := f.compContinuous (⟨fun x => -x,by fun_prop⟩ : C(E d,E d))

def pair (f : Test d) (x : E d) := (f x+f (-x))/2

def gap (f : Test d) (c : ℝ) : Test d :=
  (1/2:ℝ) • (f+negTest f) - BoundedContinuousFunction.const _ c

lemma gap_val (f : Test d) (c : ℝ) (x : E d) :
    gap f c x = pair f x-c := by
  change (1/2:ℝ)*(f x+f (-x))-c = _
  unfold pair
  ring

lemma eval_gap (μ : Measure (E d)) [IsProbabilityMeasure μ] (f : Test d) (c : ℝ) :
    eval μ (gap f c) = (eval μ f + eval (reflect μ) f)/2 - c := by
  have h : eval (reflect μ) f = eval μ (negTest f) :=
    integral_map (by fun_prop : Measurable (fun x : E d => -x)).aemeasurable
      f.continuous.aestronglyMeasurable
  rw [h]
  unfold eval
  change (∫ x, (1/2:ℝ)*(f x+negTest f x)-c ∂μ) = _
  have hi : Integrable (fun x => f x+negTest f x) μ :=
    (f.integrable _).add ((negTest f).integrable _)
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,integral_add (f.integrable _) ((negTest f).integrable _)]
  ring

lemma gap_even (h : reflect μ = μ) [IsProbabilityMeasure μ] (f : Test d) (c : ℝ) :
    eval μ (gap f c) = eval μ f - c := by
  rw [eval_gap,h]
  ring

lemma eval_dom [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ K)
    {g : Test d} (hg : ∀ x ∈ K, 0 ≤ g x)
    (ht : 0 ≤ t) (hd : ν ≤ ENNReal.ofReal t • μ) :
    eval ν g ≤ t*eval μ g := by
  have hh : 0 ≤ᵐ[μ] (fun x => g x) := hs.mono fun x hx => hg x hx
  have h' : 0 ≤ᵐ[ENNReal.ofReal t • μ] (fun x => g x) := by
    rw [Filter.EventuallyLE,ae_iff,Measure.smul_apply]
    rw [Filter.EventuallyLE,ae_iff] at hh
    rw [hh,smul_zero]
  have h := integral_mono_measure hd h' ((g.integrable μ).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal ht,smul_eq_mul] at h
  exact h

lemma eval_lower [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂μ, x ∈ K) {g : Test d} (hg : ∀ x ∈ K, 0 ≤ g x)
    (ht : 0 ≤ t) (hd : ENNReal.ofReal t • ν ≤ μ) :
    t*eval ν g ≤ eval μ g := by
  have hh : 0 ≤ᵐ[μ] (fun x => g x) := hs.mono fun x hx => hg x hx
  have h := integral_mono_measure hd hh (g.integrable μ)
  rw [integral_smul_measure,ENNReal.toReal_ofReal ht,smul_eq_mul] at h
  exact h

lemma pair_min (hK : IsCompact K) (hz : 0 ∈ K) (f : Test d) :
    ∃ v ∈ K, ∀ x ∈ K, 0 ≤ gap f (pair f v) x := by
  obtain ⟨v,hv,hm⟩ := hK.exists_isMinOn ⟨0,hz⟩
    (show Continuous (pair f) by unfold pair; fun_prop).continuousOn
  exact ⟨v,hv,fun x hx => by rw [gap_val]; exact sub_nonneg.mpr (hm hx)⟩

#print axioms eval_gap
#print axioms eval_dom
#print axioms eval_lower
end SymmetricReserve
