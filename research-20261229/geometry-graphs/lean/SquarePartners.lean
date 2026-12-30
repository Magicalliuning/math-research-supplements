import SquareUniform

/-! A prescribed centred law, including atomic laws, and three uniform
square marginals. The compact joint-moment lemma recovers the entire law. -/
noncomputable section
open MeasureTheory Set
namespace SquareFan

def law (μ : Measure Plane) : Fin 4 → Measure Plane :=
  ![μ,uniformQ,uniformQ,uniformQ]

def balanced : Set (Fin 4 → Plane) :=
  {v | (∀ i, v i ∈ Q) ∧ v 1 + v 2 + v 3 = v 0}

variable (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Q) (h₁ : (∫ x, x.1 ∂μ) = 0) (h₂ : (∫ x, x.2 ∂μ) = 0)
include hs h₁ h₂

lemma square_test (F : Fin 4 → BoundedContinuousFunction Plane ℝ) (b : ℝ)
    (hb : ∀ v ∈ balanced, b ≤ ∑ i, F i (v i)) :
    b ≤ ∑ i, ∫ x, F i x ∂law μ i := by
  let g := fun y : Plane => F 1 y + F 2 y + F 3 y
  have hg : Continuous g := by unfold g; fun_prop
  have ig : Integrable g uniformQ :=
    (((F 1).integrable _).add ((F 2).integrable _)).add ((F 3).integrable _)
  have hi₁ : Integrable (fun x : Plane => x.1) μ := by
    refine (integrable_const (1 : ℝ)).mono' continuous_fst.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hx.1
  have hi₂ : Integrable (fun x : Plane => x.2) μ := by
    refine (integrable_const (1 : ℝ)).mono' continuous_snd.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hx.2
  let H := fun x : Plane => avg g + x.1*(eastSlope g/4) + x.2*(northSlope g/4)
  have iH : Integrable H μ :=
    ((integrable_const _).add (hi₁.mul_const _)).add (hi₂.mul_const _)
  have hH : (∫ x, H x ∂μ) = (∫ y, F 1 y ∂uniformQ)+(∫ y, F 2 y ∂uniformQ)+
      (∫ y, F 3 y ∂uniformQ) := by
    have il : Integrable (fun x : Plane => avg g + x.1 * (eastSlope g/4)) μ :=
      (integrable_const _).add (hi₁.mul_const _)
    unfold H
    rw [integral_add il (hi₂.mul_const _),
      integral_add (integrable_const _) (hi₁.mul_const _),
      integral_mul_const,integral_mul_const,h₁,h₂,integral_const,probReal_univ,one_smul,
      zero_mul,zero_mul,add_zero,add_zero,← uniform_avg hg ig]
    have ip : Integrable (fun y => F 1 y + F 2 y) uniformQ :=
      ((F 1).integrable _).add ((F 2).integrable _)
    unfold g
    rw [integral_add ip ((F 3).integrable _),
      integral_add ((F 1).integrable _) ((F 2).integrable _)]
  have ih : (∫ x, b-F 0 x ∂μ) ≤ ∫ x, H x ∂μ := by
    apply integral_mono_ae ((integrable_const _).sub ((F 0).integrable _)) iH
    filter_upwards [hs] with x hx
    change b - F 0 x ≤ H x
    apply point_bound hg hx
    intro y hy z hz t ht he
    have perm (p q r : Plane) (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q)
        (h : p+q+r=x) : b ≤ F 0 x + F 1 p + F 2 q + F 3 r := by
      have hv : ![x,p,q,r] ∈ balanced := by
        refine ⟨?_,h⟩
        intro i
        fin_cases i
        · exact hx
        · exact hp
        · exact hq
        · exact hr
      have hm := hb _ hv
      rw [Fin.sum_univ_four] at hm
      exact hm
    unfold g
    linarith only [perm y z t hy hz ht he,
      perm z t y hz ht hy (by rw [← he]; abel),
      perm t y z ht hy hz (by rw [← he]; abel)]
  rw [integral_sub (integrable_const _) ((F 0).integrable _),integral_const,probReal_univ,
    one_smul,hH] at ih
  rw [Fin.sum_univ_four]
  change b ≤ (∫ x, F 0 x ∂μ) + (∫ x, F 1 x ∂uniformQ) + (∫ x, F 2 x ∂uniformQ) +
    (∫ x, F 3 x ∂uniformQ)
  linarith only [ih]

/-- Any centred law on the square is a sum of three uniform square laws. -/
theorem three_partners :
    ∃ π : Measure (Fin 4 → Plane), IsProbabilityMeasure π ∧
      (∀ᵐ v ∂π, (∀ i, v i ∈ Q) ∧ v 1 + v 2 + v 3 = v 0) ∧
      ∀ i, π.map (fun v => v i) = law μ i := by
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hc : IsCompact balanced :=
    (isCompact_pi_infinite (fun _ : Fin 4 => hQ)).inter_right
      (isClosed_eq (by fun_prop : Continuous (fun v : Fin 4 → Plane => v 1 + v 2 + v 3))
        (continuous_apply 0))
  have hp : ∀ i, IsProbabilityMeasure (law μ i) := by
    intro i
    fin_cases i
    · exact inferInstanceAs (IsProbabilityMeasure μ)
    · exact prob_uniformQ
    · exact prob_uniformQ
    · exact prob_uniformQ
  apply JointMoment.joint hc (law μ)
  intro F
  have hn : balanced.Nonempty := ⟨fun _ => 0,fun _ => zero_in,by simp⟩
  let φ := fun v : Fin 4 → Plane => ∑ i, F i (v i)
  have hφ : Continuous φ := by unfold φ; fun_prop
  obtain ⟨v,hv,hm⟩ := hc.exists_isMinOn hn hφ.continuousOn
  exact ⟨v,hv,square_test μ hs h₁ h₂ F (φ v) (fun _ hw => hm hw)⟩

#print axioms square_test
#print axioms three_partners
end SquareFan
