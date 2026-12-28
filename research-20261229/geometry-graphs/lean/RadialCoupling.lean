import RadialPolar

/-! A common compact convex support, a symmetric polar law, and no
regularity of the boundary. The final three rows have laws μ, μ, μ_{2/5}. -/
noncomputable section
open MeasureTheory Set RadialTriangle
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

variable {K : Set (E 2)} {μ ν : Measure (E 2)} [IsProbabilityMeasure ν]

private lemma point_test (hk : Convex ℝ K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hn : scaled ν (-1) = ν)
    (F : Fin 3 → Test 2) (b : ℝ)
    (hb : ∀ x ∈ fixedSum 3 K 0, b ≤ ∑ i, F i (x i))
    (r t u : ℝ) (hr : |r| ≤ 1) (ht : |t| ≤ 1) (hu : |u| ≤ 1) (he : r+t+u=0) :
    b ≤ value ν (F 0) r + value ν (F 1) t + value ν (F 2) u := by
  have hsymm : ∀ᵐ x ∂ν, -x ∈ K := by
    have ht' : ∀ᵐ x ∂scaled ν (-1), x ∈ K := by rw [hn]; exact hs
    have ha := ae_of_ae_map (μ := ν)
      (show Measurable (fun x : E 2 => (-1:ℝ) • x) by fun_prop).aemeasurable ht'
    simpa using ha
  have hiv (i : Fin 3) (a : ℝ) : Integrable (fun x => F i (a • x)) ν :=
    ((F i).compContinuous (⟨fun x => a • x,by fun_prop⟩ : C(E 2,E 2))).integrable _
  have hh : (∫ _x, b ∂ν) ≤ ∫ x, F 0 (r • x)+F 1 (t • x)+F 2 (u • x) ∂ν := by
    apply integral_mono_ae (integrable_const _) (((hiv 0 r).add (hiv 1 t)).add (hiv 2 u))
    filter_upwards [hs,hsymm] with x hx hx'
    have hg (a : ℝ) (h : |a| ≤ 1) : a • x ∈ K := by
      rcases le_total 0 a with ha|ha
      · exact hk.smul_mem_of_zero_mem hz hx ⟨ha,(le_abs_self _).trans h⟩
      have hv := hk.smul_mem_of_zero_mem hz hx'
        (show -a ∈ Icc (0:ℝ) 1 from ⟨neg_nonneg.mpr ha,(neg_le_abs _).trans h⟩)
      simpa using hv
    have hm : ![r • x,t • x,u • x] ∈ fixedSum 3 K 0 := by
      constructor
      · intro i
        fin_cases i
        · exact hg r hr
        · exact hg t ht
        · exact hg u hu
      rw [Fin.sum_univ_three]
      change r • x + t • x + u • x = 0
      rw [← add_smul,← add_smul,he,zero_smul]
    simpa [Fin.sum_univ_three] using hb _ hm
  have hsum : Integrable (fun x => F 0 (r • x) + F 1 (t • x)) ν :=
    (hiv 0 r).add (hiv 1 t)
  rw [integral_const,probReal_univ,one_smul,integral_add hsum (hiv 2 u),
    integral_add (hiv 0 r) (hiv 1 t)] at hh
  exact hh

variable [IsProbabilityMeasure μ]

lemma vector_bound (hp : Polar μ ν) (hk : Convex ℝ K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hn : scaled ν (-1) = ν)
    (F : Fin 3 → Test 2) (b : ℝ)
    (hb : ∀ x ∈ fixedSum 3 K 0, b ≤ ∑ i, F i (x i)) :
    b ≤ (∫ x, F 0 x ∂μ) + (∫ x, F 1 x ∂μ) + ∫ x, F 2 x ∂scaled μ (2/5) := by
  rw [scaled_integral,← radial_beta hp (F 2) 2,← radial_pair hp (F 0) (F 1)]
  apply radius_bound
  · exact ((value_cont ν (F 0+F 1)).comp (show Continuous (fun t : ℝ => t/5) by fun_prop)).div_const 2
  · exact (value_cont ν (F 2)).comp (by fun_prop)
  rintro x y z ⟨hx,hy,hz',hz'',he⟩
  have hx' : |x/5| ≤ (1:ℝ) := by rw [abs_le]; constructor <;> linarith
  have hy' : |y/5| ≤ (1:ℝ) := by rw [abs_le]; constructor <;> linarith
  have ht : |z/5| ≤ (1:ℝ) := by rw [abs_le]; constructor <;> linarith
  have h₁ := point_test hk hz hs hn F b hb (x/5) (-(y/5)) (z/5)
    hx' (by rwa [abs_neg]) ht (by linarith)
  have h₂ := point_test hk hz hs hn F b hb (-(y/5)) (x/5) (z/5)
    (by rwa [abs_neg]) hx' ht (by linarith)
  rw [minus_value hn] at h₁ h₂
  rw [value_add,value_add]
  linarith

theorem radial_coupling (hp : Polar μ ν) (hc : IsCompact K) (hk : Convex ℝ K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hn : scaled ν (-1) = ν) :
    ∃ π : Measure (Fin 3 → E 2), IsProbabilityMeasure π ∧
      (∀ᵐ x ∂π, x ∈ fixedSum 3 K 0) ∧
      π.map (fun x => x 0) = μ ∧ π.map (fun x => x 1) = μ ∧
      π.map (fun x => x 2) = scaled μ (2/5) := by
  let ρ : Fin 3 → Measure (E 2) := ![μ,μ,scaled μ (2/5)]
  have : ∀ i, IsProbabilityMeasure (ρ i) := by
    intro i
    fin_cases i
    · exact ‹IsProbabilityMeasure μ›
    · exact ‹IsProbabilityMeasure μ›
    · exact scaled_prob μ _
  have hm (F : Fin 3 → Test 2) :
      ∃ x ∈ fixedSum 3 K 0, ∑ i, F i (x i) ≤ ∑ i, ∫ y, F i y ∂ρ i := by
    let g := fun x : Fin 3 → E 2 => ∑ i, F i (x i)
    have hg : Continuous g := by unfold g; fun_prop
    have hne : (fixedSum 3 K 0).Nonempty := ⟨0,fun _ => hz,by simp⟩
    obtain ⟨x,hx,hmin⟩ := (fixedSum_compact hc 0).exists_isMinOn hne hg.continuousOn
    refine ⟨x,hx,?_⟩
    rw [Fin.sum_univ_three (f := fun i => ∫ y, F i y ∂ρ i)]
    exact vector_bound hp hk hz hs hn F (g x) fun y hy => hmin hy
  obtain ⟨π,hπ,hk',hr⟩ := JointMoment.joint (fixedSum_compact hc 0) ρ hm
  exact ⟨π,hπ,hk',hr 0,hr 1,hr 2⟩

#print axioms vector_bound
#print axioms radial_coupling
end ConeRows
