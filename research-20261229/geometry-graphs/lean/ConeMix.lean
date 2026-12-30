import ConeMeasure

/-! A cone partner gives complete mixability for the original probability
law with no density hypothesis on a candidate coupling. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

variable {d k : ℕ} {K : Set (E d)} {μ ν : Measure (E d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def Partners (k : ℕ) (K : Set (E d)) (μ ν : Measure (E d)) : Prop :=
  ∃ π : Measure (Fin (k+1) → E d), IsProbabilityMeasure π ∧
    (∀ᵐ x ∂π, x ∈ fixedSum (k+1) K 0) ∧
    π.map (fun x => x 0) = ν ∧
    ∀ i : Fin k, π.map (fun x => x i.succ) = μ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Partners.test (h : Partners k K μ ν) (hk : Convex ℝ K) (h₀ : 0 ∈ K)
    (f : Test d) (b : ℝ) (hmin : ∀ x ∈ fixedSum (k+1) K 0, b ≤ ∑ i, f (x i))
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    b ≤ k * value μ f r + value ν f r := by
  obtain ⟨π,hπ,hs,hν,hμ⟩ := h
  let F := f.compContinuous (⟨fun x => r • x,by fun_prop⟩ : C(E d,E d))
  let G := fun (i : Fin (k+1)) => F.compContinuous
      (⟨fun x => x i,continuous_apply i⟩ : C(Fin (k+1) → E d,E d))
  have hi (i) : Integrable (fun x => G i x) π := (G i).integrable π
  have he (i : Fin (k+1)) : (∫ x, G i x ∂π) = value (π.map (fun x => x i)) f r := by
    change (∫ x, F (x i) ∂π) = ∫ x, F x ∂π.map (fun x => x i)
    rw [integral_map (measurable_pi_apply i).aemeasurable F.continuous.aestronglyMeasurable]
  have hv : (∫ _x, b ∂π) ≤ ∫ x, ∑ i, G i x ∂π := by
    apply integral_mono_ae (integrable_const _)
      (integrable_finsetSum _ (fun i _ => hi i))
    filter_upwards [hs] with x hx
    refine hmin (fun i => r • x i) ⟨?_,?_⟩
    · exact fun i => hk.smul_mem_of_zero_mem h₀ (hx.1 i) (Ioo_subset_Icc_self hr)
    · rw [← Finset.smul_sum,hx.2,smul_zero]
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i),
      Fin.sum_univ_succ] at hv
  simpa [he,hν,hμ,add_comm] using hv

theorem cone_mix (hd : 0 < d) (hK : IsCompact K) (hk : Convex ℝ K) (h₀ : 0 ∈ K)
    (hp : Polar μ ν) (h : Partners k K μ ν) : CompletelyMixable (k+1) μ := by
  apply mix_of_scalar (Nat.succ_pos k) hK μ 0
  intro f
  let S := fun x : Fin (k+1) → E d => ∑ i, f (x i)
  have hc : Continuous S := by unfold S; fun_prop
  have hn : (fixedSum (k+1) K 0).Nonempty := ⟨0,fun _ => h₀,by simp⟩
  obtain ⟨x,hx,hm⟩ := (fixedSum_compact hK 0).exists_isMinOn hn hc.continuousOn
  refine ⟨x,hx,?_⟩
  rw [Nat.cast_succ]
  exact hp.scale hd k f (S x) (h.test hk h₀ f (S x) (fun y hy => hm hy))

#print axioms Partners.test
#print axioms cone_mix
end ConeRows
