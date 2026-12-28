import ConeMeasure

/-! Balanced tuples with a distinguished first law. The budgeted copies
may be singular and need no density on the zero-sum subspace. -/
noncomputable section
open MeasureTheory Set ConeRows
open OMA.S_finance_convex_body_complete_mixability
namespace SymmetricReserve

variable {d n j k : ℕ} {K : Set (E d)} {μ σ : Measure (E d)}

def SumTest (n : ℕ) (K : Set (E d)) (f : Test d) : Prop :=
  ∀ x ∈ fixedSum n K 0, 0 ≤ ∑ i, f (x i)

def eval (μ : Measure (E d)) (f : Test d) : ℝ := ∫ x, f x ∂μ

def Frame (k : ℕ) (K : Set (E d)) (σ μ : Measure (E d)) : Prop :=
  ∃ π : Measure (Fin (k+1) → E d), IsProbabilityMeasure π ∧
    (∀ᵐ x ∂π, x ∈ fixedSum (k+1) K 0) ∧
    π.map (fun x => x 0) = σ ∧
    ∀ i : Fin k, π.map (fun x => x i.succ) = μ

lemma Frame.bound (h : Frame k K σ μ) {f : Test d} {b : ℝ}
    (hf : ∀ x ∈ fixedSum (k+1) K 0, b ≤ ∑ i, f (x i)) :
    b ≤ eval σ f + k*eval μ f := by
  obtain ⟨π,hp,hs,hσ,hμ⟩ := h
  have hi (i : Fin (k+1)) : Integrable (fun x : Fin (k+1) → E d => f (x i)) π :=
    (f.compContinuous ⟨_,continuous_apply i⟩).integrable _
  have hv (i : Fin (k+1)) : (∫ x, f (x i) ∂π) = eval (π.map (fun x => x i)) f :=
    (integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable).symm
  have hh : (∫ _x, b ∂π) ≤ ∫ x, ∑ i, f (x i) ∂π :=
    integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
      (hs.mono fun x hx => hf x hx)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i),
    Fin.sum_univ_succ] at hh
  simpa [hv,hσ,hμ] using hh

lemma append_pair {m : ℕ} {b : ℝ} {f : Test d}
    (h : ∀ y ∈ fixedSum (m+2) K 0, b ≤ ∑ i, f (y i))
    (v : E d) (hv : v ∈ K) (hv' : -v ∈ K)
    (x : Fin m → E d) (hx : x ∈ fixedSum m K 0) :
    b - (f v+f (-v)) ≤ ∑ i, f (x i) := by
  let w : Fin 2 → E d := ![v,-v]
  have hw : ∀ i, w i ∈ K := by
    intro i
    fin_cases i
    · exact hv
    · exact hv'
  have hn : Fin.append x w ∈ fixedSum (m+2) K 0 := by
    refine ⟨?_,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hx.1 j
      · simpa only [Fin.append_right] using hw j
    simp [Fin.sum_univ_add,hx.2,Fin.sum_univ_two,w]
  have he := h _ hn
  simp [Fin.sum_univ_add,Fin.sum_univ_two,w] at he
  linarith

lemma strip_pairs {f : Test d} (v : E d) (hv : v ∈ K) (hv' : -v ∈ K)
    (m r : ℕ) (b : ℝ) (h : ∀ y ∈ fixedSum (m+2*r) K 0, b ≤ ∑ i, f (y i))
    (x : Fin m → E d) (hx : x ∈ fixedSum m K 0) :
    b - r*(f v+f (-v)) ≤ ∑ i, f (x i) := by
  induction r generalizing b with
  | zero => simpa using h _ hx
  | succ r ih =>
    have hvv := ih (b-(f v+f (-v))) (fun y hy => append_pair h v hv hv' y hy)
    rw [Nat.cast_succ]
    linarith

theorem SumTest.mix [IsProbabilityMeasure μ] (hn : 0 < n) (hK : IsCompact K) (hz : 0 ∈ K)
    (h : ∀ f : Test d, SumTest n K f → 0 ≤ eval μ f) :
    CompletelyMixable n μ := by
  apply mix_of_scalar hn hK μ 0
  intro f
  let S := fun x : Fin n → E d => ∑ i, f (x i)
  have hcont : Continuous S := by unfold S; fun_prop
  have hne : (fixedSum n K 0).Nonempty := ⟨0,fun _ => hz,by simp⟩
  obtain ⟨x,hx,hm⟩ := (fixedSum_compact hK 0).exists_isMinOn hne hcont.continuousOn
  refine ⟨x,hx,?_⟩
  let g := f - BoundedContinuousFunction.const (E d) (S x/n)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hg : SumTest n K g := by
    intro y hy
    change 0 ≤ ∑ i, (f (y i) - S x / n)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
    exact sub_nonneg.mpr (hm hy)
  have hv := h g hg
  change 0 ≤ ∫ y, f y - S x / n ∂μ at hv
  rw [integral_sub (f.integrable _) (integrable_const _),integral_const,probReal_univ,one_smul,
      sub_nonneg,div_le_iff₀ hp,mul_comm] at hv
  exact hv

#print axioms Frame.bound
#print axioms strip_pairs
#print axioms SumTest.mix
end SymmetricReserve
