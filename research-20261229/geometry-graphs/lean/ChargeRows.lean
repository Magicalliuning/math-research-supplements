import RadialPolar
import ConeReserve

/-! Abstract three-row couplings and an inequality for an arbitrary
dominated charge. All tests are bounded continuous on the ambient plane. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

abbrev Law := Measure (E 2)

def Triple (C : Set (E 2)) (α β γ : Law) : Prop :=
  ∃ π : Measure (Fin 3 → E 2), IsProbabilityMeasure π ∧
    (∀ᵐ x ∂π, x ∈ fixedSum 3 C 0) ∧
    π.map (fun x => x 0) = α ∧ π.map (fun x => x 1) = β ∧ π.map (fun x => x 2) = γ

def NonnegOnTriples (K : Set (E 2)) (f : Test 2) : Prop :=
  ∀ x ∈ fixedSum 3 K 0, 0 ≤ ∑ i, f (x i)

variable {C K : Set (E 2)} {α β γ μ ν : Law} {f : Test 2}

lemma Triple.test (ht : Triple C α β γ)
    (hf : NonnegOnTriples K f) (r : ℝ) (hr : ∀ x ∈ C, r • x ∈ K) :
    0 ≤ value α f r + value β f r + value γ f r := by
  obtain ⟨π,hp,hs,rfl,rfl,rfl⟩ := ht
  let g := f.compContinuous (⟨fun x => r • x,by fun_prop⟩ : C(E 2,E 2))
  have hi (i : Fin 3) : Integrable (fun x : Fin 3 → E 2 => g (x i)) π :=
    (g.compContinuous (⟨fun x => x i,continuous_apply i⟩ : C(Fin 3 → E 2,E 2))).integrable _
  have hv (i : Fin 3) : value (π.map (fun x => x i)) f r = ∫ x, g (x i) ∂π := by
    change (∫ x, g x ∂π.map (fun x => x i)) = _
    exact integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable
  have hadd : Integrable (fun x : Fin 3 → E 2 => g (x 0) + g (x 1)) π := (hi 0).add (hi 1)
  rw [hv,hv,hv,← integral_add (hi 0) (hi 1),← integral_add hadd (hi 2)]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  have h : (fun i => r • x i) ∈ fixedSum 3 K 0 := by
    refine ⟨fun i => hr _ (hx.1 i),?_⟩
    rw [← Finset.smul_sum,hx.2,smul_zero]
  simpa [Fin.sum_univ_three,g] using hf _ h

lemma Triple.test_one (ht : Triple K α β γ) (hf : NonnegOnTriples K f) :
    0 ≤ (∫ x, f x ∂α) + (∫ x, f x ∂β) + ∫ x, f x ∂γ := by
  simpa [value] using ht.test hf 1 (fun x hx => by simpa)

lemma NonnegOnTriples.repeat (hf : NonnegOnTriples K f)
    (x : E 2) (hx : x ∈ K) (hx' : ((-1:ℝ)/2) • x ∈ K) :
    0 ≤ f x + 2 * f (((-1:ℝ)/2) • x) := by
  let y := ((-1:ℝ)/2) • x
  have ht : ![x,y,y] ∈ fixedSum 3 K 0 := by
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hx'
      · exact hx'
    rw [Fin.sum_univ_three]
    change x+y+y = 0
    unfold y
    rw [add_assoc,← add_smul,show (-1:ℝ)/2 + -1/2 = -1 by norm_num,neg_one_smul,add_neg_cancel]
  simpa [Fin.sum_univ_three,add_assoc,two_mul,y] using hf _ ht

#print axioms Triple.test
#print axioms NonnegOnTriples.repeat
end ConeRows
