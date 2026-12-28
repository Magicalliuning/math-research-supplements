import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Compact moment feasibility by finite-dimensional separation. The index type of
the constraints is arbitrary. The witnesses can be individual points even
though the conclusion is existence of a probability solving every constraint.
-/

open MeasureTheory Set Topology


namespace FinanceMoment

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def probMix (p q : ProbabilityMeasure X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]⟩

private theorem integral_mix (p q : ProbabilityMeasure X) (f : BoundedContinuousFunction X ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (∫ x, f x ∂(probMix p q a b ha hb h : Measure X)) =
      a * (∫ x, f x ∂(p : Measure X)) + b * ∫ x, f x ∂(q : Measure X) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
    ENNReal.ofReal b • (q : Measure X))) = _
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private theorem linear_coeff {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ c : I → ℝ, ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
  classical
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  intro v
  calc
    L v = L (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * v i := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have e : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul, mul_comm]

variable [CompactSpace X] {F : Type}

/-- Real moment tests on a compact space. -/
theorem simultaneous (T : F → BoundedContinuousFunction X ℝ) (b : F → ℝ)
    (h : ∀ (s : Finset F) (a : ↥s → ℝ),
        ∃ x : X, ∑ j : ↥s, a j * T j.val x ≤ ∑ j : ↥s, a j * b j.val) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) = b i := by
  classical
  let C (i : F) : Set (ProbabilityMeasure X) :=
    {p | (∫ x, T i x ∂(p : Measure X)) = b i}
  have hc (i : F) : IsClosed (C i) :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hf (s : Finset F) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T j.val)
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
      refine ⟨probMix p q a b ha hb hab, ?_⟩
      funext j
      exact integral_mix p q (T j.val) a b ha hb hab
    have ht : (fun j : ↥s => b j.val) ∈ range A := by
      by_contra hh
      obtain ⟨L, u, h₁, h₂⟩ :=
        geometric_hahn_banach_point_closed hv (isCompact_range ha).isClosed hh
      obtain ⟨c, hc'⟩ := linear_coeff L
      obtain ⟨x, hx⟩ := h s c
      let p : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
      have he : A p = fun j : ↥s => T j.val x := by
        funext j
        change (∫ y, T j.val y ∂Measure.dirac x) = _
        exact integral_dirac _ _
      have hl := lt_trans h₁ (h₂ (A p) (mem_range_self p))
      rw [he, hc', hc'] at hl
      exact (not_lt_of_ge hx) hl
    obtain ⟨p, hp⟩ := ht
    refine ⟨p, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact congrFun hp ⟨i,hi⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  exact ⟨p, fun i => mem_iInter.mp hp i⟩



end FinanceMoment

/-! Support-constrained couplings with different marginals. -/
noncomputable section
open MeasureTheory Set
namespace JointMoment

variable {I X : Type} [Fintype I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem joint {K : Set (I → X)} (hc : IsCompact K) (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ f : I → BoundedContinuousFunction X ℝ, ∃ x ∈ K,
      ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂ν i) :
    ∃ μ : Measure (I → X), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
      ∀ i, μ.map (fun x => x i) = ν i := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let T (f : I → BoundedContinuousFunction X ℝ) : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => ∑ i, f i (x.val i), continuous_finsetSum _ fun i _ =>
        (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  let b (f : I → BoundedContinuousFunction X ℝ) := ∑ i, ∫ y, f i y ∂ν i
  have ht (S : Finset (I → BoundedContinuousFunction X ℝ)) (a : ↥S → ℝ) :
      ∃ x : K, ∑ j : ↥S, a j * T j.val x ≤ ∑ j : ↥S, a j * b j.val := by
    let f : I → BoundedContinuousFunction X ℝ := fun i => ∑ j : ↥S, a j • j.val i
    obtain ⟨x,hx,hv⟩ := h f
    refine ⟨⟨x,hx⟩,?_⟩
    have h₁ : (∑ i, f i (x i)) = ∑ j : ↥S, a j * T j.val ⟨x,hx⟩ := by
      change _ = ∑ j : ↥S, a j * ∑ i, j.val i (x i)
      simp only [f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    have h₂ : b f = ∑ j : ↥S, a j * b j.val := by
      simp only [b,f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j : ↥S => fun i => a j * ∫ y, j.val i y ∂ν i)]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hi (j : ↥S) : Integrable (fun y => a j • j.val i y) (ν i) :=
        ((j.val i).integrable (ν i)).smul (a j)
      rw [integral_finsetSum _ (fun j _ => hi j)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_smul,smul_eq_mul]
    rw [← h₁,← h₂]
    exact hv
  obtain ⟨p,hp⟩ := FinanceMoment.simultaneous T b ht
  let A : K → (I → X) := Subtype.val
  have ha : Measurable A := measurable_subtype_coe
  let μ := (p : Measure K).map A
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ha.aemeasurable
  refine ⟨μ,hμ,?_,?_⟩
  · apply (ae_map_iff (μ := (p : Measure K)) ha.aemeasurable hc.measurableSet).mpr
    exact Filter.Eventually.of_forall fun x => x.property
  · intro i
    have hν : IsProbabilityMeasure (μ.map (fun x => x i)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable,
      show μ = (p : Measure K).map A from rfl,integral_map ha.aemeasurable
        (show Continuous (fun x : I → X => g (x i)) from g.continuous.comp (continuous_apply i)).aestronglyMeasurable]
    let f := fun j => if j = i then g else (0 : BoundedContinuousFunction X ℝ)
    have he := hp f
    change (∫ x, ∑ j, f j (x.val j) ∂(p : Measure K)) = ∑ j, ∫ y, f j y ∂ν j at he
    have hleft (x : K) : (∑ j, f j (x.val j)) = g (x.val i) := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    have hright : (∑ j, ∫ y, f j y ∂ν j) = ∫ y, g y ∂ν i := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    simp only [hleft,hright] at he
    exact he


end JointMoment

/- The body, volume and row predicates use the interfaces of the previous simplex
and cone developments. Only the necessary declarations are reproduced. -/
namespace OMA.S_finance_convex_body_complete_mixability

/-- The uniform probability measure on `K`. -/
noncomputable def uniformOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

def fixedSum {d : ℕ} (n : ℕ) (K : Set (V d)) (s : V d) :
    Set (Fin n → V d) := {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = s}

theorem fixedSum_compact {d n : ℕ} {K : Set (V d)} (hc : IsCompact K) (s : V d) :
    IsCompact (fixedSum n K s) :=
  (isCompact_pi_infinite (fun _ : Fin n => hc)).inter_right
    (isClosed_eq (by fun_prop : Continuous (fun x : Fin n → V d => ∑ i, x i)) continuous_const)

theorem uniformOn_probability {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have h₀ : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
      (measure_mono interior_subset))
  have h₁ : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  constructor
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ h₁]

theorem uniformOn_ae {d : ℕ} {K : Set (V d)} (hc : IsCompact K) :
    ∀ᵐ x ∂uniformOn K, x ∈ K := by
  have h : ∀ᵐ x ∂(volume : Measure (V d)).restrict K, x ∈ K :=
    ae_restrict_mem hc.measurableSet
  rw [ae_iff, uniformOn, Measure.smul_apply, ae_iff.mp h, smul_zero]

theorem simplex_body {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d)) :
    IsConvexBody (convexHull ℝ (range b)) :=
  ⟨(Set.finite_range b).isCompact_convexHull ℝ,convex_convexHull ℝ _,
    ⟨_,b.centroid_mem_interior_convexHull⟩⟩

end OMA.S_finance_convex_body_complete_mixability

open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Test (d : ℕ) := BoundedContinuousFunction (E d) ℝ
variable {d k : ℕ}

def value (μ : Measure (E d)) (f : Test d) (r : ℝ) := ∫ x, f (r • x) ∂μ

def Polar (μ ν : Measure (E d)) : Prop :=
  ∀ (f : Test d) (r : ℝ), r ∈ Icc (0:ℝ) 1 →
    r^d * value μ f r = ∫ t in (0:ℝ)..r, d*t^(d-1)*value ν f t

def Partners (k : ℕ) (K : Set (E d)) (μ ν : Measure (E d)) : Prop :=
  ∃ π : Measure (Fin (k+1) → E d), IsProbabilityMeasure π ∧
    (∀ᵐ x ∂π, x ∈ fixedSum (k+1) K 0) ∧
    π.map (fun x => x 0) = ν ∧
    ∀ i : Fin k, π.map (fun x => x i.succ) = μ

end ConeRows
