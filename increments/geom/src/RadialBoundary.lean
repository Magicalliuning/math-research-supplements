import TripleRigidity
import Examples

/-! Consequences for the weighted construction, with the unit square
as a positive example for the original problem and a negative example
for the extra restriction. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Radial

variable {K : Set (Vec 2)} {b : Vec 2}

lemma Capacity.fits {y : Fin 3 → Vec 2} {s : Vec 3}
    (h : Capacity (fun _ => K) (fun _ => 1) 1 y s) : Fits K y := by
  refine ⟨fun i => 1 - s i,fun i => ?_,?_⟩
  · exact ⟨⟨sub_nonneg.mpr (h.1 i).2.1.2,sub_le_self _ (h.1 i).2.1.1⟩,(h.1 i).2.2.1⟩
  · have he := h.2.1
    simp only [one_mul] at he
    rw [Finset.sum_sub_distrib,he]
    norm_num

theorem capacity_rigidity
    (hk : Body K) (h0 : (0:Vec 2) ∈ K) (hn : ¬ ∀ x ∈ K, -x ∈ K)
    {π : Measure ((Fin 3 → Vec 2) × Vec 3)} [IsProbabilityMeasure π]
    (hm : ∀ i, π.map (fun p => p.1 i) = uniform volume K)
    (hc : ∀ᵐ p ∂π, Capacity (fun _ => K) (fun _ => 1) 1 p.1 p.2)
    (hb : ∀ᵐ p ∂π, ∑ i, p.1 i = b) :
    ∃ e : Vec 2 ≃L[ℝ] Vec 2, e '' K = base 2 ∧ e b = 1 := by
  apply (radial_triple_iff hk h0 hn).mp
  refine ⟨π.map Prod.fst,Measure.isProbabilityMeasure_map measurable_fst.aemeasurable,
    fun i => ?_,?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) measurable_fst]
    exact hm i
  · have hs : IsClosed {x : Fin 3 → Vec 2 | ∑ i, x i = b} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    apply (ae_map_iff measurable_fst.aemeasurable
      (hs.inter (fits_closed hk.1)).measurableSet).mpr
    exact (hb.and hc).mono fun _ hp => ⟨hp.1,hp.2.fits⟩

def square := Icc (0:Vec 2) 1

lemma square_mix : MixBody volume square := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hm := (MixBody.prod interval_body interval_body).image volume e
  have he : e '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = square := by
    ext x
    rw [e.image_eq_preimage_symm]
    change (x 0 ∈ Icc (0:ℝ) 1 ∧ x 1 ∈ Icc (0:ℝ) 1) ↔ 0 ≤ x ∧ x ≤ 1
    constructor
    · rintro ⟨h,h'⟩
      constructor <;> intro j <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact h.1
      · exact h'.1
      · exact h.2
      · exact h'.2
    · exact fun h => ⟨⟨h.1 0,h.2 0⟩,h.1 1,h.2 1⟩
  rwa [he] at hm

lemma square_orthant : Orthant square := by
  refine ⟨square_mix.1.1,square_mix.1.2.1,fun _ hx => hx.1,?_⟩
  exact fun x hx => ⟨hx.1,fun i => (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

theorem square_no_fit (b : Vec 2) : ¬ RadialTriple square b := by
  intro h
  have hp := h.partners square_mix.1 (square_orthant.contains (base_zero _))
  have he (i : Fin 2) : b - Pi.single i 1 ∈ square := by
    obtain ⟨r,hr,u,hu,v,hv,hx,he⟩ := hp _ (square_orthant.contains (base_unit i))
    have ht := congrFun hx i
    rw [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul] at ht
    have hl : r = 1 := hr.2.antisymm (ht.trans_le
      (mul_le_of_le_one_right hr.1 (hu.2 i)))
    rwa [he,hl,show (2:ℝ)-1 = 1 by norm_num,one_smul]
  have hh := (forced_triangle square_orthant h he).1
  have h1 : (1:Vec 2) ∈ base 2 := hh ▸ (show (1:Vec 2) ∈ square from ⟨zero_le_one,le_rfl⟩)
  have := h1.2
  norm_num [Fin.sum_univ_two] at this

/-- No obstruction to complete mixability follows from failure of Fits. -/
theorem square_contrast (e : Vec 2 ≃L[ℝ] V 2) :
    IsConvexBody (e '' square) ∧
    (∀ n : ℕ, 3 ≤ n → Exact n (e '' square)) ∧
    (∀ b, ¬ RadialTriple square b) ∧
    ∃ π : Measure ((Fin 3 → Vec 2) × Vec 3), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun p => p.1 i) = uniform volume square) ∧
      (∀ i, π.map (fun p => p.2 i) = beta 2) ∧
      ∀ᵐ p ∂π, Capacity (fun _ => square) (fun _ => 1) 1 p.1 p.2 := by
  have hm := square_mix.image volume e
  exact ⟨hm.1,fun n hn => hm.exact n hn,square_no_fit,
    capacity_coupling (by decide) (fun _ => square_orthant) one_pos
      (fun _ => ⟨zero_le_one,le_rfl⟩) (by norm_num)⟩

end Wang.Radial
