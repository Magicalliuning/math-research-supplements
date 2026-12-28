import YangMillsKineticTensor
import Mathlib.Tactic

namespace YangMillsColumnSwap
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- Comparison need only hold on the genuinely good part of the honest
conditional law; the change of Haar variables acts inside that one row. -/
theorem matching_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : X ≃ᵐ X) (hs : MeasurePreserving s μ μ) (good alt : X → ℝ)
    (ig : Integrable good μ) (ia : Integrable alt μ) (c : ℝ)
    (floor : ∀ x, c*good x ≤ alt (s x)) :
    c*(∫ x, good x ∂μ) ≤ ∫ x, alt x ∂μ := by
  have h := integral_mono (ig.const_mul c) (hs.integrable_comp_of_integrable ia) floor
  rw [integral_const_mul] at h
  calc
    _ ≤ ∫ x, alt (s x) ∂μ := h
    _ = _ := hs.integral_comp' alt

/-- Posterior chance of an unrestricted cut in the two-copy weight split.
This bound is one-sided even when the alternative is bigger than the honest
matching; no conditional independence of the two past endpoints is used. -/
theorem free_floor {a b c p : ℝ} (ha : 0 < a) (hp : c*p ≤ 1)
    (h : a*(c*p) ≤ b) : c*p ≤ min a b / a := by
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  exact le_min (by simpa using mul_le_mul_of_nonneg_left hp ha.le) h

theorem split_free (a b : ℝ) :
    a = min a b + (a-min a b) ∧ min a b=min b a ∧ 0 ≤ a-min a b := by
  exact ⟨by ring,min_comm ..,sub_nonneg.mpr (min_le_left ..)⟩

/-- Independence of the latent time links given all spatial slices converts
the per-row free probability into an integral of a product over actual
bonds. This permits concentration under each original Wilson marginal. -/
theorem no_mark {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (bad : I → ℝ) (f : I → X → ℝ) (hb : ∀ i, 0 ≤ bad i)
    (h : ∀ i, bad i ≤ ∫ x, f i x ∂μ i) :
    (∏ i, bad i) ≤ ∫ x, ∏ i, f i (x i) ∂Measure.pi μ := by
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_le_prod (fun i _ => hb i) (fun i _ => h i)

/-- The relative permutation at the ends of a free bond carries no weight.
A segment may be interchanged in each cell separately. -/
def bond (free crossed : Bool) (a b : ℝ) : ℝ :=
  if free then min a b else (if crossed then b else a)-min a b

theorem segment_weight {I V : Type*} [Fintype I] (src dst : I → V)
    (free : I → Bool) (label mask : V → Bool) (a b : I → ℝ)
    (allowed : ∀ i, free i=false → mask (src i)=mask (dst i)) :
    (∏ i, bond (free i) (((label (src i)).xor (mask (src i))).xor
      ((label (dst i)).xor (mask (dst i)))) (a i) (b i)) =
    ∏ i, bond (free i) ((label (src i)).xor (label (dst i))) (a i) (b i) := by
  apply Finset.prod_congr rfl
  intro i _
  cases e : free i with
  | true => simp [bond]
  | false =>
    rw [allowed i e]
    cases label (src i) <;> cases label (dst i) <;> cases mask (dst i) <;> rfl


/-- The signed difference of the late two-copy reading vanishes on the
part that admits the segment swap, for any measure-preserving involution
with the asserted action on that reading. -/
theorem swap_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : X ≃ᵐ X)
    (hs : MeasurePreserving s μ μ) (d : X → ℝ) (flip : ∀ x, d (s x) = -d x) :
    (∫ x, d x ∂μ)=0 := by
  have h := hs.integral_comp' d
  change (∫ x, d (s x) ∂μ) = _ at h
  simp_rw [flip] at h
  rw [integral_neg] at h
  linarith
/-- If the transformed joint and the independent comparison samples agree
off a failure set, every measurable event differs by at most its mass.
An event-by-event bound avoids inferring total variation from products
of scalar probes. -/
theorem event_error {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (bad : Set X) (mb : MeasurableSet bad) (F G : X → ℝ)
    (hf : Integrable F μ) (hg : Integrable G μ)
    (rangeF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (rangeG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (same : ∀ x, x ∉ bad → F x=G x) :
    |(∫ x, F x ∂μ)-(∫ x, G x ∂μ)| ≤ μ.real bad := by
  let W := bad.indicator (fun _ : X => (1:ℝ))
  have iw : Integrable W μ := (integrable_const 1).indicator mb
  have mass : (∫ x, W x ∂μ)=μ.real bad := by simp [W,mb,Measure.real]
  have pt (x : X) : |F x-G x| ≤ W x := by
    by_cases h : x ∈ bad
    · simp only [W,Set.indicator_of_mem h,abs_le]
      constructor <;> linarith [(rangeF x).1,(rangeF x).2,(rangeG x).1,(rangeG x).2]
    · simp [W,h,same x h]
  rw [← integral_sub hf hg,← mass]
  exact (abs_integral_le_integral_abs ..).trans (integral_mono (hf.sub hg).abs iw pt)


end
end YangMillsColumnSwap
