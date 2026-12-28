import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Comparing all translated two-site tilings by arithmetic-geometric means. -/
namespace YangMillsMagneticMasks
open MeasureTheory
open scoped BigOperators
abbrev Offset := Fin 4 → Bool
abbrev Mask := Offset × Fin 4

/-- A unit face is internal when both in-plane coordinates agree with the
lower-corner parity. The reserved integration axis must be transverse. -/
def keeps (m : Mask) (x : Offset) (i j : Fin 4) : Prop :=
  m.1 i = x i ∧ m.1 j = x j ∧ m.2 ≠ i ∧ m.2 ≠ j

instance (m : Mask) (x : Offset) (i j : Fin 4) : Decidable (keeps m x i j) := by
  unfold keeps
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem cover_count :
    ∀ (i j : Fin 4), i < j → ∀ b c : Bool,
      (Finset.univ.filter (fun m : Mask => m.1 i = b ∧ m.1 j = c ∧ m.2 ≠ i ∧ m.2 ≠ j)).card = 8 := by
  decide

theorem covered_sum {P : Type*} (S : Finset P) (base : P → Offset)
    (i j : P → Fin 4) (ordered : ∀ p ∈ S, i p < j p) (v : P → ℝ) :
    (∑ m : Mask, ∑ p ∈ S, if keeps m (base p) (i p) (j p) then v p else 0) =
      8 * ∑ p ∈ S, v p := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_filter]
  simp [keeps,cover_count _ _ (ordered p hp)]

/-- Jensen's exponential inequality written so the normalizing constant
can depend on the mark pattern. -/
theorem exponential_average {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Real.exp ((∑ i, a i)/Fintype.card ι) ≤ (∑ i, Real.exp (a i))/Fintype.card ι := by
  let k := (Fintype.card ι : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  let z := (∑ i, a i)/k
  have hz : z*k = ∑ i, a i := by dsimp [z]; field_simp
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Real.add_one_le_exp (a i-z))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Real.exp_sub] at h
  rw [← Finset.sum_div] at h
  change Real.exp z ≤ _ / k
  apply (le_div_iff₀ hk).mpr
  have h' : k ≤ (∑ i, Real.exp (a i)) / Real.exp z := by
    change (∑ i, a i) - k*z + k ≤ _ at h
    linarith
  linarith [(le_div_iff₀ (Real.exp_pos z)).mp h']

theorem mixed_exponential {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    (μ : Measure X) (a : ι → X → ℝ) (A : X → ℝ)
    (id_sum : ∀ x, (∑ i, a i x)/Fintype.card ι=A x)
    (hA : Integrable (fun x => Real.exp (A x)) μ)
    (ha : ∀ i, Integrable (fun x => Real.exp (a i x)) μ)
    (hm : ∀ i, ∫ x, Real.exp (a i x) ∂μ ≤ 1) :
    ∫ x, Real.exp (A x) ∂μ ≤ 1 := by
  have hk : 0 < (Fintype.card ι : ℝ) := by positivity
  calc
    _ ≤ ∫ x, (∑ i, Real.exp (a i x))/(Fintype.card ι) ∂μ := by
      apply integral_mono hA ((integrable_finsetSum _ (fun i _ => ha i)).div_const _)
      intro x
      change Real.exp (A x) ≤ _
      rw [← id_sum x]
      exact exponential_average (fun i => a i x)
    _ = (∑ i, ∫ x, Real.exp (a i x) ∂μ)/(Fintype.card ι) := by
      rw [integral_div,integral_finsetSum _ (fun i _ => ha i)]
    _ ≤ 1 := by
      apply (div_le_iff₀ hk).mpr
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)

end YangMillsMagneticMasks
