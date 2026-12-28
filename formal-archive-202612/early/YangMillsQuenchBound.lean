import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Bounds for two different positive transfers. The spectral sums below
use squared overlaps of two eigenbases, without joint diagonalization. -/
namespace YangMillsQuenchBound
open scoped BigOperators RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem split_overlap (x₀ x₁ y₀ y₁ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₀ : ‖x₀‖ ≤ a) (hx₁ : ‖x₁‖ ≤ b) (hy₀ : ‖y₀‖ ≤ b) (hy₁ : ‖y₁‖ ≤ a) :
    inner ℝ x₀ y₀ + inner ℝ x₁ y₁ ≤ 2*a*b := by
  have h₀ := (real_inner_le_norm x₀ y₀).trans (mul_le_mul hx₀ hy₀ (norm_nonneg _) ha)
  have h₁ := (real_inner_le_norm x₁ y₁).trans (mul_le_mul hx₁ hy₁ (norm_nonneg _) hb)
  linarith

/-- Normalized geometric interpolation for countably or arbitrarily indexed spectral
weights, including zero eigenvalues. Applies with the reflected endpoints as well. -/
theorem overlap_interpolate {ι : Type*} (x y : ι → ℝ) {u q : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ 1) (hq : 0 < q)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : Summable x) (sy : Summable y) (bx : ∑' i, x i ≤ 1) (byq : ∑' i, y i ≤ q) :
    ∑' i, (x i)^(1-u) * (y i)^u ≤ q^u := by
  let f := fun i => (x i)^(1-u) * (y i)^u
  have sqp := Real.rpow_pos_of_pos hq u
  have point (i : ι) : f i ≤ ((1-u)*x i + (u/q)*y i)*q^u := by
    have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := x i) (p₂ := y i/q)
      (sub_nonneg.mpr hv) hu (hx i) (div_nonneg (hy i) hq.le) (by ring)
    rw [Real.div_rpow (hy i) hq.le] at h
    change (x i) ^ (1-u) * (y i)^u ≤ _
    apply (div_le_iff₀ sqp).mp
    calc
      _ = (x i) ^ (1-u) * ((y i)^u / q^u) := by ring
      _ ≤ _ := h.trans_eq (by ring)
  apply Real.tsum_le_of_sum_le (fun i => mul_nonneg (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy i) _))
  intro S
  have xs := (sx.sum_le_tsum S (fun i _ => hx i)).trans bx
  have ys := (sy.sum_le_tsum S (fun i _ => hy i)).trans byq
  calc
    _ ≤ ∑ i ∈ S, ((1-u)*x i+(u/q)*y i)*q^u := Finset.sum_le_sum fun i _ => point i
    _ = ((1-u)*(∑ i ∈ S, x i)+(u/q)*(∑ i ∈ S, y i))*q^u := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ ((1-u)*1+(u/q)*q)*q^u := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left xs (sub_nonneg.mpr hv))
        (mul_le_mul_of_nonneg_left ys (div_nonneg hu hq.le))) sqp.le
    _ = _ := by field_simp; ring

/-- A finite-event bound under the forward two-measurement work law. -/
theorem low_work {ι : Type*} (S : Finset ι) (w f : ι → ℝ) {a q : ℝ}
    (ha : 0 < a) (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, a ≤ f i)
    (h : ∑ i ∈ S, w i*f i ≤ q) : ∑ i ∈ S, w i ≤ q/a := by
  apply (le_div_iff₀ ha).mpr
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)).trans h

/-- Tensoring both transfers by the same soft diagonal mode cancels its heat trace. -/
theorem soft_factor {w z h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (w*(1+h^n))/(z*(1+h^n)) = w/z := by
  have hp : 0 < 1+h^n := by positivity
  field_simp [hp.ne']

end YangMillsQuenchBound
