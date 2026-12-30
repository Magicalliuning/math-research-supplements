import Mathlib.Tactic

/-! Finite steps of the one-sided coarse-slice estimate. -/
namespace E86Coarse
noncomputable section
open Finset

theorem off_axis (a b c : ℝ) (m : ℕ → ℝ)
    (prod : ∀ n, m n = a) (limit : Filter.Tendsto m Filter.atTop (nhds b))
    (projection : b = c) : a = c := by
  have h : m = fun _ => a := funext prod
  rw [h] at limit
  exact (tendsto_nhds_unique tendsto_const_nhds limit).trans projection

theorem mse (p q : ℝ) :
    p*(1-q)^2 + (1-p)*q^2 = p*(1-p) + (q-p)^2 := by ring

theorem binary_error (p q : ℝ) (hq : q=0 ∨ q=1) :
    p*(1-p) ≤ p*(1-q)+(1-p)*q := by
  rcases hq with rfl|rfl
  · nlinarith [sq_nonneg p]
  · nlinarith [sq_nonneg (1-p)]

theorem weighted {I : Type*} [Fintype I] (m h : I → ℝ)
    (collision : 2*(∑ i, m i*(h i)^2) ≤ ∑ i, m i) :
    ∑ i, m i*h i ≤ (∑ i, m i)/2 + ∑ i, m i*(h i*(1-h i)) := by
  have he : ∑ i, m i*(h i*(1-h i)) =
      ∑ i, m i*h i - ∑ i, m i*(h i)^2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

theorem mass (a p r x y v : ℝ)
    (ac : x ≤ r/2+v) (sing : y ≤ a*(1-r)) (tot : x+y=p) :
    (a-1/2)*r ≤ a-p+v := by linarith

theorem gap (a p r v e : ℝ)
    (atOpt : p=a) (pos : 1/2<a) (small : v ≤ e)
    (bound : (a-1/2)*r ≤ a-p+v) : r ≤ e/(a-1/2) :=
  (le_div_iff₀ (by linarith : 0 < a-1/2)).mpr (by linarith)

theorem strict_layer (p r v : ℝ) (pos : 1/2 < p)
    (cost : (p-1/2)*r ≤ v) (small : v < p-1/2) :
    r < 1 := by nlinarith

theorem disagreement (a b : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (a/2 + b/2 - a*b/2 + (1-a)/2 + (1-b)/2 - (1-a)*(1-b)/2)/2 ≥ 1/4 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

end
end E86Coarse

#print axioms E86Coarse.off_axis
#print axioms E86Coarse.mse
#print axioms E86Coarse.binary_error
#print axioms E86Coarse.weighted
#print axioms E86Coarse.mass
#print axioms E86Coarse.gap
#print axioms E86Coarse.strict_layer
#print axioms E86Coarse.disagreement
