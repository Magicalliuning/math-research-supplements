import Mathlib
namespace E86Marker
open Finset
open scoped RealInnerProductSpace

theorem exposure (x q θ : ℝ) (h : θ < q) (h0 : 0 < θ) (h1 : x*q=0) :
    x=0 := (mul_eq_zero.mp h1).resolve_right (h0.trans h).ne'

theorem weighted_cover (t b u v : ℝ)
    (ht : t = -1 ∨ t = 0 ∨ t = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hu0 : t ≠ -1 → u=0) (hv0 : b ≠ -1 → v=0)
    (h : t*b ≤ 0) : (t+u)*(b+v) ≤ 0 := by
  rcases ht with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    norm_num at * <;> subst_vars <;> norm_num <;> linarith

theorem upper_error (t b u v : ℝ) (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hb : -1 ≤ b) (hb' : b ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : (t+u)*(b+v) ≤ 4 := by
  nlinarith [mul_nonneg (show 0 ≤ 2-t-u by linarith) (show 0 ≤ 2+b+v by linarith),
      mul_nonneg (show 0 ≤ 2+t+u by linarith) (show 0 ≤ 2-b-v by linarith)]

theorem bool_classes (a b c d : Bool) :
    (a=b ∧ b=c ∧ c=d) ∨
    (a≠b ∧ b=c ∧ c=d) ∨ (a≠b ∧ a=c ∧ c=d) ∨
    (a≠c ∧ a=b ∧ b=d) ∨ (a≠d ∧ a=b ∧ b=c) ∨
    (a=b ∧ c=d ∧ a≠c) ∨ (a=c ∧ b=d ∧ a≠b) ∨
    (a=d ∧ b=c ∧ a≠b) := by
  revert a b c d
  decide

theorem partial_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E) (x : E)
    (ho : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ⟪f i, f j⟫ = 0)
    (hp : ∀ i ∈ s, ⟪x,f i⟫ = ‖f i‖^2) :
    (∑ i ∈ s, ‖f i‖^2) ≤ ‖x‖^2 := by
  have hn : ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ‖f i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl (fun i hi => ?_)
    rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
    exact fun j hj hji => ho i hi j hj hji
  have hq := sq_nonneg ‖x - ∑ i ∈ s, f i‖
  rw [norm_sub_sq_real, hn, inner_sum, sum_congr rfl hp] at hq
  linarith

theorem projection_mass (p : ℝ) : p-p^2 ≤ 1/4 := by nlinarith [sq_nonneg (2*p-1)]

theorem pivot_low (n c a : ℝ) (h : 24 ≤ c*n) (ha : c*n/4-2 ≤ a) :
    c*n/6 ≤ a := by linarith

theorem positive_sum (p q c n : ℝ)
    (h : c*n/4 ≤ p) (h' : p ≤ q+c*n/12) : c*n/6 ≤ q := by linarith

theorem late_sum (p q c n : ℝ)
    (h : c*n/6 ≤ p) (h' : p ≤ q+c*n/12) : c*n/12 ≤ q := by linarith

theorem both_centers (c n a b d : ℝ) (hc : 0 ≤ c) (hn : 0 ≤ n)
    (ha : c*n/6 ≤ a) (hb : c*n/12 ≤ b) (hd : c/2 ≤ d) :
    c^3*n^2/144 ≤ d*(a*b) := by
  have h₁ : 0 ≤ c*n/6 := by positivity
  have h₂ : 0 ≤ c*n/12 := by positivity
  have h := mul_le_mul ha hb h₂ (h₁.trans ha)
  have h' := mul_le_mul hd h (mul_nonneg h₁ h₂) (le_trans (by positivity) hd)
  linarith

theorem aggregate_loss (a n c : ℝ) (hc : 0 < c)
    (h : a*(c/24)^2 ≤ n/2) : a ≤ 288*n/c^2 := by
  apply (le_div_iff₀ (by positivity : 0<c^2)).mpr
  linarith

theorem strong_conflict (c n : ℝ) (hc : 0 < c) (hn : 0 < n)
    (h : 41472 < n*c^5) : 0 < c^3*n^2/144-288*n/c^2 := by
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by positivity : 0<c^2)).mpr
  linarith [mul_lt_mul_of_pos_left h hn]

theorem half_support (p a b : ℝ) (h : a ≤ p) (h' : b ≤ 1-p)
    (ha : 0 < a) (hb : 0 < b) : 0 < p ∧ p < 1 := by constructor <;> linarith

theorem empty_selector (a b c d : Bool) :
    (!(a || b || c || d)) = ((!(a || b)) && (!(c || d))) := by
  revert a b c d
  decide

end E86Marker

#print axioms E86Marker.exposure
#print axioms E86Marker.weighted_cover
#print axioms E86Marker.upper_error
#print axioms E86Marker.bool_classes
#print axioms E86Marker.partial_lift
#print axioms E86Marker.projection_mass
#print axioms E86Marker.pivot_low
#print axioms E86Marker.positive_sum
#print axioms E86Marker.late_sum
#print axioms E86Marker.both_centers
#print axioms E86Marker.aggregate_loss
#print axioms E86Marker.strong_conflict
#print axioms E86Marker.half_support
#print axioms E86Marker.empty_selector
