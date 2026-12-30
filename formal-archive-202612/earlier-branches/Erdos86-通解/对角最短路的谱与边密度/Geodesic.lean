import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/- Local results used by the pressure argument. -/
namespace E86Geodesic
open Finset Polynomial Polynomial.Chebyshev
noncomputable section

theorem lower_moments {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree = d)
    (hz : ∀ j : ℕ, j < d → ∑ i, w i * x i ^ j = 0) :
    ∑ i, w i * p.eval (x i) = p.leadingCoeff * ∑ i, w i * x i ^ d := by
  have h : ∑ i, w i * p.eval (x i) =
      ∑ j ∈ range (d+1), p.coeff j * (∑ i, w i * x i ^ j) := by
    simp_rw [eval_eq_sum_range, hd, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  rw [h, sum_range_succ]
  have z : ∑ j ∈ range d, p.coeff j * (∑ i, w i * x i ^ j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [hz j (mem_range.mp hj), mul_zero]
  rw [z, zero_add, leadingCoeff, hd]

theorem chebyshev_transfer {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (d : ℕ) (hx : ∀ i, |x i| ≤ 1)
    (hz : ∀ j : ℕ, j < d → ∑ i, w i * x i ^ j = 0) :
    (2:ℝ)^(d-1) * |∑ i, w i * x i ^ d| ≤ ∑ i, |w i| := by
  let p := T ℝ (d:ℤ)
  have deg : p.natDegree = d := by simp [p, natDegree_T]
  have lead : p.leadingCoeff = (2:ℝ)^(d-1) := by simp [p, leadingCoeff_T]
  have he := lower_moments w x p d deg hz
  rw [lead] at he
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^(d-1) by positivity), ← abs_mul, ← he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have bounded : |p.eval (x i)| ≤ 1 := by
    have hh := abs_le.mp (hx i)
    have hc := T_real_cos (Real.arccos (x i)) (d:ℤ)
    rw [Real.cos_arccos hh.1 hh.2] at hc
    change |(T ℝ (d:ℤ)).eval (x i)| ≤ 1
    rw [hc]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact mul_le_of_le_one_right (abs_nonneg _) bounded

theorem eigenvector_budget {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∑ i, f i ^ 2 = 1) (hg : ∑ i, g i ^ 2 = 1) :
    ∑ i, |f i * g i| ≤ 1 := by
  have h : ∑ i, 2*|f i * g i| ≤ ∑ i, (f i^2+g i^2) := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|f i|-|g i|), sq_abs (f i), sq_abs (g i)]
  rw [← mul_sum, sum_add_distrib, hf, hg] at h
  linarith

theorem central_factor (m k t : ℝ) (h : k ≤ m)
    (ha : 0 ≤ t) (hb : t ≤ k) :
    ((m-k)/2)^2 ≤ ((m+k)/2-t) * ((m-k)/2+t+1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h),
    mul_nonneg ha (sub_nonneg.mpr hb), mul_nonneg ha (sub_nonneg.mpr h)]

theorem segments_fit (m k r n t : ℕ) (s : k + 2*r = m)
    (lo : r ≤ t) (hi : t+k+r ≤ n) :
    t-r+m ≤ n ∧ t-r+r = t := by omega

theorem operator_average {ι : Type*} [Fintype ι] (v x y : ι → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hv : ∀ i, |v i| ≤ r*|x i * y i|)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    |∑ i, v i| ≤ r := by
  calc
    _ ≤ ∑ i, |v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, r * |x i * y i| := sum_le_sum fun i _ => hv i
    _ ≤ r := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hr (eigenvector_budget x y hx hy)

theorem slope_estimate (p t z gap v : ℝ)
    (gt : t < gap)
    (bound : v ≤ 1-gap*z^2+t*(p+2*z+z^2)) :
    v ≤ 1+t*p+t^2/(gap-t) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr gt)]
  nlinarith [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr gt.le),
    sq_nonneg ((gap-t)*z-t)]

theorem convex_floor (x y a b u : ℝ) (hx : x ≤ a) (hy : y ≤ b)
    (h : 0 ≤ u) (k : u ≤ 1) :
    u*x + (1-u)*y ≤ u*a + (1-u)*b := by
  exact add_le_add (mul_le_mul_of_nonneg_left hx h)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr k))

theorem full_weight (x y L B v : ℝ) (hv : 0 ≤ v)
    (h : x ≤ L) (g : y ≤ B) : x + v*y ≤ L + v*B :=
  add_le_add h (mul_le_mul_of_nonneg_left g hv)

theorem thinning_mode (l m j : ℕ) (hm : m < l) (hj : j < l) :
    ((j+1)*(l-m) ≤ (l-j)*m ↔ j < m) := by
  have a := Nat.mul_le_mul_left (j+1) hm.le
  have b := Nat.mul_le_mul_right m hj.le
  rw [Nat.mul_sub, Nat.sub_mul]
  constructor
  · intro h
    by_contra! c
    have t := Nat.mul_le_mul_right l c
    simp only [Nat.add_mul, one_mul] at a h
    rw [Nat.mul_comm m l] at t
    omega
  · intro c
    have t := Nat.mul_le_mul_right l (show j+1 ≤ m by omega)
    simp only [Nat.add_mul, one_mul] at t a ⊢
    rw [Nat.mul_comm m l] at t
    omega

theorem selector_budget (n s : ℕ) (h : s ≤ n) : n-s+s = n := Nat.sub_add_cancel h

theorem disjoint_cycle (a b c d : Bool) (h : ¬(a && b && c && d) = true)
    (x y u v : Bool) :
    ¬((a && x) && (b && y) && (c && u) && (d && v)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem selector_table (h a b c d : ℕ)
    (ha : 9*h ≤ a ∧ a ≤ 11*h) (hb : 9*h ≤ b ∧ b ≤ 11*h)
    (hc : 9*h ≤ c ∧ c ≤ 11*h) (hd : 9*h ≤ d ∧ d ≤ 11*h)
    (hs : a+b+c+d = 40*h) :
    ∃ A B C D : ℕ, A+B = 10*h ∧ C+D = 10*h ∧
       (a-A)+(c-C) = 10*h ∧ (b-B)+(d-D) = 10*h ∧
       2*h ≤ A ∧ A+2*h ≤ a ∧ 2*h ≤ B ∧ B+2*h ≤ b ∧
       2*h ≤ C ∧ C+2*h ≤ c ∧ 2*h ≤ D ∧ D+2*h ≤ d := by
  refine ⟨5*h,5*h,a+c-15*h,25*h-(a+c),?_⟩
  omega

theorem selector_direction (p b c : Bool) :
    (p != b) = c ↔ b = (p != c) := by
  cases p <;> cases b <;> cases c <;> decide

theorem layer_conflict (p i j : Bool) :
    ¬(p = i ∧ p = j ∧ (!p) = j ∧ (!p) = i) := by
  cases p <;> cases i <;> cases j <;> decide

theorem mixed_conflict (a b u v : Bool) (protectedA protectedB : Bool)
    (sep : ¬(protectedA = true ∧ protectedB = true))
    (safeA : u = true → a = true → protectedA = true)
    (safeB : v = true → b = true → protectedB = true) :
    ¬(a = true ∧ b = true ∧ u = true ∧ v = true) := by
  rintro ⟨ha,hb,hu,hv⟩
  exact sep ⟨safeA hu ha,safeB hv hb⟩

theorem janson_scale (μ Δ r K : ℝ) (m : 0 < μ)
    (d : 0 ≤ Δ) (p : 0 < K) (h : r*(μ+Δ) ≤ K*μ^2) :
    r/(8*K) ≤ (μ/2)^2/(2*(μ+Δ)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem selector_separation (n s m q : ℕ) (h : 2*s + m = n)
    (hq : q ≤ m) : 2*s + q ≤ n := by omega

theorem interval_joint_loss (a b c d : ℝ) (ha : a ≤ b) (hb : c ≤ d) :
    a+c ≤ b+d := add_le_add ha hb

end
end E86Geodesic

#print axioms E86Geodesic.lower_moments
#print axioms E86Geodesic.chebyshev_transfer
#print axioms E86Geodesic.eigenvector_budget
#print axioms E86Geodesic.central_factor
#print axioms E86Geodesic.segments_fit
#print axioms E86Geodesic.operator_average
#print axioms E86Geodesic.slope_estimate
#print axioms E86Geodesic.convex_floor
#print axioms E86Geodesic.full_weight
#print axioms E86Geodesic.thinning_mode
#print axioms E86Geodesic.selector_budget
#print axioms E86Geodesic.disjoint_cycle
#print axioms E86Geodesic.selector_table
#print axioms E86Geodesic.selector_direction
#print axioms E86Geodesic.layer_conflict
#print axioms E86Geodesic.mixed_conflict
#print axioms E86Geodesic.janson_scale
#print axioms E86Geodesic.selector_separation
#print axioms E86Geodesic.interval_joint_loss
