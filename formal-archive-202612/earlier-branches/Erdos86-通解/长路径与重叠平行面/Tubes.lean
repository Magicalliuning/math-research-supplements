import Mathlib.Tactic

/- Local ingredients for the path and translated-square results. -/
namespace E86Tubes
open Finset
noncomputable section

theorem log_cost (x y d L : ℝ) (hy : 0 < y) (hxy : y ≤ x)
    (cut : L*d ≤ Real.log (x/y)) :
    L*(x*y*d) ≤ x^2 := by
  have hx := hy.trans_le hxy
  have h : Real.log (x/y) ≤ x/y := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hx hy)]
  have g := (le_div_iff₀ hy).mp (cut.trans h)
  nlinarith [mul_le_mul_of_nonneg_left g hx.le]

theorem band_selection {ι : Type*} [Fintype ι] (c m : ι → ℝ) (r : ℝ)
    (h : r * ∑ i, m i < ∑ i, c i) : ∃ i, r*m i < c i := by
  by_contra! bad
  apply (not_le_of_gt h)
  rw [mul_sum]
  exact sum_le_sum fun i _ => bad i

theorem isolated_copies (x t y : ℝ) (m : ℕ)
    (h : 0 ≤ x) (small : (m:ℝ)*x ≤ t)
    (half : x ≤ 1/2) (v : y ≤ 2*x) :
    1-2*t ≤ (1-y)^m ∧ (1-x)^m ≤ 1 := by
  constructor
  · have g := one_add_mul_le_pow (show (-2:ℝ) ≤ -y by linarith) m
    rw [sub_eq_add_neg (1:ℝ) y]
    nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · exact pow_le_one₀ (by linarith) (by linarith)

theorem kernel_form {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (f : ι → ℝ)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) :
    |∑ i, ∑ j, K i j * f i * f j| ≤ ∑ i, (∑ j, K i j) * (f i)^2 := by
  let a := ∑ i, ∑ j, K i j * f i ^ 2
  have h₁ : (∑ i, (∑ j, K i j) * (f i)^2) = a := by
    simp only [a, sum_mul]
  have h₂ : (∑ i, ∑ j, K i j * f j ^ 2) = a := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
  have h₃ : ∀ z : ℝ, (z = 1 ∨ z = -1) →
      2*z*(∑ i, ∑ j, K i j * f i * f j) ≤
        (∑ i, ∑ j, K i j * f i ^ 2) + (∑ i, ∑ j, K i j * f j ^ 2) := by
    intro z hz
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases hz with rfl|rfl
    · nlinarith [mul_nonneg (hk i j) (sq_nonneg (f i-f j))]
    · nlinarith [mul_nonneg (hk i j) (sq_nonneg (f i+f j))]
  have hx := h₃ 1 (.inl rfl)
  have hy := h₃ (-1) (.inr rfl)
  rw [h₂] at hx hy
  rw [h₁]
  exact abs_le.mpr (by constructor <;> linarith)

theorem path_cost (a : ℝ) (t : ℕ)
    (h : 0 < a) (ha : a ≤ 1) :
    0 < a^t / (1+(t:ℝ)*(1-a)) ∧ a^t / (1+(t:ℝ)*(1-a)) ≤ a^t := by
  have d : 1 ≤ 1+(t:ℝ)*(1-a) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha))
  exact ⟨div_pos (pow_pos h _) (by linarith), div_le_self (by positivity) d⟩

theorem extend_rate (u d z L a : ℝ) (hd : 0 < d) (hu : 0 < u)
    (hz : 0 < z) : (L*a/(u*z))/(d/u) = L*a/(d*z) := by
  field_simp

theorem fresh_square (p q : Bool) :
    (if p && q then (1:ℤ) else 0) - (if (!p) && (!q) then (1:ℤ) else 0) =
    (if p then (1:ℤ) else 0) + (if q then (1:ℤ) else 0) - 1 := by
  cases p <;> cases q <;> decide

theorem segment_sum {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (b : ℝ)
    (h : 2*b*Fintype.card ι ≤ (∑ i, p i) + (∑ i, q i)) :
    (2*b-1)*Fintype.card ι ≤ ∑ i, (p i + q i - 1) := by
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem remove_bad {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) (J : Finset ι)
    (h : ∀ i, i ∈ J → p i = q i)
    (low : ∀ i, -1 ≤ q i) (up : ∀ i, p i ≤ 1) :
    (∑ i, p i) - 2*((univ \ J).card : ℝ) ≤ ∑ i, q i := by
  have a : ∑ i ∈ univ \ J, (p i - q i) ≤ ∑ _i ∈ univ \ J, (2:ℝ) :=
    sum_le_sum fun i _ => by linarith [low i, up i]
  have b : ∑ i ∈ J, (p i - q i) = 0 :=
    sum_eq_zero fun i hi => sub_eq_zero.mpr (h i hi)
  have c := sum_sdiff (s₁ := J) (s₂ := univ) (f := fun i => p i - q i) (subset_univ J)
  rw [b, add_zero] at c
  rw [c, sum_sub_distrib, sum_const, nsmul_eq_mul] at a
  linarith

theorem signed_comparison (D e b : ℝ) (h : b + e ≤ D) :
    2*b-1 ≤ 2*D-1-2*e := by linarith

theorem max_signed (d e : ℝ) (h : 0 ≤ d) (j : 0 ≤ e) (s : d+e ≤ 1) :
    |d-e| ≤ 1 := by rw [abs_le]; constructor <;> linarith

theorem control_pair (b : Bool) :
    (if b then (1:ℤ) else 0) + (if !b then (1:ℤ) else 0) = 1 := by
  cases b <;> decide

theorem conditioned_loss (p a : ℝ) (ha : 0 < a)
    (h : 1 - p ≤ a/2) : (1-p)/a ≤ 1/2 := by
  rw [div_le_iff₀ ha]
  linarith

theorem budget (g l e c : ℝ) (hc : 6*c < 2*g-l) :
    2*c + e < 2*g - l - 4*c + e := by linarith

theorem lift_rate (s d p t : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : p ≤ 1)
    (goal : s*(1-d)*p ≤ t) (unit : s ≤ 1) :
    p - ((1-s)+d) ≤ t := by
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr unit),
    mul_le_mul_of_nonneg_left h (mul_nonneg hs hd),
    mul_le_mul_of_nonneg_right unit hd]

theorem segment_exponents (a b l m : ℝ) (h : a < b)
    (hl : m ≤ l) : a*l + b*(1-l) ≤ a*m + b*(1-m) := by
  nlinarith

theorem product_budget {ι : Type*} (I : Finset ι) (v : ι → ℝ) (b : ℝ)
    (hb : 0 < b) (pos : ∀ i ∈ I, 0 ≤ v i)
    (bound : ∑ i ∈ I, v i ≤ I.card * b) :
    ∏ i ∈ I, v i ≤ b ^ I.card := by
  have h : (∑ i ∈ I, (v i / b - 1)) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hb).mpr bound)
  have g : (∏ i ∈ I, v i / b) ≤ ∏ i ∈ I, Real.exp (v i / b - 1) := by
    refine prod_le_prod (fun i hi => div_nonneg (pos i hi) hb.le) fun i _ => ?_
    linarith [Real.add_one_le_exp (v i / b - 1)]
  rw [prod_div_distrib, prod_const, ← Real.exp_sum] at g
  have gl := g.trans (Real.exp_le_one_iff.mpr h)
  rwa [div_le_iff₀ (pow_pos hb I.card), one_mul] at gl

theorem step_budget (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ (x+y)/2 := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by linarith, by nlinarith [sq_nonneg (x-y)]⟩

theorem disjoint_paths (x y : ℝ)
    (h : x*y = 0) (a : x ≤ 1) (b : y ≤ 1) : x+y ≤ 1 := by
  rcases mul_eq_zero.mp h with rfl | rfl <;> linarith

end
end E86Tubes

#print axioms E86Tubes.log_cost
#print axioms E86Tubes.band_selection
#print axioms E86Tubes.isolated_copies
#print axioms E86Tubes.kernel_form
#print axioms E86Tubes.path_cost
#print axioms E86Tubes.extend_rate
#print axioms E86Tubes.fresh_square
#print axioms E86Tubes.segment_sum
#print axioms E86Tubes.remove_bad
#print axioms E86Tubes.signed_comparison
#print axioms E86Tubes.max_signed
#print axioms E86Tubes.control_pair
#print axioms E86Tubes.conditioned_loss
#print axioms E86Tubes.budget
#print axioms E86Tubes.lift_rate
#print axioms E86Tubes.segment_exponents
#print axioms E86Tubes.product_budget
#print axioms E86Tubes.step_budget
#print axioms E86Tubes.disjoint_paths
